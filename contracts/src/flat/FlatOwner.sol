// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Profile, Profiles} from "./Profiles.sol";
import {Registration, Link, Role} from "./Registration.sol";

/// Unaudited research candidate. Row IDs are group (high 64 bits) || local ID.
/// Only the relying account interprets policy. The concrete subclass must
/// authenticate the account, purpose, digest and nonce protocol before _vote.
///
/// Genesis is implicit. Creation stores one word: the creation time and a count of one row. Until a
/// write changes them, era 1's plan, group 0's head, row 0 and row 0's history
/// root are computed from the genesis key that the concrete owner supplies
/// (_genesisMaterial), exactly as if creation had stored them.
abstract contract FlatOwner {
    using Profiles for Profile;

    uint8 public constant MANAGE = 1;
    uint8 public constant ROTATE = 2;
    uint8 public constant ISSUE = 4;
    uint8 public constant TX = 8;
    uint8 public constant MESSAGE = 16;
    /// Exclusive global authority to release a reset. Never a surviving manager.
    /// A quorum controlling this key can choose a successor it controls.
    uint8 public constant RECOVER = 32;

    struct Key {
        bytes32 profile;
        bytes32 material;
        address scope;
        uint64 start;
        uint8 height;
        uint8 rights;
    }

    struct Row {
        Key key;
        bytes32 stamp;
        uint64 era;
        uint64 epoch;
    }

    struct Head {
        bytes32 digest;
        uint64 epoch;
        uint64 writes;
    }

    /// A group as stored: its head and, in the same word as the counters, how many of its rows are live.
    /// The count is in no signed statement.
    struct Group {
        bytes32 digest;
        uint64 epoch;
        uint64 writes;
        uint64 live;
    }

    struct Plan {
        uint64 era;
        uint128 row;
        bytes32 profile;
        bytes32 material;
    }

    /// A management signature and the last second at which it may land.
    struct Signed {
        uint64 deadline;
        bytes proof;
    }

    struct Vote {
        uint128 row;
        address account;
        bytes32 digest;
        bool message;
        uint256 nonce;
        uint8 which;
    }

    enum Op {
        Configure,
        Edit,
        Possess,
        RetireGroup,
        Release,
        Accept,
        Approve
    }

    /// A row as stored: material, stamp, the key's small fields with a built-in
    /// profile's code, era and epoch, and the profile ID only when not built in.
    struct Stored {
        bytes32 material;
        bytes32 stamp;
        address scope;
        uint64 start;
        uint8 height;
        uint8 rights;
        uint8 builtin;
        uint64 era;
        uint64 epoch;
        bytes32 profile;
    }

    struct Status {
        uint64 admitted;
        bool retired;
    }

    // One word: the era after the last reset (0 while in era 1), the creation
    // time (0 where there is no genesis), whether row 0 was written in era 1 and
    // the number of live rows. The counts wrap instead of reverting, so that a
    // wrong one could never stop a retirement or a reset.
    uint64 private _era;
    uint64 private _created;
    bool private _rootWritten;
    uint64 private _live;
    bytes32 private _planHash;
    mapping(uint64 => mapping(uint64 => Group)) private groups;
    mapping(uint128 => Stored) private rows;
    mapping(bytes32 => Profile) private profiles;
    mapping(bytes32 => Status) private status;
    mapping(uint128 => bytes32) private dated;

    event Installed(
        bytes32 indexed stamp,
        bytes32 indexed prior,
        bytes32 context,
        bytes32 authority,
        bytes32 acceptance,
        uint256 installedAt
    );
    event Written(uint128 indexed row, bytes32 indexed stamp, Key key);
    event Configured(bytes32 indexed id, bool enabled);
    event GroupRetired(uint64 indexed group, uint64 epoch);
    event Reset(uint64 indexed era, bytes32 indexed planHash);
    /// The two events of the draft EIP-8571 (Minimal Ethereum Keystore), for a wallet that has a key and looks
    /// for its accounts: `account` is this owner, `id` the key's material, `authenticator` its key type (below)
    /// and `config` its rights. The rights are never zero, because in that draft zero means a key that may do
    /// anything alone. They are search hints. A reset and a group retirement end rows without one, a key can sit
    /// in several rows, and any contract can emit them. The code of a contract does not show how it was created,
    /// so a stranger can put a member's code over rows of their own. Take the genesis key from the end of the code,
    /// check that a member created with it has this address, and then read rowAt.
    event SignerAdded(address indexed account, bytes32 indexed id, address indexed authenticator, bytes12 config);
    event SignerRemoved(address indexed account, bytes32 indexed id, address indexed authenticator, bytes12 config);

    error Inactive();
    error Forbidden();
    error InvalidKey();
    error InvalidProof();
    error NoManager();
    error Expired();

    /// The genesis manager's public key. Zero where there is none.
    function _genesisMaterial() internal view virtual returns (bytes32);

    /// The genesis manager's profile. Never one-time.
    function _genesisProfile() internal view virtual returns (bytes32) {
        return Profiles.LEAN_SPHINCS_F;
    }

    /// Run once, from the constructor: check the genesis key, keep a profile that
    /// is not built in, record the creation time and emit the bootstrap evidence
    /// for the genesis state that reads will compute.
    function _announce(Profile memory first, bytes32 material) internal {
        bytes32 id = first.id();
        if (id != _genesisProfile() || first.oneTime || !_present(id, first) || material == 0) revert InvalidKey();
        _keep(id, first);
        _created = uint64(block.timestamp);
        _live = 1;
        Plan memory plan = Plan(1, 0, id, material);
        (bytes32 hash,, bytes32 context, bytes32 stamp) = _genesis(material);
        emit Reset(1, hash);
        emit Configured(plan.profile, true);
        emit Configured(Profiles.LEAN_SPHINCS_160, true);
        emit Installed(stamp, 0, context, Registration.fact(Role.Bootstrap, plan.profile), 0, block.timestamp);
        Key memory k = _root(plan);
        emit Written(0, stamp, k);
        // As _authenticator, without its table in every member's creation code.
        address kind = Profiles.builtin(id) != 0 ? first.adapter : address(uint160(uint256(id)));
        emit SignerAdded(address(this), k.material, kind, _config(k));
    }

    function _config(Key memory k) private pure returns (bytes12) {
        return bytes12(uint96(k.rights));
    }

    /// A built-in profile's adapter. For any other profile the last 20 bytes of its ID, which is no contract: a
    /// manager can admit the genuine adapter with a verifier that accepts everything, and naming the adapter
    /// would then list a key of the genuine type that nobody has shown.
    function _authenticator(bytes32 id) private pure returns (address) {
        uint8 code = Profiles.builtin(id);
        return code != 0 ? Profiles.builtinProfile(code).adapter : address(uint160(uint256(id)));
    }

    /// Era 1's plan hash, group 0's head after the bootstrap write, its
    /// registration context and row 0's stamp.
    function _genesis(bytes32 material)
        private
        view
        returns (bytes32 hash, Head memory h, bytes32 context, bytes32 stamp)
    {
        Plan memory plan = Plan(1, 0, _genesisProfile(), material);
        hash = _genesisPlan(material);
        h = Head(
            keccak256(
                abi.encode(keccak256("Winterlock.write.v1"), bytes32(0), uint64(0), uint64(0), uint128(0), _root(plan))
            ),
            0,
            1
        );
        context = keccak256(abi.encode(_domainOf(hash), uint128(0), h));
        stamp = Registration.bind(0, Link(context, Registration.fact(Role.Bootstrap, plan.profile), 0));
    }

    /// Row 0 of era 1 is the genesis row until it is first written or deleted.
    function _genesisRow(uint128 row, uint64 e) private view returns (bool) {
        return row == 0 && e == 1 && !_rootWritten;
    }

    function era() public view returns (uint64 e) {
        e = _era;
        if (e == 0) e = 1;
    }

    function planHash() public view returns (bytes32) {
        if (_era != 0) return _planHash;
        return _genesisPlan(_genesisMaterial());
    }

    function _genesisPlan(bytes32 material) private view returns (bytes32) {
        return keccak256(abi.encode(Plan(1, 0, _genesisProfile(), material)));
    }

    function head(uint64 group) public view returns (Head memory) {
        Group memory g = _group(era(), group);
        return Head(g.digest, g.epoch, g.writes);
    }

    /// Group 0 of era 1 holds the genesis write until it is first changed. A
    /// changed head is never all zero: writes grow and a retirement raises the epoch.
    function _group(uint64 e, uint64 group) private view returns (Group memory g) {
        g = groups[e][group];
        if (e == 1 && group == 0 && g.writes == 0 && g.epoch == 0 && _created != 0) {
            (, Head memory h,,) = _genesis(_genesisMaterial());
            g = Group(h.digest, h.epoch, h.writes, 1);
        }
    }

    /// How many rows are live: every row for which rowAt returns a key, wherever it is. A wallet that knows fewer
    /// has a key it does not know of. An equal number says only that there is no further row: compare the known ones. A row whose profile was retired still counts, as rowAt still returns it.
    function rowCount() external view returns (uint64) {
        return _live;
    }

    function rowAt(uint128 row) public view returns (Row memory r) {
        uint64 e = era();
        if (!_genesisRow(row, e)) {
            r = _load(row);
        } else if (_created != 0) {
            bytes32 material = _genesisMaterial();
            (,,, bytes32 stamp) = _genesis(material);
            r = Row(_root(Plan(1, 0, _genesisProfile(), material)), stamp, 1, 0);
        }
        // The genesis head's epoch is 0, as stored.
        if (r.era != e || r.epoch != groups[e][uint64(row >> 64)].epoch) delete r;
    }

    function _load(uint128 row) private view returns (Row memory r) {
        Stored storage s = rows[row];
        uint8 code = s.builtin;
        r.key = Key(code == 0 ? s.profile : Profiles.builtinId(code), s.material, s.scope, s.start, s.height, s.rights);
        r.stamp = s.stamp;
        r.era = s.era;
        r.epoch = s.epoch;
    }

    function _store(uint128 row, Key memory k, bytes32 stamp, uint64 e, uint64 epoch) private {
        uint8 code = Profiles.builtin(k.profile);
        rows[row] = Stored(
            k.material, stamp, k.scope, k.start, k.height, k.rights, code, e, epoch, code == 0 ? k.profile : bytes32(0)
        );
        if (row == 0) _rootWritten = true;
    }

    /// Consult only for a live row. Group retirement and reset invalidate
    /// rows lazily, exactly as for their keys and registration stamps.
    function historyRoot(uint128 row) public view returns (bytes32) {
        if (!_genesisRow(row, era())) return dated[row];
        if (_created == 0) return 0;
        (,,, bytes32 stamp) = _genesis(_genesisMaterial());
        return Registration.date(0, stamp, _created);
    }

    function retired(bytes32 id) external view returns (bool) {
        return status[id].retired;
    }

    /// The genesis profile and leanSPHINCS:160-v1 are admitted in era 1 without a stored word.
    function _admitted(bytes32 id) private view returns (bool) {
        uint64 e = era();
        return status[id].admitted == e || (e == 1 && (id == Profiles.LEAN_SPHINCS_160 || id == _genesisProfile()));
    }

    function active(bytes32 id) public view returns (bool) {
        return _admitted(id) && !status[id].retired && _present(id, _profile(id));
    }

    /// A built-in profile needs only its pinned verifier, which the owner calls
    /// directly. Any other profile needs its adapter and its dependency. Every
    /// caller passes the descriptor whose ID is `id`.
    function _present(bytes32 id, Profile memory p) private view returns (bool) {
        return Profiles.builtin(id) != 0 ? p.dependency.codehash == p.dependencyRuntime : p.present();
    }

    function profileOf(bytes32 id) external view returns (Profile memory) {
        return _profile(id);
    }

    /// Built-in profiles come from code. The table never holds them.
    function _profile(bytes32 id) private view returns (Profile memory) {
        uint8 code = Profiles.builtin(id);
        return code != 0 ? Profiles.builtinProfile(code) : profiles[id];
    }

    function _oneTime(bytes32 id) private view returns (bool) {
        uint8 code = Profiles.builtin(id);
        return code != 0 ? Profiles.builtinProfile(code).oneTime : profiles[id].oneTime;
    }

    function _keep(bytes32 id, Profile memory p) private {
        if (Profiles.builtin(id) == 0) profiles[id] = p;
    }

    /// Every management statement names the last second at which it may land, by
    /// block timestamp. An Arbitrum block may carry a time up to 24 hours early, and
    /// a transaction forced in through its delayed inbox keeps the time it entered,
    /// so there a statement can land up to about a day after its deadline.
    function _current(uint64 deadline) private view {
        if (block.timestamp > deadline) revert Expired();
    }

    function _manager(uint128 row) private view {
        Key memory k = rowAt(row).key;
        if (k.rights & MANAGE == 0 || !active(k.profile)) revert NoManager();
    }

    function _verify(Key memory k, bytes32 digest, uint64 index, bytes calldata proof) private view {
        bytes32 id = k.profile;
        if (!_admitted(id) || status[id].retired) revert Inactive();
        uint8 code = Profiles.builtin(id);
        bool valid = code != 0
            ? Profiles.checkBuiltin(code, k.material, digest, index, k.height, proof)
            : profiles[id].check(k.material, digest, index, k.height, proof);
        if (!valid) revert InvalidProof();
    }

    function _domain() private view returns (bytes32) {
        return _domainOf(planHash());
    }

    function _domainOf(bytes32 plan) private view returns (bytes32) {
        return keccak256(abi.encode(keccak256("Winterlock.flat.v1"), block.chainid, address(this), plan));
    }

    function _statement(Op op, uint128 signer, bytes32 body) private view returns (bytes32) {
        return _statementOf(op, signer, rowAt(signer).stamp, body);
    }

    /// For a caller that has already read the signer's row.
    function _statementOf(Op op, uint128 signer, bytes32 stamp, bytes32 body) private view returns (bytes32) {
        return keccak256(abi.encode(_domain(), op, signer, stamp, body));
    }

    function configureDigest(uint128 signer, bytes32 id, bool enable, uint64 deadline) public view returns (bytes32) {
        return _statement(Op.Configure, signer, keccak256(abi.encode(id, enable, deadline)));
    }

    /// Retirement works even when the adapter is unavailable or never admitted.
    function configure(uint128 signer, Profile calldata p, bool enable, Signed calldata signed, uint128 survivor)
        external
    {
        _manager(signer);
        _current(signed.deadline);
        bytes32 id = p.id();
        if (status[id].retired) revert Inactive();
        _verify(rowAt(signer).key, configureDigest(signer, id, enable, signed.deadline), 0, signed.proof);
        if (enable) {
            if (_admitted(id) || !_present(id, p)) revert Inactive();
            _keep(id, p);
            status[id].admitted = era();
        } else {
            status[id].retired = true;
        }
        _manager(survivor);
        emit Configured(id, enable);
    }

    function editDigest(uint128 signer, uint128 target, Key calldata next, bool possession, uint64 deadline)
        public
        view
        returns (bytes32)
    {
        return _statement(
            possession ? Op.Possess : Op.Edit,
            signer,
            keccak256(abi.encode(target, head(uint64(target >> 64)), next, deadline))
        );
    }

    function _allowed(uint128 signer, uint128 target, Key memory k, Key calldata next, bool empty) private pure {
        if (signer == target) {
            if (k.rights & ROTATE == 0 || k.rights != next.rights || k.scope != next.scope) revert Forbidden();
        } else if (k.rights & MANAGE == 0) {
            if (
                signer >> 64 != target >> 64 || !empty || next.height == 0 || k.rights & (ISSUE | TX) != (ISSUE | TX)
                    || (k.scope != address(0) && k.scope != next.scope)
            ) {
                revert Forbidden();
            }
        }
    }

    function _valid(Key calldata k) private view {
        // Ordinary masks occupy 1..31. RECOVER alone is the only other valid mask.
        if (!active(k.profile) || k.material == 0 || k.rights == 0 || k.rights > RECOVER) revert InvalidKey();
        if (_oneTime(k.profile)) {
            if (k.height == 0 || k.height > 64 || k.rights != TX || k.scope == address(0)) revert InvalidKey();
        } else if (k.height != 0 || k.start != 0 || (k.rights & (MANAGE | RECOVER) != 0 && k.scope != address(0))) {
            revert InvalidKey();
        }
    }

    /// An all-zero key removes the target. An edit always binds the current
    /// target head. The unsigned survivor is only a final-state lookup hint.
    /// The possession proof signs the same deadline as the grant.
    function edit(
        uint128 signer,
        uint128 target,
        Key calldata next,
        Signed calldata grant,
        bytes calldata possession,
        uint128 survivor
    ) external {
        _current(grant.deadline);
        Row memory issuer = rowAt(signer);
        Row memory old = rowAt(target);
        bool empty = old.stamp == 0;
        _allowed(signer, target, issuer.key, next, empty);
        _verify(issuer.key, editDigest(signer, target, next, false, grant.deadline), 0, grant.proof);
        if (next.profile == 0) {
            Key memory blank;
            if (empty || keccak256(abi.encode(next)) != keccak256(abi.encode(blank)) || possession.length != 0) {
                revert InvalidKey();
            }
            _advance(target, next, true);
            delete rows[target];
            delete dated[target];
            if (target == 0) _rootWritten = true;
            emit Written(target, 0, next);
            _removed(old.key);
        } else {
            _valid(next);
            bytes32 extra = 0;
            if (next.height == 0) {
                _verify(next, editDigest(signer, target, next, true, grant.deadline), 0, possession);
                extra = Registration.fact(Role.Possession, next.profile);
            } else if (possession.length != 0) {
                revert InvalidProof();
            }
            if (!empty) _removed(old.key);
            _install(
                target,
                next,
                historyRoot(signer),
                issuer.stamp,
                Registration.fact(Role.Grant, issuer.key.profile),
                extra,
                !empty
            );
        }
        _manager(survivor);
    }

    function _removed(Key memory k) private {
        emit SignerRemoved(address(this), k.material, _authenticator(k.profile), _config(k));
    }

    function retireDigest(uint128 signer, uint64 group, uint64 deadline) public view returns (bytes32) {
        return _statement(Op.RetireGroup, signer, keccak256(abi.encode(group, head(group).epoch, deadline)));
    }

    function retireGroup(uint128 signer, uint64 group, Signed calldata signed, uint128 survivor) external {
        _manager(signer);
        _current(signed.deadline);
        if (signer >> 64 == group) revert Forbidden();
        _verify(rowAt(signer).key, retireDigest(signer, group, signed.deadline), 0, signed.proof);
        uint64 e = era();
        Group memory g = _group(e, group);
        uint64 epoch = g.epoch + 1;
        _storeGroup(e, group, Group(0, epoch, 0, 0));
        unchecked {
            _live -= g.live;
        }
        _manager(survivor);
        emit GroupRetired(group, epoch);
    }

    function resetDigest(uint128 signer, Plan calldata next, bool accepting, uint64 deadline)
        public
        view
        returns (bytes32)
    {
        return _statement(
            accepting ? Op.Accept : Op.Release,
            signer,
            keccak256(abi.encode(head(uint64(signer >> 64)), next, deadline))
        );
    }

    /// The release and the acceptance each carry their own deadline: a release
    /// signed in advance can stay valid while the successor's consent expires soon.
    function reset(uint128 signer, Plan calldata next, Signed calldata release, Signed calldata acceptance) external {
        _current(release.deadline);
        _current(acceptance.deadline);
        Row memory issuer = rowAt(signer);
        if (issuer.key.rights != RECOVER) _manager(signer);
        // A shared plan can reconcile different chains, but a single reset cannot
        // consume an arbitrary number of eras. Short-circuiting excludes underflow.
        uint64 current = era();
        unchecked {
            if (next.era <= current || next.era - current > (1 << 32)) revert InvalidKey();
        }
        if (
            next.material == 0 || _oneTime(next.profile)
                || (issuer.key.profile == next.profile && issuer.key.material == next.material)
        ) revert InvalidKey();
        _verify(issuer.key, resetDigest(signer, next, false, release.deadline), 0, release.proof);
        _verify(_root(next), resetDigest(signer, next, true, acceptance.deadline), 0, acceptance.proof);
        _begin(
            next,
            historyRoot(signer),
            issuer.stamp,
            Registration.fact(Role.Release, issuer.key.profile),
            Registration.fact(Role.Acceptance, next.profile)
        );
        _manager(next.row);
    }

    function _root(Plan memory plan) private pure returns (Key memory) {
        return Key(plan.profile, plan.material, address(0), 0, 0, MANAGE | ROTATE);
    }

    /// Only reset begins an era: next.era exceeds the current era, so it is at least 2.
    function _begin(Plan memory plan, bytes32 oldRoot, bytes32 prior, bytes32 authority, bytes32 acceptance) private {
        bytes32 hash = keccak256(abi.encode(plan));
        _era = plan.era;
        _live = 0;
        _planHash = hash;
        status[plan.profile].admitted = plan.era;
        emit Reset(plan.era, hash);
        emit Configured(plan.profile, true);
        _install(plan.row, _root(plan), oldRoot, prior, authority, acceptance, false);
    }

    /// `was`: whether the target holds a live row before this write.
    function _advance(uint128 target, Key memory k, bool was) private returns (Head memory) {
        uint64 e = era();
        uint64 group = uint64(target >> 64);
        Group memory g = _group(e, group);
        g.digest = keccak256(abi.encode(keccak256("Winterlock.write.v1"), g.digest, g.epoch, g.writes, target, k));
        g.writes++;
        unchecked {
            if (k.profile == 0) {
                g.live--;
                _live--;
            } else if (!was) {
                g.live++;
                _live++;
            }
        }
        _storeGroup(e, group, g);
        return Head(g.digest, g.epoch, g.writes);
    }

    /// A group's two words, each written once. Solidity would write the second one field by field.
    function _storeGroup(uint64 e, uint64 group, Group memory g) private {
        Group storage s = groups[e][group];
        s.digest = g.digest;
        uint256 counters = uint256(g.live) << 128 | uint256(g.writes) << 64 | g.epoch;
        assembly ("memory-safe") {
            sstore(add(s.slot, 1), counters)
        }
    }

    function _install(
        uint128 target,
        Key memory k,
        bytes32 oldRoot,
        bytes32 prior,
        bytes32 authority,
        bytes32 acceptance,
        bool was
    ) private {
        Head memory h = _advance(target, k, was);
        bytes32 context = keccak256(abi.encode(_domain(), target, h));
        bytes32 stamp = Registration.bind(prior, Link(context, authority, acceptance));
        _store(target, k, stamp, era(), h.epoch);
        dated[target] = Registration.date(oldRoot, stamp, block.timestamp);
        emit Installed(stamp, prior, context, authority, acceptance, block.timestamp);
        emit Written(target, stamp, k);
        emit SignerAdded(address(this), k.material, _authenticator(k.profile), _config(k));
    }

    function approvalDigest(Vote memory v) public view returns (bytes32) {
        return _statement(Op.Approve, v.row, keccak256(abi.encode(v)));
    }

    function _vote(Vote memory v, bytes calldata proof) internal view returns (bytes32 profile, bytes32 stamp) {
        Row memory r = rowAt(v.row);
        Key memory k = r.key;
        if (
            v.account == address(0) || (k.scope != address(0) && k.scope != v.account)
                || k.rights & (v.message ? MESSAGE : TX) == 0 || v.which > 1
        ) revert Forbidden();
        uint64 index = 0;
        if (k.height != 0) {
            if (v.message || v.nonce < k.start || v.nonce - k.start >= (uint256(1) << (k.height - 1))) {
                revert Forbidden();
            }
            index = uint64(2 * (v.nonce - k.start) + v.which);
        } else if (v.which != 0) {
            revert Forbidden();
        }
        _verify(k, _statementOf(Op.Approve, v.row, r.stamp, keccak256(abi.encode(v))), index, proof);
        return (k.profile, r.stamp);
    }
}
