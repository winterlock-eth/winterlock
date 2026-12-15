// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Profile, Profiles} from "./Profiles.sol";
import {Registration, Link, Role} from "./Registration.sol";

/// Unaudited research candidate. Row IDs are group (high 64 bits) || local ID.
/// Only the relying account interprets policy. The concrete subclass must
/// authenticate the account, purpose, digest and nonce protocol before _vote.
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

    struct Plan {
        uint64 era;
        uint128 row;
        bytes32 profile;
        bytes32 material;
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
    uint64 public era;
    bytes32 public planHash;
    mapping(uint64 => mapping(uint64 => Head)) private groups;
    mapping(uint128 => Row) private rows;
    mapping(bytes32 => Profile) private profiles;
    mapping(bytes32 => uint64) private admitted;
    mapping(bytes32 => bool) public retired;

    /// Consult only for a live row. Group retirement and reset invalidate
    /// rows lazily, exactly as for their keys and registration stamps.
    mapping(uint128 => bytes32) public historyRoot;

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

    error Inactive();
    error Forbidden();
    error InvalidKey();
    error InvalidProof();
    error NoManager();

    constructor(Profile memory first, bytes32 material) {
        if (first.oneTime || !first.present() || material == 0) revert InvalidKey();
        bytes32 id = first.id();
        profiles[id] = first;
        _begin(Plan(1, 0, id, material), 0, 0, Registration.fact(Role.Bootstrap, id), 0);
    }

    function head(uint64 group) public view returns (Head memory) {
        return groups[era][group];
    }

    function rowAt(uint128 row) public view returns (Row memory r) {
        r = rows[row];
        if (r.era != era || r.epoch != groups[era][uint64(row >> 64)].epoch) delete r;
    }

    function active(bytes32 id) public view returns (bool) {
        return admitted[id] == era && !retired[id] && profiles[id].present();
    }

    function profileOf(bytes32 id) external view returns (Profile memory) {
        return profiles[id];
    }

    function _manager(uint128 row) private view {
        Key memory k = rowAt(row).key;
        if (k.rights & MANAGE == 0 || !active(k.profile)) revert NoManager();
    }

    function _verify(Key memory k, bytes32 digest, uint64 index, bytes calldata proof) private view {
        if (admitted[k.profile] != era || retired[k.profile]) revert Inactive();
        if (!profiles[k.profile].check(k.material, digest, index, k.height, proof)) revert InvalidProof();
    }

    function _domain() private view returns (bytes32) {
        return keccak256(abi.encode(keccak256("Winterlock.flat.v1"), block.chainid, address(this), planHash));
    }

    function _statement(Op op, uint128 signer, bytes32 body) private view returns (bytes32) {
        return keccak256(abi.encode(_domain(), op, signer, rowAt(signer).stamp, body));
    }

    function configureDigest(uint128 signer, bytes32 id, bool enable) public view returns (bytes32) {
        return _statement(Op.Configure, signer, keccak256(abi.encode(id, enable)));
    }

    /// Retirement works even when the adapter is unavailable or never admitted.
    function configure(uint128 signer, Profile calldata p, bool enable, bytes calldata proof, uint128 survivor)
        external
    {
        _manager(signer);
        bytes32 id = p.id();
        if (retired[id]) revert Inactive();
        _verify(rowAt(signer).key, configureDigest(signer, id, enable), 0, proof);
        if (enable) {
            if (admitted[id] == era || !p.present()) revert Inactive();
            profiles[id] = p;
            admitted[id] = era;
        } else {
            retired[id] = true;
        }
        _manager(survivor);
        emit Configured(id, enable);
    }

    function editDigest(uint128 signer, uint128 target, Key calldata next, bool possession)
        public
        view
        returns (bytes32)
    {
        return _statement(
            possession ? Op.Possess : Op.Edit, signer, keccak256(abi.encode(target, head(uint64(target >> 64)), next))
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
        if (profiles[k.profile].oneTime) {
            if (k.height == 0 || k.height > 64 || k.rights != TX || k.scope == address(0)) revert InvalidKey();
        } else if (k.height != 0 || k.start != 0 || (k.rights & (MANAGE | RECOVER) != 0 && k.scope != address(0))) {
            revert InvalidKey();
        }
    }

    /// An all-zero key removes the target. An edit always binds the current
    /// target head. The unsigned survivor is only a final-state lookup hint.
    function edit(
        uint128 signer,
        uint128 target,
        Key calldata next,
        bytes calldata proof,
        bytes calldata possession,
        uint128 survivor
    ) external {
        Row memory issuer = rowAt(signer);
        bool empty = rowAt(target).stamp == 0;
        _allowed(signer, target, issuer.key, next, empty);
        _verify(issuer.key, editDigest(signer, target, next, false), 0, proof);
        if (next.profile == 0) {
            Key memory blank;
            if (empty || keccak256(abi.encode(next)) != keccak256(abi.encode(blank)) || possession.length != 0) {
                revert InvalidKey();
            }
            _advance(target, next);
            delete rows[target];
            delete historyRoot[target];
            emit Written(target, 0, next);
        } else {
            _valid(next);
            bytes32 extra = 0;
            if (next.height == 0) {
                _verify(next, editDigest(signer, target, next, true), 0, possession);
                extra = Registration.fact(Role.Possession, next.profile);
            } else if (possession.length != 0) {
                revert InvalidProof();
            }
            _install(
                target,
                next,
                historyRoot[signer],
                issuer.stamp,
                Registration.fact(Role.Grant, issuer.key.profile),
                extra
            );
        }
        _manager(survivor);
    }

    function retireDigest(uint128 signer, uint64 group) public view returns (bytes32) {
        return _statement(Op.RetireGroup, signer, keccak256(abi.encode(group, groups[era][group].epoch)));
    }

    function retireGroup(uint128 signer, uint64 group, bytes calldata proof, uint128 survivor) external {
        _manager(signer);
        if (signer >> 64 == group) revert Forbidden();
        _verify(rowAt(signer).key, retireDigest(signer, group), 0, proof);
        Head storage h = groups[era][group];
        h.epoch++;
        h.digest = 0;
        h.writes = 0;
        _manager(survivor);
        emit GroupRetired(group, h.epoch);
    }

    function resetDigest(uint128 signer, Plan calldata next, bool accepting) public view returns (bytes32) {
        return
            _statement(
                accepting ? Op.Accept : Op.Release, signer, keccak256(abi.encode(head(uint64(signer >> 64)), next))
            );
    }

    function reset(uint128 signer, Plan calldata next, bytes calldata release, bytes calldata acceptance) external {
        Row memory issuer = rowAt(signer);
        if (issuer.key.rights != RECOVER) _manager(signer);
        // A shared plan can reconcile different chains, but a single reset cannot
        // consume an arbitrary number of eras. Short-circuiting excludes underflow.
        unchecked {
            if (next.era <= era || next.era - era > (1 << 32)) revert InvalidKey();
        }
        if (
            next.material == 0 || profiles[next.profile].oneTime
                || (issuer.key.profile == next.profile && issuer.key.material == next.material)
        ) revert InvalidKey();
        _verify(issuer.key, resetDigest(signer, next, false), 0, release);
        _verify(_root(next), resetDigest(signer, next, true), 0, acceptance);
        _begin(
            next,
            historyRoot[signer],
            issuer.stamp,
            Registration.fact(Role.Release, issuer.key.profile),
            Registration.fact(Role.Acceptance, next.profile)
        );
        _manager(next.row);
    }

    function _root(Plan memory plan) private pure returns (Key memory) {
        return Key(plan.profile, plan.material, address(0), 0, 0, MANAGE | ROTATE);
    }

    function _begin(Plan memory plan, bytes32 oldRoot, bytes32 prior, bytes32 authority, bytes32 acceptance) private {
        era = plan.era;
        planHash = keccak256(abi.encode(plan));
        admitted[plan.profile] = era;
        emit Reset(era, planHash);
        emit Configured(plan.profile, true);
        _install(plan.row, _root(plan), oldRoot, prior, authority, acceptance);
    }

    function _advance(uint128 target, Key memory k) private returns (Head memory) {
        Head storage h = groups[era][uint64(target >> 64)];
        h.digest = keccak256(abi.encode(keccak256("Winterlock.write.v1"), h.digest, h.epoch, h.writes, target, k));
        h.writes++;
        return h;
    }

    function _install(
        uint128 target,
        Key memory k,
        bytes32 oldRoot,
        bytes32 prior,
        bytes32 authority,
        bytes32 acceptance
    ) private {
        Head memory h = _advance(target, k);
        bytes32 context = keccak256(abi.encode(_domain(), target, h));
        bytes32 stamp = Registration.bind(prior, Link(context, authority, acceptance));
        rows[target] = Row(k, stamp, era, h.epoch);
        historyRoot[target] = Registration.date(oldRoot, stamp, block.number);
        emit Installed(stamp, prior, context, authority, acceptance, block.number);
        emit Written(target, stamp, k);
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
        _verify(k, approvalDigest(v), index, proof);
        return (k.profile, r.stamp);
    }
}
