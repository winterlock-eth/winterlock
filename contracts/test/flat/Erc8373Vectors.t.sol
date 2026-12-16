// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Vm} from "forge-std/Vm.sol";
import {console} from "forge-std/Test.sol";
import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";
import {IGuardManager} from "safe-v1.5.0/interfaces/IGuardManager.sol";
import {SafeHarness, SafeRelease, SafeTx, OwnerSignature} from "../utils/SafeHarness.sol";
import {TestProfile} from "./FlatOwner.t.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../../src/flat/FlatSafeOwner.sol";
import {FlatTransactionGuard} from "../../src/flat/FlatTransactionGuard.sol";
import {Profiles, Profile} from "../../src/flat/Profiles.sol";
import {Registration, Role} from "../../src/flat/Registration.sol";
import {DEADLINE} from "./Signed.sol";
import {MemberFixture} from "./Members.sol";

/// Runs the ERC-8373 conformance cases as test/fixtures/erc8373/cases.json translates
/// them (see the README there). For each scenario it creates a member, a Safe whose only
/// owner is the member and a FlatTransactionGuard, carries out the scenario's steps in
/// local Forge state at their times, and lets the device vote on a payment. A mapped case
/// must give the ERC-8373 decision; a difference case must give the answer the case file
/// records for Winterlock. Profile L is the member's built-in leanSPHINCS-f, signed through
/// the stand-in; M and T use the symbolic verifier, as in FlatCutoff.t.sol.
abstract contract Erc8373VectorsTest is MemberFixture {
    using Profiles for Profile;
    using SafeHarness for ISafe;

    string constant CASES = "test/fixtures/erc8373/cases.json";
    address constant RECIPIENT = address(0x8373);
    bytes constant INVALID = abi.encode(bytes32("not a signature"));

    SafeRelease release;
    Profile legacy;
    Profile modern;
    Profile tree;

    // State of the running scenario. revertToState discards it after each run.
    FlatSafeOwner member;
    ISafe safe;
    FlatTransactionGuard guard;
    mapping(bytes32 => bytes) paths;
    mapping(bytes32 => string) profileOf;

    function version() internal pure virtual returns (string memory);

    function setUp() public {
        deployShared();
        release = SafeHarness.deployRelease(version());
        address adapter = address(new TestProfile());
        legacy = Profiles.leanSphincsF();
        modern = Profile(adapter, adapter.codehash, address(0), 0, "test PQ", false);
        tree = Profile(adapter, adapter.codehash, address(0), 0, "test WOTS", true);
    }

    function test_cutoff_vectors() public {
        runSet("cutoff");
    }

    function test_rotation_vectors() public {
        runSet("rotation");
    }

    function test_revocation_vectors() public {
        runSet("revocation");
    }

    function test_successor_paths_vectors() public {
        runSet("successor_paths");
    }

    function runSet(string memory set) internal {
        string memory doc = vm.readFile(CASES);
        uint256 cases;
        uint256 runs;
        uint256 failures;
        uint256 snapshot = vm.snapshotState();
        for (uint256 i; vm.keyExistsJson(doc, string.concat(at(".cases", i), ".id")); ++i) {
            string memory c = at(".cases", i);
            if (!eq(vm.parseJsonString(doc, string.concat(c, ".source.set")), set)) continue;
            ++cases;
            string memory id = vm.parseJsonString(doc, string.concat(c, ".id"));
            for (uint256 j; vm.keyExistsJson(doc, string.concat(at(string.concat(c, ".scenarios"), j), ".asserts")); ++j) {
                ++runs;
                string memory s = at(string.concat(c, ".scenarios"), j);
                string memory name = vm.keyExistsJson(doc, string.concat(s, ".label"))
                    ? string.concat(id, " (", vm.parseJsonString(doc, string.concat(s, ".label")), ")")
                    : id;
                string memory asserts = vm.parseJsonString(doc, string.concat(s, ".asserts"));
                try this.runScenario(s) returns (string memory outcome) {
                    console.log(string.concat("ok   ", name, ": ", outcome, ", as the ", asserts, " expects"));
                } catch Error(string memory reason) {
                    ++failures;
                    console.log(string.concat("FAIL ", name, ": ", reason));
                } catch (bytes memory data) {
                    ++failures;
                    console.log(string.concat("FAIL ", name, ": unexpected revert ", vm.toString(data)));
                }
                vm.revertToState(snapshot);
            }
        }
        string memory summary = string.concat(".summary.", set);
        assertEq(cases, vm.parseJsonUint(doc, string.concat(summary, ".total")), "cases read");
        assertEq(runs, vm.parseJsonUint(doc, string.concat(summary, ".scenarios")), "scenarios run");
        assertEq(failures, 0, "scenarios with another result than expected");
    }

    /// Runs one scenario and returns its result. Reverts with a reason when a step or
    /// the vote does not give what the case file expects.
    function runScenario(string memory s) external returns (string memory) {
        require(msg.sender == address(this));
        string memory doc = vm.readFile(CASES);
        for (uint256 n; vm.keyExistsJson(doc, string.concat(at(string.concat(s, ".keys"), n), ".name")); ++n) {
            string memory k = at(string.concat(s, ".keys"), n);
            profileOf[keccak256(bytes(vm.parseJsonString(doc, string.concat(k, ".name"))))] =
                vm.parseJsonString(doc, string.concat(k, ".profile"));
        }
        uint256 previous;
        for (uint256 n; vm.keyExistsJson(doc, string.concat(at(string.concat(s, ".steps"), n), ".action")); ++n) {
            string memory p = at(string.concat(s, ".steps"), n);
            uint256 time = vm.parseJsonUint(doc, string.concat(p, ".at"));
            require(time >= previous, "steps out of time order");
            previous = time;
            vm.warp(time);
            perform(doc, s, p, n);
        }
        return vote(doc, s);
    }

    function perform(string memory doc, string memory s, string memory p, uint256 n) internal {
        string memory action = text(doc, p, ".action");
        if (eq(action, "create")) {
            create(doc, s, p);
            return;
        }
        vm.recordLogs();
        bool done = eq(action, "remove") ? remove(doc, p) : install(doc, p, eq(action, "rotate"));
        Vm.Log[] memory logs = vm.getRecordedLogs();
        string memory label = string.concat(
            "step ", vm.toString(n), " (", action, " at ", vm.toString(vm.parseJsonUint(doc, string.concat(p, ".at"))), ") "
        );
        require(done == eq(text(doc, p, ".expect"), "ok"), string.concat(label, done ? "succeeded" : "was refused"));
        if (done && !eq(action, "remove")) record(doc, p, logs);
    }

    function create(string memory doc, string memory s, string memory p) internal {
        vm.recordLogs();
        member = newMember(bytes32(bytes(text(doc, p, ".key"))));
        record(doc, p, vm.getRecordedLogs());
        configure(doc, p, modern);
        configure(doc, p, tree);

        address[] memory owners = new address[](1);
        owners[0] = address(member);
        safe = SafeHarness.createSafe(release, owners, 1, 8373);
        vm.deal(address(safe), 1 ether);
        uint256 count;
        while (vm.keyExistsJson(doc, at(string.concat(s, ".allowed"), count))) ++count;
        bytes32[] memory allowed = new bytes32[](count);
        for (uint256 n; n < count; ++n) {
            allowed[n] = factOf(vm.parseJsonString(doc, at(string.concat(s, ".allowed"), n)));
        }
        uint256 cap = vm.parseJsonUint(doc, ".winterlock.link_cap");
        guard = new FlatTransactionGuard(address(safe), keccak256(proxyOf(implementation)), cap, allowed);
        vm.prank(address(safe));
        IGuardManager(address(safe)).setGuard(address(guard));
        for (uint256 n; vm.keyExistsJson(doc, string.concat(at(string.concat(s, ".cutoffs"), n), ".fact")); ++n) {
            string memory c = at(string.concat(s, ".cutoffs"), n);
            vm.prank(address(safe));
            guard.setCutoff(factOf(text(doc, c, ".fact")), vm.parseJsonUint(doc, string.concat(c, ".limit")));
        }
    }

    /// The genesis key admits the profiles M and T.
    function configure(string memory doc, string memory p, Profile memory profile) internal {
        bytes32 digest = member.configureDigest(0, profile.id(), true, DEADLINE);
        member.configure(0, profile, true, FlatOwner.Signed(DEADLINE, sign(text(doc, p, ".key"), digest)), 0);
    }

    /// A grant into a row, or a rotation of a row by its own key. The issuer is the
    /// surviving manager the owner checks after the edit.
    function install(string memory doc, string memory p, bool rotate) internal returns (bool) {
        uint128 target = rowOf(doc, text(doc, p, ".row"));
        uint128 issuer = rotate ? target : rowOf(doc, text(doc, p, ".issuer"));
        string memory name = text(doc, p, ".key");
        FlatOwner.Key memory k = keyOf(name);
        bytes memory grant = proof(doc, p, member.editDigest(issuer, target, k, false, DEADLINE));
        bytes memory possession;
        if (vm.keyExistsJson(doc, string.concat(p, ".possession"))) {
            bytes32 digest = member.editDigest(issuer, target, k, true, DEADLINE);
            possession = eq(text(doc, p, ".possession"), "valid") ? sign(name, digest) : INVALID;
        }
        try member.edit(issuer, target, k, FlatOwner.Signed(DEADLINE, grant), possession, issuer) {
            return true;
        } catch {
            return false;
        }
    }

    function remove(string memory doc, string memory p) internal returns (bool) {
        uint128 target = rowOf(doc, text(doc, p, ".row"));
        uint128 issuer = rowOf(doc, text(doc, p, ".issuer"));
        FlatOwner.Key memory blank;
        bytes memory grant = proof(doc, p, member.editDigest(issuer, target, blank, false, DEADLINE));
        try member.edit(issuer, target, blank, FlatOwner.Signed(DEADLINE, grant), "", issuer) {
            return true;
        } catch {
            return false;
        }
    }

    /// Checks the one Installed event of a step against the step's stated facts and
    /// time, and extends the evidence: the path of the issuer's stamp plus this link.
    function record(string memory doc, string memory p, Vm.Log[] memory logs) internal {
        uint256 found;
        for (uint256 n; n < logs.length; ++n) {
            if (logs[n].emitter != address(member) || logs[n].topics[0] != FlatOwner.Installed.selector) continue;
            ++found;
            (, bytes32 authority, bytes32 acceptance, uint256 installedAt) =
                abi.decode(logs[n].data, (bytes32, bytes32, bytes32, uint256));
            require(authority == factOf(text(doc, p, ".link.authority")), "authority fact differs from the case file");
            require(acceptance == factOf(text(doc, p, ".link.acceptance")), "acceptance fact differs from the case file");
            require(installedAt == block.timestamp, "installation time differs from the block time");
            paths[logs[n].topics[1]] = bytes.concat(paths[logs[n].topics[2]], logs[n].data);
        }
        require(found == 1, "not exactly one installation");
    }

    function vote(string memory doc, string memory s) internal returns (string memory result) {
        string memory v = string.concat(s, ".vote");
        uint128 row = rowOf(doc, text(doc, v, ".row"));
        bytes memory recorded = paths[member.rowAt(row).stamp];
        result = pay(row, evidenceOf(doc, v, recorded));
        string memory e = string.concat(s, ".expected");
        string memory expected = text(doc, e, ".result");
        if (eq(expected, "refused")) expected = string.concat("refused by the ", text(doc, e, ".refused_by"));
        require(eq(result, expected), string.concat(result, ", expected ", expected));
        if (vm.keyExistsJson(doc, string.concat(v, ".recorded_path_counts"))) {
            require(guard.preview(tree.id(), member.historyRoot(row), recorded), "the recorded path does not count");
            result = string.concat(result, "; the recorded path counts");
        }
    }

    /// The evidence the vote carries: the recorded path, no path, or the recorded
    /// path with the last link's installation time replaced by the claimed time.
    function evidenceOf(string memory doc, string memory v, bytes memory recorded)
        internal
        pure
        returns (bytes memory evidence)
    {
        string memory mode = text(doc, v, ".evidence");
        if (eq(mode, "path")) return recorded;
        if (eq(mode, "none")) return "";
        require(eq(mode, "claimed_time") && recorded.length >= 128, "unknown evidence mode");
        evidence = bytes.concat(recorded);
        uint256 claimed = vm.parseJsonUint(doc, string.concat(v, ".claimed_time"));
        // The installation time is the last word of a link.
        assembly ("memory-safe") {
            mstore(add(evidence, mload(evidence)), claimed)
        }
    }

    /// The device's vote on a payment of 1 wei: the preview and the Safe must agree.
    function pay(uint128 row, bytes memory evidence) internal returns (string memory) {
        bool live = member.rowAt(row).stamp != 0;
        bool previewed = live && guard.preview(tree.id(), member.historyRoot(row), evidence);
        SafeTx memory t = SafeHarness.transfer(RECIPIENT, 1, safe.nonce());
        (bool executed, bytes memory reply) =
            address(safe).call(SafeHarness.execCalldata(t, bundle(row, t, evidence)));
        if (executed) {
            require(abi.decode(reply, (bool)) && RECIPIENT.balance == 1, "payment not made");
            require(previewed, "preview refused a vote that the Safe counted");
            return "counts";
        }
        require(!previewed, "preview accepted a vote that the Safe refused");
        bool byGuard = reply.length >= 4 && bytes4(reply) == FlatTransactionGuard.PolicyDenied.selector;
        require(byGuard || !live, "the owner refused the vote of a live row");
        return byGuard ? "refused by the guard" : "refused by the owner";
    }

    function bundle(uint128 row, SafeTx memory t, bytes memory evidence) internal view returns (bytes memory) {
        FlatOwner.Vote memory v = FlatOwner.Vote(row, address(safe), safe.hash(t), false, t.nonce, 0);
        bytes32 material = member.rowAt(row).key.material;
        bytes memory signature = abi.encode(keccak256(abi.encode(material, member.approvalDigest(v), uint64(0))));
        OwnerSignature[] memory sigs = new OwnerSignature[](1);
        bytes memory envelope = bytes.concat(
            abi.encode(row, uint8(0)), SafeHarness.words(t), abi.encode(signature.length), signature, evidence
        );
        sigs[0] = SafeHarness.contractSig(address(member), envelope);
        return SafeHarness.pack(sigs);
    }

    // ── Keys, signatures and facts ──────────────────────────────────────────

    /// Manager keys (rights manage and rotate) for L and M; a one-time transaction
    /// key scoped to the Safe, first nonce 0 and height 2, for T.
    function keyOf(string memory name) internal view returns (FlatOwner.Key memory) {
        bytes32 material = bytes32(bytes(name));
        string memory profile = profileOf[keccak256(bytes(name))];
        if (eq(profile, "T")) return FlatOwner.Key(tree.id(), material, address(safe), 0, 2, member.TX());
        return FlatOwner.Key(profileId(profile), material, address(0), 0, 0, member.MANAGE() | member.ROTATE());
    }

    function proof(string memory doc, string memory p, bytes32 digest) internal returns (bytes memory) {
        string memory kind = text(doc, p, ".proof");
        if (eq(kind, "missing")) return "";
        if (eq(kind, "invalid")) return INVALID;
        require(eq(kind, "valid"), "unknown proof kind");
        return sign(text(doc, p, ".signer"), digest);
    }

    function sign(string memory name, bytes32 digest) internal returns (bytes memory) {
        bytes32 material = bytes32(bytes(name));
        string memory profile = profileOf[keccak256(bytes(name))];
        if (eq(profile, "L")) return standIn(material, digest);
        require(eq(profile, "M") || eq(profile, "T"), "key without profile");
        return abi.encode(keccak256(abi.encode(material, digest, uint64(0))));
    }

    function profileId(string memory profile) internal view returns (bytes32) {
        if (eq(profile, "L")) return legacy.id();
        if (eq(profile, "M")) return modern.id();
        if (eq(profile, "T")) return tree.id();
        revert(string.concat("unknown profile ", profile));
    }

    function factOf(string memory name) internal view returns (bytes32) {
        if (eq(name, "none")) return 0;
        string[7] memory roles =
            ["Bootstrap", "Grant", "Possession", "Release", "Acceptance", "Transaction", "Message"];
        string[3] memory profiles = ["L", "M", "T"];
        for (uint256 r; r < roles.length; ++r) {
            for (uint256 q; q < profiles.length; ++q) {
                if (eq(name, string.concat(roles[r], "(", profiles[q], ")"))) {
                    return Registration.fact(Role(r), profileId(profiles[q]));
                }
            }
        }
        revert(string.concat("unknown fact ", name));
    }

    // ── JSON helpers ────────────────────────────────────────────────────────

    function rowOf(string memory doc, string memory name) internal pure returns (uint128) {
        return uint128(vm.parseJsonUint(doc, string.concat(".winterlock.rows.", name)));
    }

    function text(string memory doc, string memory p, string memory field) internal pure returns (string memory) {
        return vm.parseJsonString(doc, string.concat(p, field));
    }

    function at(string memory list, uint256 i) internal pure returns (string memory) {
        return string.concat(list, "[", vm.toString(i), "]");
    }

    function eq(string memory a, string memory b) internal pure returns (bool) {
        return keccak256(bytes(a)) == keccak256(bytes(b));
    }
}

contract Erc8373Vectors141Test is Erc8373VectorsTest {
    function version() internal pure override returns (string memory) {
        return "v1.4.1";
    }
}

contract Erc8373Vectors150Test is Erc8373VectorsTest {
    function version() internal pure override returns (string memory) {
        return "v1.5.0";
    }
}
