// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// Copied into the isolated Forge project's script directory by check-storage.py.
import {FlatOwnerDeployment as Deployment} from "./DeployFlatOwner.s.sol";
import {Create2Deployment as Create2} from "./Create2Deployment.sol";
import {FlatOwner} from "../src/flat/FlatOwner.sol";
import {FlatSafeOwner} from "../src/flat/FlatSafeOwner.sol";
import {Profile, Profiles} from "../src/flat/Profiles.sol";

interface StorageVm {
    function etch(address account, bytes calldata code) external;
    function warp(uint256 timestamp) external;
    function load(address account, bytes32 slot) external view returns (bytes32);
    function readFile(string calldata path) external view returns (string memory);
    function parseJsonBytes32(string calldata json, string calldata key) external pure returns (bytes32);
    function parseJsonAddress(string calldata json, string calldata key) external pure returns (address);
    function parseJsonBool(string calldata json, string calldata key) external pure returns (bool);
    function parseJsonBytes(string calldata json, string calldata key) external pure returns (bytes memory);
}

/// Check member storage on the deterministic local fixture. Raw words show that
/// creation writes slot 0 only. The getters then show that the genesis computed
/// from the key in the member's code equals what the earlier constructor stored,
/// each value encoded independently here.
contract Bootstrap {
    StorageVm private constant VM = StorageVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    string[3] private names = ["leanSphincsF", "leanSphincsOriginal", "d6"];

    function run() external {
        string memory manifest = VM.readFile("flat-owner.json");
        checkBuiltins(manifest);
        bytes32 id = VM.parseJsonBytes32(manifest, ".profiles.leanSphincsF.id");
        VM.etch(Create2.DEPLOYER, Create2.DEPLOYER_CODE);
        address target = Deployment.deployShared();
        require(target.codehash == VM.parseJsonBytes32(manifest, ".contracts.FlatSafeOwner.runtimeKeccak256"));
        bytes memory prefix = VM.parseJsonBytes(manifest, ".member.runtimePrefix");
        require(keccak256(prefix) == VM.parseJsonBytes32(manifest, ".member.runtimePrefixKeccak256"));
        require(keccak256(prefix) == keccak256(Deployment.memberProxy()), "proxy prefix drift");
        checkImplementation(target, id);

        bytes32 pk = VM.parseJsonBytes32(manifest, ".member.example.material");
        address example = checkMember(pk, id, prefix, 1_765_000_000);
        require(example == VM.parseJsonAddress(manifest, ".member.example.address"), "example address drift");
        require(example.codehash == VM.parseJsonBytes32(manifest, ".member.example.runtimeKeccak256"));
        checkMember(bytes32(type(uint256).max), id, prefix, type(uint64).max);
    }

    /// Lean's constants, the manifest and Profiles.sol name the same three profiles.
    function checkBuiltins(string memory manifest) private view {
        for (uint8 code = 1; code <= 3; code++) {
            string memory key = string.concat(".profiles.", names[code - 1]);
            bytes32 id = Profiles.builtinId(code);
            Profile memory p = Profiles.builtinProfile(code);
            require(id == VM.parseJsonBytes32(manifest, string.concat(key, ".id")), "built-in ID drift");
            require(Profiles.id(p) == id && Profiles.builtin(id) == code, "built-in descriptor drift");
            require(
                p.adapter == VM.parseJsonAddress(manifest, string.concat(key, ".adapter"))
                    && p.runtime == VM.parseJsonBytes32(manifest, string.concat(key, ".runtime"))
                    && p.dependency == VM.parseJsonAddress(manifest, string.concat(key, ".dependency"))
                    && p.dependencyRuntime == VM.parseJsonBytes32(manifest, string.concat(key, ".dependencyRuntime"))
                    && p.parameters == VM.parseJsonBytes32(manifest, string.concat(key, ".parameters"))
                    && p.oneTime == VM.parseJsonBool(manifest, string.concat(key, ".oneTime")),
                "built-in profile drift"
            );
        }
        require(Profiles.builtin(bytes32(0)) == 0 && Profiles.builtin(~Profiles.LEAN_SPHINCS_F) == 0);
    }

    function slot(uint256 key, uint256 base) private pure returns (uint256) {
        return uint256(keccak256(abi.encode(key, base)));
    }

    function check(address member, uint256 key, bytes32 expected) private view {
        require(VM.load(member, bytes32(key)) == expected, "wrong constructor word");
    }

    function zero(address member, uint256 base, uint256 words) private view {
        for (uint256 i = 0; i < words; i++) {
            check(member, base + i, 0);
        }
    }

    function plan(bytes32 id, bytes32 pk) private pure returns (bytes32) {
        return keccak256(abi.encode(1, 0, id, pk));
    }

    /// The shared implementation has no genesis: its code is not 77 bytes long
    /// and it never ran a member constructor.
    function checkImplementation(address target, bytes32 id) private view {
        check(target, 0, 0);
        FlatSafeOwner owner = FlatSafeOwner(target);
        require(owner.era() == 1 && owner.planHash() == plan(id, 0), "implementation era");
        FlatOwner.Head memory h = owner.head(0);
        require(h.digest == 0 && h.epoch == 0 && h.writes == 0, "implementation head");
        require(owner.rowAt(0).stamp == 0 && owner.historyRoot(0) == 0, "implementation row");
        require(owner.active(id), "genesis profile admitted in era 1");
    }

    function checkMember(bytes32 pk, bytes32 id, bytes memory prefix, uint256 time) private returns (address) {
        VM.warp(time);
        address member = address(Deployment.deploy(pk));
        require(keccak256(member.code) == keccak256(bytes.concat(prefix, pk)), "member code");
        checkRaw(member, id, time);
        FlatSafeOwner owner = FlatSafeOwner(member);
        (bytes32 hash, bytes32 digest) = checkHead(owner, id, pk);
        bytes32 stamp = checkRow(owner, id, pk, hash, digest);
        bytes32 root = keccak256(abi.encode(keccak256("Winterlock.history.v3"), 0, stamp, time));
        require(owner.historyRoot(0) == root && owner.historyRoot(1) == 0, "genesis history root");
        // The genesis profile is admitted without a status word and served from code.
        require(owner.active(id) && !owner.retired(id) && !owner.active(~id), "genesis admission");
        require(Profiles.id(owner.profileOf(id)) == id, "genesis descriptor");
        return member;
    }

    /// Raw storage: slot 0 holds era 0, the creation time and row 0 unwritten.
    function checkRaw(address member, bytes32 id, uint256 time) private view {
        check(member, 0, bytes32(time << 64));
        check(member, 1, 0);
        zero(member, slot(0, slot(1, 2)), 2);
        zero(member, slot(1, slot(1, 2)), 2);
        zero(member, slot(0, 3), 5);
        zero(member, slot(1, 3), 5);
        zero(member, slot(1 << 64, 3), 5);
        zero(member, slot(uint256(id), 4), 6);
        check(member, slot(uint256(id), 5), 0);
        check(member, slot(uint256(~id), 5), 0);
        check(member, slot(0, 6), 0);
    }

    /// Computed genesis plan and head, as the earlier constructor stored them.
    function checkHead(FlatSafeOwner owner, bytes32 id, bytes32 pk) private view returns (bytes32 hash, bytes32 digest) {
        hash = plan(id, pk);
        require(owner.era() == 1 && owner.planHash() == hash, "genesis plan");
        digest = keccak256(abi.encode(keccak256("Winterlock.write.v1"), 0, 0, 0, 0, id, pk, 0, 0, 0, 3));
        FlatOwner.Head memory h = owner.head(0);
        require(h.digest == digest && h.epoch == 0 && h.writes == 1, "genesis head");
        h = owner.head(1);
        require(h.digest == 0 && h.epoch == 0 && h.writes == 0, "empty group");
    }

    function checkRow(FlatSafeOwner owner, bytes32 id, bytes32 pk, bytes32 hash, bytes32 digest)
        private
        view
        returns (bytes32 stamp)
    {
        bytes32 domain = keccak256(abi.encode(keccak256("Winterlock.flat.v1"), block.chainid, address(owner), hash));
        bytes32 context = keccak256(abi.encode(domain, 0, digest, 0, 1));
        bytes32 fact = keccak256(abi.encode(keccak256("Winterlock.fact.v1"), 0, id));
        stamp = keccak256(abi.encode(keccak256("Winterlock.registration.v1"), 0, context, fact, 0));
        FlatOwner.Row memory r = owner.rowAt(0);
        require(
            r.key.profile == id && r.key.material == pk && r.key.scope == address(0) && r.key.start == 0
                && r.key.height == 0 && r.key.rights == 3 && r.stamp == stamp && r.era == 1 && r.epoch == 0,
            "genesis row"
        );
        require(owner.rowAt(1).stamp == 0 && owner.rowAt(1 << 64).stamp == 0, "empty rows");
    }
}
