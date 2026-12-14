// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

// Copied into the isolated Forge project's script directory by check-storage.py.
import {FlatOwnerDeployment as Deployment} from "./DeployFlatOwner.s.sol";
import {Create2Deployment as Create2} from "./Create2Deployment.sol";
import {Profile} from "../src/flat/Profiles.sol";

interface StorageVm {
    function etch(address account, bytes calldata code) external;
    function load(address account, bytes32 slot) external view returns (bytes32);
    function readFile(string calldata path) external view returns (string memory);
    function parseJsonBytes32(string calldata json, string calldata key) external pure returns (bytes32);
}

/// Check raw member storage on the deterministic local fixture. No getters.
contract Bootstrap {
    StorageVm private constant VM = StorageVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function run() external {
        string memory manifest = VM.readFile("flat-owner.json");
        bytes32 id = VM.parseJsonBytes32(manifest, ".profiles.leanSphincsF.id");
        VM.etch(Create2.DEPLOYER, Create2.DEPLOYER_CODE);
        address target = Deployment.deployShared();
        require(target.codehash == VM.parseJsonBytes32(manifest, ".contracts.FlatSafeOwner.runtimeKeccak256"));
        bytes32 proxyHash = VM.parseJsonBytes32(manifest, ".member.runtimeKeccak256");
        checkMember(VM.parseJsonBytes32(manifest, ".member.example.material"), id, proxyHash);
        checkMember(bytes32(type(uint256).max), id, proxyHash);
    }

    function slot(uint256 key, uint256 base) private pure returns (uint256) {
        return uint256(keccak256(abi.encode(key, base)));
    }

    function check(address member, uint256 key, bytes32 expected) private view {
        require(VM.load(member, bytes32(key)) == expected, "wrong constructor word");
    }

    function checkMember(bytes32 pk, bytes32 id, bytes32 proxyHash) private {
        address member = address(Deployment.deploy(pk));
        require(member.codehash == proxyHash);
        bytes32 plan = keccak256(abi.encode(1, 0, id, pk));
        check(member, 0, bytes32(uint256(1)));
        check(member, 1, plan);

        uint256 base = slot(0, slot(1, 2));
        bytes32 digest = keccak256(abi.encode(keccak256("Winterlock.write.v1"), 0, 0, 0, 0, id, pk, 0, 0, 0, 3));
        check(member, base, digest);
        check(member, base + 1, bytes32(uint256(1) << 64));
        check(member, slot(1, slot(1, 2)), 0);
        check(member, slot(1, slot(1, 2)) + 1, 0);

        bytes32 domain = keccak256(abi.encode(keccak256("Winterlock.flat.v1"), block.chainid, member, plan));
        bytes32 context = keccak256(abi.encode(domain, 0, digest, 0, 1));
        bytes32 fact = keccak256(abi.encode(keccak256("Winterlock.fact.v1"), 0, id));
        bytes32 stamp = keccak256(abi.encode(keccak256("Winterlock.registration.v1"), 0, context, fact, 0));
        base = slot(0, 3);
        check(member, base, id);
        check(member, base + 1, pk);
        check(member, base + 2, bytes32(uint256(3) << 232));
        check(member, base + 3, stamp);
        check(member, base + 4, bytes32(uint256(1)));
        check(member, slot(1, 3) + 4, 0);
        check(member, slot(1 << 64, 3) + 4, 0);

        checkProfile(member, id);
    }

    function checkProfile(address member, bytes32 id) private view {
        Profile memory p = Deployment.initialProfile();
        require(keccak256(abi.encode(keccak256("Winterlock.profile.v1"), p)) == id);
        uint256 base = slot(uint256(id), 4);
        check(member, base, bytes32(uint256(uint160(p.adapter))));
        check(member, base + 1, p.runtime);
        check(member, base + 2, bytes32(uint256(uint160(p.dependency))));
        check(member, base + 3, p.dependencyRuntime);
        check(member, base + 4, 0);
        check(member, base + 5, 0);
        check(member, slot(uint256(id), 5), bytes32(uint256(1)));
        check(member, slot(uint256(id), 6), 0);
        check(member, slot(uint256(~id), 5), 0);
        check(member, slot(uint256(~id), 6), 0);
    }
}
