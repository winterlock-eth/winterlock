// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {FlatMigrationFixture} from "./flat/FlatSafe.t.sol";
import {StatelessKey, StatelessSigner} from "./utils/StatelessSignerF.sol";
import {Create2Deployment as Create2} from "../script/Create2Deployment.sol";
import {FlatOwnerDeployment as Deployment} from "../script/DeployFlatOwner.s.sol";
import {FlatPreflight} from "../script/FlatPreflight.s.sol";
import {FlatOwner} from "../src/flat/FlatOwner.sol";
import {Profiles, Profile} from "../src/flat/Profiles.sol";
import {DEADLINE, signed} from "./flat/Signed.sol";

/// Forge's disposable state only. Use public fixture keys and locally built Safe releases.
abstract contract FlatRehearsalTest is FlatMigrationFixture {
    using Profiles for Profile;

    // JSON-RPC quantities use the shortest hexadecimal representation, including for odd lengths.
    function _quantity(uint256 n) private pure returns (string memory) {
        bytes memory digits = bytes(vm.toString(bytes32(n)));
        uint256 i = 2;
        while (i < digits.length - 1 && digits[i] == "0") ++i;
        bytes memory result = new bytes(digits.length - i + 2);
        result[0] = "0";
        result[1] = "x";
        for (uint256 j = 2; j < result.length; ++j) {
            result[j] = digits[i++];
        }
        return string(result);
    }

    function test_rehearseDeployment() public {
        if (isFork()) {
            uint256 chain = vm.envUint("FLAT_FORK_CHAIN");
            uint256 height = vm.envUint("FLAT_FORK_BLOCK");
            require(height != 0 && vm.getBlockNumber() == height, "wrong fork block");
            // Forge can inject the default deployer even if the source chain has no code there.
            string memory params = string.concat('["', vm.toString(Create2.DEPLOYER), '","', _quantity(height), '"]');
            require(keccak256(vm.rpc("eth_getCode", params)) == keccak256(Create2.DEPLOYER_CODE), "wrong CREATE2 proxy");
            emit log_named_uint("fork block", height);
            _rehearse(chain);
            return;
        }

        // A missing fork must never silently pass with a locally inserted CREATE2 deployer.
        require(!vm.envExists("FLAT_FORK_CHAIN") && !vm.envExists("FLAT_FORK_BLOCK"), "expected a fork");
        vm.etch(Create2.DEPLOYER, Create2.DEPLOYER_CODE);
        uint256[3] memory ids = [uint256(1), 8453, 42161];
        bytes32[3] memory stamps;
        for (uint256 i; i < ids.length; ++i) {
            uint256 snapshot = vm.snapshotState();
            vm.chainId(ids[i]);
            stamps[i] = _rehearse(ids[i]);
            for (uint256 j; j < i; ++j) {
                assertNotEq(stamps[i], stamps[j]);
            }
            assertTrue(vm.revertToStateAndDelete(snapshot));
        }
    }

    function _rehearse(uint256 chain) private returns (bytes32 stamp) {
        FlatPreflight check = new FlatPreflight();
        check.preflight(chain);
        StatelessKey memory manager = key("CREATE2 rehearsal");
        bytes32 material = StatelessSigner.publicKey(manager);
        address predicted = Deployment.predict(material);
        require(predicted.code.length == 0 && vm.getNonce(predicted) == 0, "fixture member already occupied");
        string memory manifest = vm.readFile("flat-owner.json");
        uint256 before = vm.getNonce(Create2.DEPLOYER);
        address implementation = Deployment.deployShared();
        check.verifyShared(chain);
        assertEq(implementation, Deployment.predictCode());
        reusable = Deployment.initialProfile();
        d6 = Deployment.treeProfile();

        vm.recordLogs();
        owner = Deployment.deploy(material);
        assertEq(address(owner), predicted);
        assertEq(predicted.code, Deployment.memberRuntime(material));
        stamp = _bootstrap(material);
        uint256 installed = vm.getNonce(Create2.DEPLOYER);
        if (!isFork()) assertEq(installed - before, 8);
        _retry(implementation, material, stamp, installed);
        emit log_named_uint("chain", chain);
        emit log_named_bytes32("candidate SHA-256", sha256(bytes(manifest)));
        emit log_named_address("implementation", implementation);
        emit log_named_bytes32("implementation runtime hash", implementation.codehash);
        emit log_named_address("member", predicted);
        emit log_named_bytes32("member runtime hash", predicted.codehash);
        emit log_named_bytes32("initial stamp", stamp);
        emit log_named_uint("CREATE2 deployments", installed - before);
        _exercise(manager);

        // Re-running the initial deployment must not restore the retired credential.
        bytes32 rotated = owner.rowAt(0).stamp;
        _retry(implementation, material, rotated, installed);
        assertTrue(owner.retired(reusable.id()));
        check.verifyShared(chain);
    }

    function _exercise(StatelessKey memory manager) private {
        joinSafe(manager);
        emit log_named_string("Safe fixture", version());
        emit log_named_address("Safe", address(safe));
        StatelessKey memory successor = migrateManager(manager, Deployment.originalProfile());
        uint64 group = uint64(DEVICE >> 64);
        bytes32 stamp = owner.rowAt(0).stamp;
        assertNotEq(owner.rowAt(DEVICE).stamp, 0);
        owner.retireGroup(0, group, signed(StatelessSigner.sign(successor, owner.retireDigest(0, group, DEADLINE))), 0);
        assertEq(owner.rowAt(DEVICE).stamp, 0);
        assertEq(owner.head(group).epoch, 1);
        assertEq(owner.rowAt(0).stamp, stamp);
        emit log_named_bytes32("successor stamp", stamp);
    }

    function _bootstrap(bytes32 material) private view returns (bytes32) {
        bytes32 profile = reusable.id();
        assertEq(owner.era(), 1);
        assertEq(owner.planHash(), keccak256(abi.encode(FlatOwner.Plan(1, 0, profile, material))));
        assertTrue(owner.active(profile));
        assertFalse(owner.active(d6.id()));
        assertFalse(owner.active(Deployment.originalProfile().id()));
        FlatOwner.Key memory initial =
            FlatOwner.Key(profile, material, address(0), 0, 0, owner.MANAGE() | owner.ROTATE());
        FlatOwner.Row memory row = owner.rowAt(0);
        assertEq(abi.encode(row.key), abi.encode(initial));
        assertEq(row.era, 1);
        assertEq(row.epoch, 0);
        assertNotEq(row.stamp, 0);
        assertEq(owner.head(0).writes, 1);
        return row.stamp;
    }

    function _retry(address implementation, bytes32 material, bytes32 stamp, uint256 nonce) private {
        assertEq(Deployment.deployShared(), implementation);
        assertEq(address(Deployment.deploy(material)), address(owner));
        assertEq(vm.getNonce(Create2.DEPLOYER), nonce);
        assertEq(owner.rowAt(0).stamp, stamp);
    }
}

contract FlatRehearsal141Test is FlatRehearsalTest {
    function version() internal pure override returns (string memory) {
        return "v1.4.1";
    }
}

contract FlatRehearsal150Test is FlatRehearsalTest {
    function version() internal pure override returns (string memory) {
        return "v1.5.0";
    }
}
