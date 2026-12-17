// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {Create2Deployment as Create2} from "../script/Create2Deployment.sol";
import {VerifierDeployment as Verifiers} from "../script/VerifierDeployment.sol";
import {FlatOwnerDeployment as Deployment} from "../script/DeployFlatOwner.s.sol";
import {FlatPreflight} from "../script/FlatPreflight.s.sol";

contract FlatPreflightHarness is FlatPreflight {
    function candidate(string memory json) external view {
        _candidate(json, false);
    }

    function inspect(uint256 expected, string memory json, bool required) external view {
        _chain(expected);
        _candidate(json, required);
    }
}

contract FlatPreflightTest is Test {
    FlatPreflightHarness private script;

    function setUp() public {
        script = new FlatPreflightHarness();
        vm.chainId(1);
        vm.etch(Create2.DEPLOYER, Create2.DEPLOYER_CODE);
    }

    function test_empty_and_partial_deployments() public {
        uint256[3] memory ids = [uint256(1), 8453, 42161];
        for (uint256 i; i < ids.length; ++i) {
            vm.chainId(ids[i]);
            script.preflight(ids[i]);
            vm.expectRevert("WotsVerifierD6 deployed code");
            script.verifyShared(ids[i]);
        }
        Verifiers.deployWotsVerifierD6();
        Verifiers.deployKeyVerifierF();
        script.preflight(42161);
        vm.expectRevert("LeanSphincsProfile deployed code");
        script.verifyShared(42161);
        assertEq(Deployment.predictCode().code.length, 0);
    }

    function test_all_shared_runtimes_required_and_checked() public {
        address implementation = Deployment.deployShared();
        script.verifyShared(1);
        script.preflight(1);
        string memory json = vm.readFile("flat-owner.json");
        string[] memory names = vm.parseJsonKeys(json, ".contracts");
        assertEq(names.length, 7);
        for (uint256 i; i < names.length; ++i) {
            address target = vm.parseJsonAddress(json, string.concat(".contracts.", names[i], ".address"));
            bytes memory code = target.code;
            bytes memory reason = bytes(string.concat(names[i], " deployed code"));
            vm.etch(target, hex"00");
            vm.expectRevert(reason);
            script.preflight(1);
            vm.etch(target, "");
            vm.expectRevert(reason);
            script.verifyShared(1);
            vm.etch(target, code);
        }
        assertEq(Deployment.deployShared(), implementation);
        script.verifyShared(1);
    }

    function test_empty_runtime_with_nonzero_nonce_blocks_create2() public {
        address target = Deployment.predictCode();
        assertEq(target.code.length, 0);
        vm.setNonce(target, 1);
        vm.expectRevert("FlatSafeOwner occupied");
        script.preflight(1);
        vm.setNonce(Verifiers.predictWotsVerifierD6(), 1);
        vm.expectRevert("WotsVerifierD6 occupied");
        script.preflight(1);
    }

    function test_wrong_chain_or_deployer() public {
        vm.expectRevert("wrong chain");
        script.preflight(8453);
        vm.expectRevert("unknown chain");
        script.verifyShared(11155420);
        vm.expectRevert("wrong chain");
        script.verifyShared(11155111);
        vm.etch(Create2.DEPLOYER, hex"00");
        vm.expectRevert("wrong CREATE2 proxy");
        script.preflight(1);
    }

    function test_testnets_checked_like_production() public {
        string memory json = vm.readFile("flat-owner.json");
        string memory changed = vm.replace(
            json, vm.parseJsonString(json, ".contracts.FlatSafeOwner.runtimeKeccak256"), vm.toString(bytes32(0))
        );
        uint256[3] memory ids = [uint256(11155111), 421614, 84532];
        for (uint256 i; i < ids.length; ++i) {
            uint256 snapshot = vm.snapshotState();
            vm.chainId(ids[i]);
            script.preflight(ids[i]);
            vm.expectRevert("WotsVerifierD6 deployed code");
            script.verifyShared(ids[i]);
            vm.expectRevert("wrong chain");
            script.preflight(ids[(i + 1) % ids.length]);
            Deployment.deployShared();
            script.verifyShared(ids[i]);
            script.inspect(ids[i], json, true);
            vm.expectRevert("FlatSafeOwner build");
            script.inspect(ids[i], changed, true);
            vm.etch(Deployment.predictCode(), hex"00");
            vm.expectRevert("FlatSafeOwner deployed code");
            script.preflight(ids[i]);
            assertTrue(vm.revertToStateAndDelete(snapshot));
        }
    }

    function test_candidate_cannot_claim_approval() public {
        string memory json = vm.readFile("flat-owner.json");
        string memory changed = vm.replace(json, "local-only", "approved");
        vm.expectRevert("candidate status");
        script.candidate(changed);
        changed = vm.replace(json, '"deploy": false', '"deploy": true');
        vm.expectRevert("unexpected candidate approval");
        script.candidate(changed);
        changed = vm.replace(json, '"chains": {', '"chains": {"99":{"deploy":true,"verified":true},');
        vm.expectRevert("candidate chains");
        script.candidate(changed);
        changed = vm.replace(json, '"verified": false', '"verified": true');
        vm.expectRevert("unexpected candidate approval");
        script.candidate(changed);
    }

    function _reject(string memory json, string memory field, string memory reason) private {
        string memory value = vm.parseJsonString(json, field);
        string memory changed = vm.replace(json, value, vm.toString(bytes32(0)));
        vm.expectRevert(bytes(reason));
        script.candidate(changed);
    }

    function test_changed_pins() public {
        string memory json = vm.readFile("flat-owner.json");
        _reject(json, ".contracts.FlatSafeOwner.runtimeKeccak256", "FlatSafeOwner build");
        _reject(json, ".contracts.FlatSafeOwner.salt", ".contracts.FlatSafeOwner.salt");
        _reject(json, ".profiles.d6.id", ".profiles.d6 descriptor");
        _reject(json, ".member.initCodePrefix", "member prefix");
        _reject(json, ".member.runtimePrefix", "member proxy");
        _reject(json, ".member.runtimePrefixKeccak256", ".member.runtimePrefixKeccak256");
        _reject(json, ".member.example.runtimeKeccak256", ".member.example.runtimeKeccak256");
        string memory changed = vm.replace(
            json, vm.toString(vm.parseJsonAddress(json, ".member.example.address")), vm.toString(address(0))
        );
        vm.expectRevert("member prediction");
        script.candidate(changed);
        changed = vm.replace(json, vm.toString(Deployment.predictCode()), vm.toString(address(0)));
        vm.expectRevert("FlatSafeOwner CREATE2 address");
        script.candidate(changed);
    }

    function test_verifier_pins_match_the_candidate() public {
        string memory json = vm.readFile("flat-owner.json");
        _reject(json, ".contracts.LeanSphincsFVerifier.salt", ".contracts.LeanSphincsFVerifier.salt");
        _reject(json, ".contracts.WotsVerifierD6.salt", ".contracts.WotsVerifierD6.salt");
        _reject(json, ".contracts.LeanSphincsFVerifier.runtimeKeccak256", "LeanSphincsFVerifier build");
        _reject(json, ".contracts.WotsVerifierD6.runtimeKeccak256", "WotsVerifierD6 build");
        string memory changed = vm.replace(json, vm.toString(Verifiers.predictKeyVerifierF()), vm.toString(address(0)));
        vm.expectRevert("LeanSphincsFVerifier CREATE2 address");
        script.candidate(changed);
        changed = vm.replace(json, vm.toString(Verifiers.predictWotsVerifierD6()), vm.toString(address(0)));
        vm.expectRevert("WotsVerifierD6 CREATE2 address");
        script.candidate(changed);
    }
}
