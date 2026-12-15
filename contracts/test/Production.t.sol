// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "forge-std/Test.sol";
import {Production} from "../script/Production.s.sol";
import {Create2Deployment} from "../script/Create2Deployment.sol";
import {VerifierDeployment as Verifiers} from "../script/VerifierDeployment.sol";
import {AdminOwnerDeployment as Deployment} from "../script/DeployAdminOwner.s.sol";

contract ApprovalHarness is Production {
    function checkApproval(string memory release, uint256 chain) external view {
        _approved(release, chain);
    }
}

contract ProductionTest is Test {
    ApprovalHarness private script;

    function setUp() public {
        script = new ApprovalHarness();
        vm.chainId(1);
        vm.etch(Create2Deployment.DEPLOYER, Create2Deployment.DEPLOYER_CODE);
    }

    function test_preflightOnEachChain() public {
        for (uint256 i; i < 3; i++) {
            uint256 chain = [uint256(1), 10, 42161][i];
            vm.chainId(chain);
            script.preflight(chain);
            assertEq(Deployment.predictCode().code.length, 0);
        }
    }

    // Exercise every release state without editing the checked-in manifest.
    function _fixture() private pure returns (string memory) {
        string memory digest = vm.toString(keccak256("test document"));
        return string.concat(
            '{"erc8499Sha256":"',
            digest,
            '","leanSphincsSha256":"',
            digest,
            '","chains":{"1":{"deploy":true,"verified":false},"10":{"deploy":false,"verified":false},',
            '"42161":{"deploy":true,"verified":true}}}'
        );
    }

    function test_missingDocumentBlocksDeployment() public {
        string memory release = _fixture();
        string memory zero = vm.toString(bytes32(0));
        string memory digest = vm.toString(keccak256("test document"));
        string[2] memory keys = ["erc8499Sha256", "leanSphincsSha256"];
        for (uint256 i; i < keys.length; i++) {
            string memory field = string.concat(keys[i], '":"');
            string memory missing = vm.replace(release, string.concat(field, digest), string.concat(field, zero));
            vm.expectRevert(bytes(string.concat("missing release digest .", keys[i])));
            script.checkApproval(missing, 1);
        }
    }

    function test_approvalsArePerChain() public {
        string memory release = _fixture();
        script.checkApproval(release, 1);
        vm.chainId(10);
        vm.expectRevert("chain not approved for deployment");
        script.checkApproval(release, 10);
        vm.chainId(42161);
        vm.expectRevert("chain already released");
        script.checkApproval(release, 42161);
    }

    function test_wrongChainAndProxy() public {
        vm.expectRevert("wrong chain");
        script.preflight(10);
        vm.expectRevert("unknown production chain");
        script.preflight(11155111);
        vm.etch(Create2Deployment.DEPLOYER, hex"00");
        vm.expectRevert("wrong CREATE2 proxy");
        script.preflight(1);
    }

    function test_partialDeploymentAndVerification() public {
        Verifiers.deployWotsVerifierD6();
        script.preflight(1);
        vm.expectRevert("LeanSphincsFVerifier deployed code");
        script.verify(1);
        Verifiers.deployKeyVerifierF();
        Deployment.deployCode();
        script.verify(1);
        vm.etch(Deployment.predictCode(), hex"00");
        vm.expectRevert("AdminOwner deployed code");
        script.preflight(1);
    }
}

// Only Forge's local test state changes. A fork uses the chain's actual deployment proxy.
contract ProductionRehearsalTest is Test {
    function test_rehearseDeployment() public {
        uint256 expected = vm.envOr("PRODUCTION_FORK_CHAIN", uint256(0));
        if (expected == 0) {
            // Ordinary offline test run.
            expected = 1;
            vm.chainId(expected);
            vm.etch(Create2Deployment.DEPLOYER, Create2Deployment.DEPLOYER_CODE);
        }
        Production script = new Production();
        script.preflight(expected);
        bytes32 example = keccak256("Winterlock signer rehearsal fixture");
        address signer = Deployment.predict(Verifiers.predictKeyVerifierF(), example);
        for (uint256 i; i < 2; ++i) {
            // The same calls as Production.run, without any broadcast or change to the release manifest.
            Verifiers.deployWotsVerifierD6();
            address verifier = Verifiers.deployKeyVerifierF();
            address implementation = Deployment.deployCode();
            script.verify(expected);

            assertEq(Deployment.deploy(verifier, example), signer);
            assertEq(signer.code, Deployment.proxyCode(implementation));
            assertEq(vm.load(signer, bytes32(0)), bytes32(bytes20(verifier)));
            assertEq(vm.load(signer, bytes32(uint256(1))), example);
        }
    }
}
