// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {DeploymentChecks} from "./DeploymentChecks.sol";
import {VerifierDeployment as Verifiers} from "./VerifierDeployment.sol";
import {AdminOwnerDeployment as Deployment} from "./DeployAdminOwner.s.sol";
import {AdminOwner} from "../src/safe/AdminOwner.sol";

/// Production deployment of the three shared contracts. See docs/production.md.
/// No member keys, per-member proxies or Safes are involved.
contract Production is DeploymentChecks {
    function _release() internal view returns (string memory) {
        return VM.readFile("production.json");
    }

    function _approved(string memory release, uint256 expected) internal view {
        _chain(expected);
        _digest(release, ".erc8499Sha256");
        _digest(release, ".leanSphincsSha256");
        string memory chain = string.concat(".chains.", VM.toString(expected));
        require(VM.parseJsonBool(release, string.concat(chain, ".deploy")), "chain not approved for deployment");
        require(!VM.parseJsonBool(release, string.concat(chain, ".verified")), "chain already released");
    }

    function _digest(string memory release, string memory path) internal pure {
        bytes memory digest = VM.parseJsonBytes(release, path);
        require(digest.length == 32 && bytes32(digest) != 0, string.concat("missing release digest ", path));
    }

    function _checkAll(string memory release, bool required) internal view {
        _checkVerifiers(release, required);
        _check(
            release,
            "AdminOwner",
            Deployment.predictCode(),
            keccak256(type(AdminOwner).runtimeCode),
            "../formal/owner-evm/AdminOwner.runtime.hex",
            required
        );
    }

    /// Read-only, including while the release is blocked. No signing account required.
    function preflight(uint256 expected) external view {
        _chain(expected);
        _checkAll(_release(), false);
    }

    /// Run separately after inclusion, against an independent node.
    function verify(uint256 expected) external view {
        _chain(expected);
        _checkAll(_release(), true);
    }

    /// Only this entry point can prepare transactions. Forge broadcasts only with --broadcast.
    function run(uint256 expected) external {
        string memory release = _release();
        _approved(release, expected);
        _checkAll(release, false);
        VM.startBroadcast();
        Verifiers.deployWotsVerifierD6();
        Verifiers.deployKeyVerifierF();
        Deployment.deployCode();
        VM.stopBroadcast();
        _checkAll(release, true);
    }
}
