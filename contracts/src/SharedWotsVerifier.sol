// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {IWotsVerifier} from "./interfaces/IWotsVerifier.sol";
import {WotsVerifier} from "./WotsVerifier.sol";

/// @title SharedWotsVerifier
/// @notice Compute a WOTS root for any supported parameter set. This stateless
///         reference is checked against the earlier deployed verifier. For the
///         flat owner's D6 profile see WotsVerifierD6 and contracts/flat-owner.json.
/// @dev Status: research prototype. Unaudited. Not for real funds.
contract SharedWotsVerifier is IWotsVerifier {
    /// @inheritdoc IWotsVerifier
    function computeRoot(uint256 params, uint128 seed, uint256 keyIndex, bytes32 message, bytes calldata sig)
        external
        view
        returns (bytes32)
    {
        // [WOTS signature][path]: the signature's length follows from the parameter set
        uint256 len = WotsVerifier.sigBytes(params);
        return WotsVerifier.computeRoot(params, seed, keyIndex, message, sig[:len], sig[len:]);
    }
}
