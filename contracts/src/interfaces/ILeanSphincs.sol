// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// Ethereum's standalone leanSPHINCS verifier (vendor/lean-sphincs). It takes this call in one form only: the
/// offsets 0x60, 0xc0 and 0x120, the lengths 40, 40 and 6772 and zero padding. Solidity encodes it that way.
/// It reverts on any other form and returns the word 0 for a wrong signature.
interface ILeanSphincs {
    function verify(bytes calldata pk, bytes calldata message, bytes calldata sig) external view returns (bool);
}
