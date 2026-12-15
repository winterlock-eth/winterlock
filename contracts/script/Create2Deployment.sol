// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// The deployer, salt and complete creation code determine each CREATE2 address.
/// Compiler settings in foundry.toml and constructor arguments are part of the build.
library Create2Deployment {
    /// Deterministic deployment proxy (github.com/Arachnid/deterministic-deployment-proxy)
    address internal constant DEPLOYER = 0x4e59b44847b379578588920cA78FbF26c0B4956C;
    /// Its runtime code, for test environments that lack it
    bytes internal constant DEPLOYER_CODE =
        hex"7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3";

    function checkProxy() internal view {
        require(DEPLOYER.codehash == keccak256(DEPLOYER_CODE), "wrong CREATE2 proxy");
    }

    /// CREATE2 address of `code` deployed by the proxy with `salt`
    function _create2(bytes32 salt, bytes memory code) internal pure returns (address) {
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), DEPLOYER, salt, keccak256(code))))));
    }

    /// Deploys `code` through the proxy with `salt` unless it exists; returns its address either way
    function _deploy(bytes32 salt, bytes memory code) internal returns (address deployed) {
        deployed = _create2(salt, code);
        if (deployed.code.length != 0) return deployed;
        require(DEPLOYER.code.length != 0, "no deterministic deployment proxy on this chain");
        (bool ok, bytes memory ret) = DEPLOYER.call(abi.encodePacked(salt, code));
        require(ok && address(bytes20(ret)) == deployed, "deterministic deployment failed");
    }
}
