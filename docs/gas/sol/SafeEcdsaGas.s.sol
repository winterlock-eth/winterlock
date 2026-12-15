// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Script, console} from "forge-std/Script.sol";
import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";
import {SafeHarness, SafeTx, OwnerSignature} from "../../test/utils/SafeHarness.sol";
import {Calls} from "./Calls.sol";

interface ISafeProxyFactory141 {
    function createProxyWithNonce(address singleton, bytes memory initializer, uint256 saltNonce)
        external
        returns (address proxy);
}

/// Safe v1.4.1 on Ethereum mainnet: the release used in the original comparison
library Safe141 {
    address internal constant SINGLETON_L2 = 0x29fcB43b46531BcA003ddC8FCB67FFE91900C762;
    address internal constant FACTORY = 0x4e1DCf7AD4e460CfD30791CCC4F9c8a4f820ec67;
    address internal constant FALLBACK_HANDLER = 0xfd0732Dc9E303f09fCEf3a7388Ad10A83459Ec99;
    address internal constant SIMULATE_TX_ACCESSOR = 0x3d4BA2E0884aa488718476ca2FB8Efc291A46199;

    function setupData(address owner) internal pure returns (bytes memory) {
        address[] memory owners = new address[](1);
        owners[0] = owner;
        return abi.encodeCall(
            ISafe.setup, (owners, 1, address(0), "", FALLBACK_HANDLER, address(0), 0, payable(address(0)))
        );
    }

    function create(address owner, uint256 saltNonce) internal returns (address) {
        return ISafeProxyFactory141(FACTORY).createProxyWithNonce(SINGLETON_L2, setupData(owner), saltNonce);
    }
}

/// The reference Safe: SafeL2 v1.4.1, 1-of-1, Safe's fallback handler,
/// with one ordinary owner, an EOA, whose 65-byte ECDSA signature (r, s, v) Safe checks with ecrecover. The owner
/// sends the transaction itself, with no refund fields.
contract SafeEcdsaGas is Script {
    using SafeHarness for ISafe;

    function setup() external {
        uint256 pk = vm.envUint("SAFE_OWNER_KEY");
        vm.broadcast(pk);
        address safe = Safe141.create(vm.addr(pk), uint256(keccak256("winterlock.solo-safe.v1")));
        console.log("SAFE_ECDSA=%s", safe);
    }

    function build(uint8 kind) external view {
        uint256 pk = vm.envUint("SAFE_OWNER_KEY");
        ISafe safe = ISafe(payable(vm.envAddress("SAFE_ECDSA")));
        (address to, uint256 value, bytes memory data) = Calls.get(kind);
        SafeTx memory st;
        st.to = to;
        st.value = value;
        st.data = data;
        st.nonce = safe.nonce();
        OwnerSignature[] memory sigs = new OwnerSignature[](1);
        sigs[0] = SafeHarness.ecdsa(pk, safe.hash(st));
        bytes memory cd = SafeHarness.execCalldata(st, SafeHarness.pack(sigs));
        console.log("SIG_BYTES=%s", sigs[0].data.length);
        console.log("TO=%s", address(safe));
        console.log("DATA=%s", vm.toString(cd));
    }
}
