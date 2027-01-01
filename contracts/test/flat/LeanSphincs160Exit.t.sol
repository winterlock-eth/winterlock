// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {console} from "forge-std/Test.sol";
import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";
import {LeanSphincs160RehearsalFixture} from "./LeanSphincs160.t.sol";
import {OwnerSignature, SafeHarness, SafeTx} from "../utils/SafeHarness.sol";
import {StatelessKey} from "../utils/StatelessSignerF.sol";
import {Create2Deployment as Create2} from "../../script/Create2Deployment.sol";
import {LeanSphincs160Deployment as Deployment} from "../../script/DeployLeanSphincs160.s.sol";
import {FlatOwner} from "../../src/flat/FlatOwner.sol";
import {SafeEnvelope} from "../../src/flat/FlatSafeOwner.sol";
import {Profile} from "../../src/flat/Profiles.sol";
import {ILeanSphincs} from "../../vendor/lean-sphincs/evm/src/ILeanSphincs.sol";

/// The calls this test makes to Safe's LeanSphincsSignerFactory (safe-fndn/safe-smart-account, commit beb51a4d).
interface ISafeSignerFactory {
    event SignerCreated(address indexed signer, bytes20 pubkeySeed, bytes20 pubkeyRoot);

    function VERIFIER() external view returns (address);
    function getSigner(bytes20 pubkeySeed, bytes20 pubkeyRoot) external view returns (address);
    function createSigner(bytes20 pubkeySeed, bytes20 pubkeyRoot) external returns (address);
}

/// The calls to a LeanSphincsSigner that the factory creates. Safe 1.5.0 asks the first isValidSignature, Safe
/// 1.4.1 the second.
interface ISafeSigner {
    function VERIFIER() external view returns (address);
    function PUBKEY_SEED() external view returns (bytes20);
    function PUBKEY_ROOT() external view returns (bytes20);
    function MESSAGE_SUFFIX() external view returns (bytes8);
    function isValidSignature(bytes32 hash, bytes calldata signature) external view returns (bytes4);
    function isValidSignature(bytes calldata data, bytes calldata signature) external view returns (bytes4);
}

/// The exit: a Safe whose only owner is a Winterlock member with a key of the experimental profile leaves for
/// Safe's own LeanSphincsSigner with one Safe transaction, and keeps its key. Both sides give one verifier
/// instance the same 40-byte public key and a 32-byte hash followed by eight zero bytes. Only the hash differs:
/// the member's approval digest, or the Safe transaction hash.
///
/// Forge's disposable state only, with locally built Safe releases and a public fixture key. Safe's factory is
/// deployed from its creation code as Sepolia holds it (test/fixtures/safe-leansphincs-signer/README.md). The
/// profile is experimental: the verifier and the adapter are tested, not proved, and upstream is under audit and
/// may change. Safe's signer and factory are Safe's code, and nothing here says more about them than these steps.
abstract contract LeanSphincs160ExitTest is LeanSphincs160RehearsalFixture {
    using SafeHarness for ISafe;

    string private constant EXIT_FIXTURE = "test/fixtures/leansphincs-160-exit.json";
    string private constant FACTORY_INITCODE =
        "test/fixtures/safe-leansphincs-signer/LeanSphincsSignerFactory.initcode.hex";
    /// keccak256 of that file's 3,513 bytes: Safe's creation code and the verifier's address as its argument.
    bytes32 private constant FACTORY_CREATION = 0xa3a76833eb8700c6454e7933621f67d280057455a2a8b7cada33a5d0f8bdb065;
    /// Where those bytes land through the deterministic deployment proxy with the zero salt, and where Sepolia
    /// holds the factory.
    address private constant FACTORY = 0x03Eb1c20d4aA561aB4C27344489B4482dA97558D;
    /// keccak256 of the 3,318-byte runtime at that address on Sepolia, read on 25 December 2026.
    bytes32 private constant FACTORY_RUNTIME = 0x801186c353c1599478636cd487009c401fa0c8d2d7edc5f12d9bd9a0c5bca4ab;

    bytes4 private constant EIP1271 = 0x1626ba7e;
    bytes4 private constant LEGACY_EIP1271 = 0x20c13b0b;

    /// The three Safe transactions of the exit and what the one key signs for them.
    struct Exit {
        bytes pk;
        address member;
        address signer;
        // nonce 0: a payment, approved through the member
        SafeTx first;
        bytes firstProof;
        // nonce 1: swapOwner, approved through the member
        SafeTx swap;
        bytes swapProof;
        // nonce 2: a payment. The key's signature of the Safe transaction hash, for Safe's signer, and its
        // signature of the member's approval digest for the same payment, which comes too late.
        SafeTx second;
        bytes sig;
        bytes lateProof;
    }

    function fixture() internal pure override returns (string memory path, string memory mode) {
        return (EXIT_FIXTURE, "exit");
    }

    /// 1. Safe's factory from the creation code that Sepolia holds, through the same proxy with the same salt:
    /// the address and the runtime are the ones on Sepolia. Its verifier is the instance the profile names.
    function deployFactory() private returns (ISafeSignerFactory factory) {
        bytes memory code = Deployment.vendored(FACTORY_INITCODE);
        assertEq(code.length, 3513);
        assertEq(keccak256(code), FACTORY_CREATION, "Safe's creation code");
        assertEq(abi.decode(slice(code, code.length - 32, 32), (address)), VERIFIER, "the constructor's argument");
        assertEq(FACTORY.code.length, 0);
        factory = ISafeSignerFactory(Create2._deploy(bytes32(0), code));
        assertEq(address(factory), FACTORY, "the factory's address on Sepolia");
        assertEq(address(factory).codehash, FACTORY_RUNTIME, "the factory's runtime on Sepolia");
        assertEq(address(factory).code.length, 3318);
        assertEq(factory.VERIFIER(), VERIFIER);
        assertEq(VERIFIER.codehash, VERIFIER_RUNTIME);
    }

    function halves(bytes memory pk) private pure returns (bytes20 seed, bytes20 root) {
        seed = bytes20(slice(pk, 0, 20));
        root = bytes20(slice(pk, 20, 20));
    }

    /// The Safe's signatures for a contract owner that is Safe's signer: the signer in the first word, the
    /// offset 65 in the second, a zero byte, then the length 6,772 and the signature.
    function signerSignature(address signer, bytes memory sig) private pure returns (bytes memory signatures) {
        OwnerSignature[] memory sigs = new OwnerSignature[](1);
        sigs[0] = SafeHarness.contractSig(signer, sig);
        signatures = SafeHarness.pack(sigs);
        assertEq(signatures, abi.encodePacked(uint256(uint160(signer)), uint256(65), uint8(0), sig.length, sig));
    }

    /// The 66 bytes whose hash is the Safe transaction hash: what Safe 1.4.1 passes to a contract owner.
    function preimage(SafeTx memory t) private view returns (bytes memory data) {
        data = abi.encodePacked(
            hex"1901", safe.domainSeparator(), keccak256(bytes.concat(SafeEnvelope.TX_TYPE, SafeHarness.words(t)))
        );
        assertEq(keccak256(data), safe.hash(t));
    }

    /// Every digest of the exit follows from addresses and nonces alone, so the key signs all of them before the
    /// Safe executes anything. The signer's address is known before the signer exists.
    function prepare(ISafeSignerFactory factory, bytes memory pk) private returns (Exit memory e) {
        (bytes20 seed, bytes20 root) = halves(pk);
        e.pk = pk;
        e.member = address(owner);
        e.signer = factory.getSigner(seed, root);
        assertEq(e.signer.code.length, 0);

        e.first = SafeHarness.transfer(RECIPIENT, 1, 0);
        (, e.firstProof) = approval(e.first, pk, "device/approval");

        bytes memory call = abi.encodeCall(safe.swapOwner, (address(1), e.member, e.signer));
        e.swap = SafeHarness.call(address(safe), call, 1);
        (, e.swapProof) = approval(e.swap, pk, "device/swap");

        e.second = SafeHarness.transfer(RECIPIENT, 1, 2);
        bytes32 digest;
        (digest, e.lateProof) = approval(e.second, pk, "device/approval-after-swap");
        bytes32 safeHash = safe.hash(e.second);
        assertNotEq(digest, safeHash);
        e.sig = signature(perSafe("device/payment"), safeHash);
    }

    /// 2. The first payment, through Winterlock: the member is the Safe's only owner and checks the key's
    /// signature of its own approval digest.
    function payThroughMember(Exit memory e) private {
        assertEq(safe.getOwners().length, 1);
        assertEq(safe.getOwners()[0], e.member);
        assertEq(safe.getThreshold(), 1);
        bytes memory signatures = pack(envelope(e.first, e.firstProof));
        assertTrue(safe.exec(e.first, signatures));
        uint256 gas = vm.lastCallGas().gasTotalUsed;
        assertEq(RECIPIENT.balance, 1);
        assertEq(safe.nonce(), 1);
        console.log(string.concat("Safe ", version(), ", payment through the member"));
        logCalldata("execTransaction", SafeHarness.execCalldata(e.first, signatures));
        console.log("  execTransaction as one transaction: gas", gas);
    }

    /// 3. Anyone creates Safe's signer for the public key whose hash the member holds. A second call creates
    /// nothing.
    function createSigner(ISafeSignerFactory factory, Exit memory e) private returns (ISafeSigner signer) {
        (bytes20 seed, bytes20 root) = halves(e.pk);
        vm.expectEmit(address(factory));
        emit ISafeSignerFactory.SignerCreated(e.signer, seed, root);
        vm.prank(makeAddr("anyone"));
        signer = ISafeSigner(factory.createSigner(seed, root));
        console.log("createSigner as one transaction: gas", vm.lastCallGas().gasTotalUsed);
        assertEq(address(signer), e.signer);
        assertEq(signer.VERIFIER(), VERIFIER, "one verifier instance for both");
        assertEq(abi.encodePacked(signer.PUBKEY_SEED(), signer.PUBKEY_ROOT()), e.pk, "the same public key");
        assertEq(owner.rowAt(DEVICE).key.material, keccak256(e.pk), "the member holds its hash");
        assertEq(signer.MESSAGE_SUFFIX(), bytes8(0));
        bytes memory code = e.signer.code;
        vm.recordLogs();
        assertEq(factory.createSigner(seed, root), e.signer);
        assertEq(vm.getRecordedLogs().length, 0);
        assertEq(e.signer.code, code);
    }

    /// 4. One Safe transaction, approved through the member, puts Safe's signer in the member's place.
    function swapOwner(Exit memory e) private {
        bytes memory signatures = pack(envelope(e.swap, e.swapProof));
        assertTrue(safe.exec(e.swap, signatures));
        uint256 gas = vm.lastCallGas().gasTotalUsed;
        assertEq(safe.nonce(), 2);
        assertEq(safe.getOwners().length, 1);
        assertEq(safe.getOwners()[0], e.signer);
        assertEq(safe.getThreshold(), 1);
        assertFalse(safe.isOwner(e.member));
        assertEq(RECIPIENT.balance, 1);
        console.log(string.concat("Safe ", version(), ", swapOwner through the member"));
        logCalldata("execTransaction", SafeHarness.execCalldata(e.swap, signatures));
        console.log("  execTransaction as one transaction: gas", gas);
    }

    /// 5. What no longer pays, and what never did. A contract owner answers before the Safe looks it up among
    /// its owners, in both releases: GS026 says that the member accepted the envelope and that the Safe no longer
    /// counts the member, and GS024 says that Safe's signer refused the signature.
    function refuse(Exit memory e) private {
        // The member's approval of this payment, which is valid for the member: the member is no owner.
        vm.expectRevert("GS026");
        safe.exec(e.second, pack(envelope(e.second, e.lateProof)));
        // The signatures the key made for the member, given to Safe's signer: of the swap, and of this payment.
        vm.expectRevert("GS024");
        safe.exec(e.second, signerSignature(e.signer, slice(e.swapProof, PK_BYTES, SIG_BYTES)));
        vm.expectRevert("GS024");
        safe.exec(e.second, signerSignature(e.signer, slice(e.lateProof, PK_BYTES, SIG_BYTES)));
        // The signature for Safe's signer inside a member's envelope: the verifier accepts it for the Safe
        // transaction hash, and the member checks another hash.
        assertTrue(ILeanSphincs(VERIFIER).verify(e.pk, messageOf(safe.hash(e.second)), e.sig));
        vm.expectRevert(FlatOwner.InvalidProof.selector);
        safe.exec(e.second, pack(envelope(e.second, bytes.concat(e.pk, e.sig))));
        assertEq(safe.nonce(), 2);
        assertEq(RECIPIENT.balance, 1);
    }

    /// 6. The second payment, through Safe's signer: the same key signs the Safe transaction hash followed by
    /// eight zero bytes. The signer accepts that signature at both of its entry points.
    function payThroughSigner(Exit memory e) private {
        bytes32 safeHash = safe.hash(e.second);
        assertEq(ISafeSigner(e.signer).isValidSignature(safeHash, e.sig), EIP1271);
        assertEq(ISafeSigner(e.signer).isValidSignature(preimage(e.second), e.sig), LEGACY_EIP1271);
        assertEq(ISafeSigner(e.signer).isValidSignature(safeHash, slice(e.swapProof, PK_BYTES, SIG_BYTES)), bytes4(0));
        bytes memory signatures = signerSignature(e.signer, e.sig);
        assertEq(signatures.length, 65 + 32 + SIG_BYTES);
        assertTrue(safe.exec(e.second, signatures));
        uint256 gas = vm.lastCallGas().gasTotalUsed;
        assertEq(RECIPIENT.balance, 2);
        assertEq(safe.nonce(), 3);
        // The same signatures again: the Safe's next hash is another one.
        vm.expectRevert("GS024");
        safe.exec(e.second, signatures);
        console.log(string.concat("Safe ", version(), ", payment through Safe's signer"));
        logCalldata("execTransaction", SafeHarness.execCalldata(e.second, signatures));
        console.log("  execTransaction as one transaction: gas", gas);
    }

    function test_exitToSafeSigner() public {
        vm.etch(Create2.DEPLOYER, Create2.DEPLOYER_CODE);
        deployProfile();
        ISafeSignerFactory factory = deployFactory();

        StatelessKey memory manager = key("leanSPHINCS:160 exit manager");
        candidate(manager);
        Profile memory p = admit(manager);
        bytes memory pk = publicKey("device");
        install(manager, p, pk);
        Exit memory e = prepare(factory, pk);
        if (finish()) return;

        payThroughMember(e);
        createSigner(factory, e);
        swapOwner(e);
        refuse(e);
        payThroughSigner(e);

        // The Safe's one owner is Safe's signer. The member is as it was, and the Safe does not ask it.
        assertEq(safe.getOwners().length, 1);
        assertEq(safe.getOwners()[0], e.signer);
        assertEq(safe.getThreshold(), 1);
        assertEq(address(owner), e.member);
        assertEq(owner.rowAt(DEVICE).key.material, keccak256(pk));
        assertEq(owner.rowAt(DEVICE).key.scope, address(safe));
    }
}

contract LeanSphincs160Exit141Test is LeanSphincs160ExitTest {
    function version() internal pure override returns (string memory) {
        return "v1.4.1";
    }
}

contract LeanSphincs160Exit150Test is LeanSphincs160ExitTest {
    function version() internal pure override returns (string memory) {
        return "v1.5.0";
    }
}
