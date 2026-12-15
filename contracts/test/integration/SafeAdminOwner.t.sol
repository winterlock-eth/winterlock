// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {console} from "forge-std/Test.sol";
import {ISafe} from "safe-v1.5.0/interfaces/ISafe.sol";

import {IAdminOwner} from "../../src/safe/IAdminOwner.sol";
import {Create2Deployment} from "../../script/Create2Deployment.sol";
import {VerifierDeployment as Verifiers} from "../../script/VerifierDeployment.sol";
import {AdminOwnerDeployment} from "../../script/DeployAdminOwner.s.sol";
import {WotsKey} from "../utils/WotsSigner.sol";
import {StatelessKey, StatelessSigner} from "../utils/StatelessSigner.sol";
import {StatelessSignerF} from "../utils/StatelessSignerF.sol";
import {SafeHarness, SafeRelease, SafeTx, OwnerSignature, IERC1271} from "../utils/SafeHarness.sol";
import {LeafReservations} from "../utils/LeafReservations.sol";
import {AdminOwnerBase} from "../utils/AdminOwnerHarness.sol";

/// An AdminOwner as the owner of a 1-of-1 Safe, on Safe v1.4.1 and v1.5.0, with the real verifiers: leanSphincs-f keys
/// through LeanSphincsFVerifier (the admin key and a device's), one-time keys through WotsVerifierD6. Transfers, a
/// reset, a keep update to another admin key, an app's message through the fallback handler, all of it after the
/// freeze too (EIP-8425: no ecRecover), and the gas figures.
abstract contract SafeAdminOwnerTest is AdminOwnerBase {
    using SafeHarness for ISafe;

    SafeRelease internal rel;
    ISafe internal safe; // 1-of-1, the owner
    IAdminOwner internal owner;
    /// LeanSphincsFVerifier, called raw: key | digest | signature
    address internal verifier;
    StatelessKey internal adminSk;
    StatelessKey internal extSk;
    address internal recipient = makeAddr("recipient");

    function _version() internal pure virtual returns (string memory);

    function setUp() public {
        rel = SafeHarness.deployRelease(_version());
        _deployShared();
        verifier = Verifiers.deployKeyVerifierF();
        adminSk = StatelessSignerF.testKey("admin owner: admin");
        extSk = StatelessSignerF.testKey("admin owner: extension");
        owner = _deployOwner(verifier, StatelessSigner.publicKey(adminSk));
        address[] memory list = new address[](1);
        list[0] = address(owner);
        safe = SafeHarness.createSafe(rel, list, 1, 0);
        vm.deal(address(safe), 10 ether);
        // steady state for the measurements: the recipient's balance is nonzero
        vm.deal(recipient, 1 wei);
    }

    // --- helpers ---

    function _one(bytes memory data) internal view returns (bytes memory) {
        OwnerSignature[] memory sigs = new OwnerSignature[](1);
        sigs[0] = SafeHarness.contractSig(address(owner), data);
        return SafeHarness.pack(sigs);
    }

    /// The admin key `sk` sets `slot` to the leanSphincs-f key `device`, as operation `number`, expecting what the
    /// slot holds now
    function _setCall(StatelessKey memory sk, uint256 number, uint256 slot, StatelessKey memory device)
        internal
        view
        returns (bytes memory)
    {
        bytes32 key = StatelessSigner.publicKey(device);
        (address wasV, bytes32 wasK) = _was(owner, slot);
        bytes memory sig = StatelessSigner.sign(sk, _slotDigest(owner, number, slot, wasV, wasK, verifier, key));
        return abi.encodeCall(IAdminOwner.setSlot, (slot, wasV, wasK, verifier, key, sig));
    }

    /// The extension's tree for the Safe from `start`, under slot 1's `setting`, and the call that enrols it
    function _enrollCall(uint256 setting, uint256 start) internal view returns (WotsKey memory tree, bytes memory cd) {
        tree = _tree(owner, "extension", address(safe), 1, setting, start, H);
        bytes32 digest = _treeDigest(owner, address(safe), 1, setting, tree.root, H, start);
        cd = abi.encodeCall(
            IAdminOwner.enroll, (address(safe), 1, tree.root, H, start, StatelessSigner.sign(extSk, digest))
        );
    }

    /// execTransaction calldata of a transfer at the Safe's nonce, signed with slot 1's `tree` (enrolled from `start`)
    function _transfer(WotsKey memory tree, uint256 start) internal view returns (bytes memory) {
        SafeTx memory t = SafeHarness.transfer(recipient, 1 gwei, safe.nonce());
        bytes32 h = safe.hash(t);
        assertEq(h, _safeTxHash(address(safe), t), "the Safe's hash");
        return SafeHarness.execCalldata(t, _one(_txSig(tree, start, 0, 1, address(safe), t, h)));
    }

    function _send(address to, bytes memory cd) internal returns (bool ok) {
        (ok,) = to.call(cd);
    }

    /// Sends `cd` to `to` as a transaction of its own (Forge's isolate mode) and returns its gas; it must succeed
    function _gas(address to, bytes memory cd) internal returns (uint256) {
        assertTrue(_send(to, cd), "measured transaction failed");
        return vm.lastCallGas().gasTotalUsed;
    }

    function _log(string memory what, uint256 gas, uint256 bytes_) internal pure {
        console.log(string.concat(what, ": gas ", vm.toString(gas), ", calldata bytes ", vm.toString(bytes_)));
    }

    /// The extension paired in slot 1 (operation 1) and its tree enrolled from the Safe's nonce
    function _pairAndEnrol() internal returns (WotsKey memory tree) {
        assertTrue(_send(address(owner), _setCall(adminSk, 1, 1, extSk)), "setSlot");
        bytes memory cd;
        (tree, cd) = _enrollCall(1, 0);
        assertTrue(_send(address(owner), cd), "enroll");
    }

    // --- tests ---

    /// One-time keys of a device sign transfers; each key once
    function test_transfers() public {
        WotsKey memory tree = _pairAndEnrol();
        bytes memory first = _transfer(tree, 0);
        assertTrue(_send(address(safe), first));
        assertTrue(_send(address(safe), _transfer(tree, 0)));
        assertEq(recipient.balance, 1 wei + 2 gwei);
        assertEq(safe.nonce(), 2);
        // the first transfer again: its nonce is used
        assertFalse(_send(address(safe), first));
    }

    // An owner verdict can remain true after the Safe stops accepting the
    // transaction. Replacing the tree invalidates the old verdict itself.
    function test_leaf_spentNonceThenReplacement() public {
        WotsKey memory tree = _pairAndEnrol();
        SafeTx memory t = SafeHarness.transfer(recipient, 1 gwei, 0);
        bytes32 digest = safe.hash(t);
        bytes memory vote = _txSig(tree, 0, 0, 1, address(safe), t, digest);
        bytes memory proposal = SafeHarness.execCalldata(t, _one(vote));
        assertEq(owner.isValidSignature(digest, vote), MAGIC);
        assertTrue(_send(address(safe), proposal));
        assertEq(safe.nonce(), 1);
        assertEq(owner.isValidSignature(digest, vote), MAGIC);
        assertFalse(_send(address(safe), proposal));
        assertEq(safe.nonce(), 1);
        (WotsKey memory next, bytes memory enrollment) = _enrollCall(1, 1);
        assertTrue(_send(address(owner), enrollment));
        vm.expectRevert();
        owner.isValidSignature(digest, vote);
        assertTrue(_send(address(safe), _transfer(next, 1)));
        assertEq(safe.nonce(), 2);
    }

    function test_leaf_twoOwnersRequireTwoVotes() public {
        uint256 other = 12345; // public test fixture
        address[] memory list = new address[](2);
        list[0] = address(owner);
        list[1] = vm.addr(other);
        safe = SafeHarness.createSafe(rel, list, 2, 1);
        vm.deal(address(safe), 10 ether);
        WotsKey memory tree = _pairAndEnrol();
        SafeTx memory t = SafeHarness.transfer(recipient, 1 gwei, 0);
        bytes32 digest = safe.hash(t);
        bytes memory vote = _txSig(tree, 0, 0, 1, address(safe), t, digest);
        assertEq(owner.isValidSignature(digest, vote), MAGIC);
        assertFalse(_send(address(safe), SafeHarness.execCalldata(t, _one(vote))));
        assertEq(safe.nonce(), 0);
        OwnerSignature[] memory pair = new OwnerSignature[](2);
        pair[0] = SafeHarness.contractSig(address(owner), vote);
        pair[1] = SafeHarness.ecdsa(other, digest);
        assertTrue(safe.exec(t, SafeHarness.pack(pair)));
        assertEq(safe.nonce(), 1);
    }

    // Both releases expose this read-only overload. Use a separate WOTS leaf per proposal.
    function _checkedProposal(WotsKey memory tree, SafeTx memory t, uint256 which)
        internal
        view
        returns (bytes memory)
    {
        bytes32 digest = safe.hash(t);
        bytes memory sigs = _one(_txSig(tree, 0, which, 1, address(safe), t, digest));
        (bool valid,) = address(safe)
            .staticcall(
                abi.encodeWithSignature(
                    "checkSignatures(bytes32,bytes,bytes)", digest, _safeTxData(address(safe), t), sigs
                )
            );
        assertTrue(valid, "proposal must pass the Safe signature check");
        return SafeHarness.execCalldata(t, sigs);
    }

    LeafReservations private pinned;

    // Test-only signing gate. A synchronous read here stands in for finalized,
    // authenticated state. Competing branches are exercised in the Lean model.
    function _reserved(LeafReservations log, WotsKey memory tree, SafeTx memory t, uint256 which)
        internal
        view
        returns (bytes memory)
    {
        bytes32 digest = safe.hash(t);
        if (
            log != pinned || which > 1 || digest == bytes32(0) || tree.root != log.root()
                || log.reserved(2 * t.nonce + which) != digest
        ) return "";
        return _checkedProposal(tree, t, which);
    }

    function _prepare() internal returns (LeafReservations log, WotsKey memory tree) {
        assertTrue(_send(address(owner), _setCall(adminSk, 1, 1, extSk)));
        tree = _tree(owner, "reservations", address(safe), 1, 1, 0, H);
        log = new LeafReservations(safe, owner, tree.root, verifier, StatelessSigner.publicKey(extSk));
        pinned = log;
    }

    function _bootstrap(LeafReservations log, WotsKey memory tree, SafeTx memory t) internal {
        bytes32[] memory digests = new bytes32[](1);
        digests[0] = safe.hash(t);
        _enrollPlan(log, tree, digests);
    }

    function _enrollPlan(LeafReservations log, WotsKey memory tree, bytes32[] memory digests) internal {
        bytes memory enrollment = StatelessSigner.sign(extSk, _treeDigest(owner, address(safe), 1, 1, tree.root, H, 0));
        bytes memory proof = StatelessSigner.sign(extSk, log.planStatement(digests));
        bytes memory cd = abi.encodeCall(LeafReservations.enrollPlan, (enrollment, digests, proof));
        _log("enroll and reserve", _gas(address(log), cd), cd.length);
        for (uint256 i; i < digests.length; ++i) {
            assertEq(log.reserved(2 * i), digests[i]);
        }
    }

    function test_reservation_upfrontPair() public {
        (LeafReservations log, WotsKey memory tree) = _prepare();
        SafeTx memory a = SafeHarness.transfer(recipient, 1 gwei, 0);
        SafeTx memory b = SafeHarness.transfer(recipient, 2 gwei, 1);
        bytes32[] memory digests = new bytes32[](2);
        digests[0] = safe.hash(a);
        digests[1] = safe.hash(b);
        _enrollPlan(log, tree, digests);
        assertEq(log.reserved(1), bytes32(0));
        assertEq(log.reserved(3), bytes32(0));
        // Both approvals can be collected in advance, in either order.
        bytes memory second = _reserved(log, tree, b, 0);
        bytes memory first = _reserved(log, tree, a, 0);
        assertGt(second.length, 0);
        assertGt(first.length, 0);
        assertEq(safe.nonce(), 0);
        assertFalse(_send(address(safe), second));
        _log("ordinary payment A", _gas(address(safe), first), first.length);
        _log("ordinary payment B", _gas(address(safe), second), second.length);
        assertEq(safe.nonce(), 2);
        assertEq(recipient.balance, 1 wei + 3 gwei);
    }

    function _withNext(LeafReservations log, uint256 value, bytes32 nextHash) internal view returns (SafeTx memory t) {
        bytes memory pay = abi.encodePacked(uint8(0), recipient, value, uint256(0));
        bytes memory bind = abi.encodeCall(LeafReservations.next, (nextHash));
        bytes memory step = abi.encodePacked(uint8(0), address(log), uint256(0), bind.length, bind);
        t = SafeHarness.call(
            rel.multiSendCallOnly, abi.encodeWithSignature("multiSend(bytes)", bytes.concat(pay, step)), 0
        );
        t.operation = 1;
    }

    function test_reservation_plannedPair() public {
        (LeafReservations log, WotsKey memory tree) = _prepare();
        SafeTx memory b = SafeHarness.transfer(recipient, 2 gwei, 1);
        SafeTx memory a = _withNext(log, 1 gwei, safe.hash(b));
        assertEq(_reserved(log, tree, a, 0).length, 0);
        _bootstrap(log, tree, a);
        assertEq(_reserved(log, tree, b, 0).length, 0);
        bytes memory first = _reserved(log, tree, a, 0);
        assertGt(first.length, 0);
        assertEq(log.reserved(2), bytes32(0)); // signing, then losing the request, reserves nothing
        _log("payment and next reservation", _gas(address(safe), first), first.length);
        assertEq(safe.nonce(), 1);
        assertEq(log.reserved(2), safe.hash(b));
        SafeTx memory different = SafeHarness.transfer(recipient, 3 gwei, 1);
        assertEq(_reserved(log, tree, different, 0).length, 0);
        assertEq(_reserved(log, tree, different, 1).length, 0);
        bytes memory second = _reserved(log, tree, b, 0);
        assertGt(second.length, 0);
        _log("ordinary payment", _gas(address(safe), second), second.length);
        assertEq(recipient.balance, 1 wei + 3 gwei);
        assertEq(safe.nonce(), 2);
    }

    function test_reservation_changedPlan() public {
        (LeafReservations log, WotsKey memory tree) = _prepare();
        SafeTx memory a = SafeHarness.transfer(recipient, 1 gwei, 0);
        SafeTx memory changed = SafeHarness.transfer(recipient, 2 gwei, 0);
        _bootstrap(log, tree, a);
        assertGt(_reserved(log, tree, a, 0).length, 0);
        bytes32 digest = safe.hash(changed);
        assertFalse(_send(address(log), abi.encodeCall(LeafReservations.next, (digest))));
        bytes memory proof = StatelessSigner.sign(extSk, log.statement(1, digest));
        assertFalse(_send(address(log), abi.encodeCall(LeafReservations.bind, (0, digest, proof))));
        bytes memory conflict = StatelessSigner.sign(extSk, log.statement(0, digest));
        assertFalse(_send(address(log), abi.encodeCall(LeafReservations.bind, (0, digest, conflict))));
        assertEq(log.reserved(0), safe.hash(a));
        bytes memory cd = abi.encodeCall(LeafReservations.bind, (1, digest, proof));
        _log("standalone replacement reservation", _gas(address(log), cd), cd.length);
        assertTrue(_send(address(log), cd)); // exact retry
        assertEq(_reserved(log, tree, changed, 0).length, 0);
        bytes memory signed = _reserved(log, tree, changed, 1);
        assertGt(signed.length, 0);
        assertTrue(_send(address(safe), signed));
        assertEq(recipient.balance, 1 wei + 2 gwei);
    }

    function test_reservation_failedBatch() public {
        (LeafReservations log, WotsKey memory tree) = _prepare();
        SafeTx memory b = SafeHarness.transfer(recipient, 2 gwei, 1);
        SafeTx memory a = _withNext(log, 11 ether, safe.hash(b)); // Safe has 10
        a.safeTxGas = 150_000;
        _bootstrap(log, tree, a);
        bytes memory first = _reserved(log, tree, a, 0);
        assertGt(first.length, 0);
        (bool committed, bytes memory result) = address(safe).call(first);
        assertTrue(committed);
        assertFalse(abi.decode(result, (bool)));
        assertEq(safe.nonce(), 1);
        assertEq(log.reserved(2), bytes32(0));
        assertEq(_reserved(log, tree, b, 0).length, 0);
    }

    function test_nonce_twoProposalsOnlyOneCommits() public {
        WotsKey memory tree = _pairAndEnrol();
        bytes memory a = _checkedProposal(tree, SafeHarness.transfer(recipient, 1 gwei, 0), 0);
        bytes memory b = _checkedProposal(tree, SafeHarness.transfer(recipient, 2 gwei, 0), 1);
        assertEq(safe.nonce(), 0);
        assertTrue(_send(address(safe), b));
        assertFalse(_send(address(safe), a));
        assertEq(safe.nonce(), 1);
        assertEq(recipient.balance, 1 wei + 2 gwei);
    }

    function test_nonce_revertVersusCommittedFailure() public {
        WotsKey memory tree = _pairAndEnrol();
        SafeTx memory t = SafeHarness.transfer(recipient, 11 ether, 0); // exceeds the Safe balance
        bytes memory a = _checkedProposal(tree, t, 0);
        assertFalse(_send(address(safe), a));
        assertEq(safe.nonce(), 0);
        t.safeTxGas = 100_000;
        bytes memory b = _checkedProposal(tree, t, 1);
        (bool committed, bytes memory result) = address(safe).call(b);
        assertTrue(committed);
        assertFalse(abi.decode(result, (bool)), "inner transfer failed");
        assertEq(safe.nonce(), 1);
        assertEq(recipient.balance, 1 wei);
    }

    /// A reset with the same admin key (one signature) ends the device's tree; paired again, it enrols a new one
    function test_reset() public {
        WotsKey memory tree = _pairAndEnrol();
        assertTrue(_send(address(safe), _transfer(tree, 0)));

        bytes32 key = StatelessSigner.publicKey(adminSk);
        bytes32 digest = _updateDigest(owner, 2, verifier, key, true);
        assertTrue(
            _send(
                address(owner),
                abi.encodeCall(IAdminOwner.update, (verifier, key, true, StatelessSigner.sign(adminSk, digest), ""))
            ),
            "reset"
        );
        assertFalse(_send(address(safe), _transfer(tree, 0)), "transfer after the reset");

        assertTrue(_send(address(owner), _setCall(adminSk, 3, 1, extSk)), "paired again");
        assertFalse(_send(address(safe), _transfer(tree, 0)), "the old tree under the new setting");
        (WotsKey memory tree2, bytes memory cd) = _enrollCall(3, 1);
        assertTrue(_send(address(owner), cd), "enroll again");
        assertTrue(_send(address(safe), _transfer(tree2, 1)));
        assertEq(safe.nonce(), 2);
    }

    /// A keep update to another admin key (two signatures) keeps the device and its tree; the old key signs no more
    function test_keepUpdate() public {
        WotsKey memory tree = _pairAndEnrol();
        StatelessKey memory newSk = StatelessSignerF.testKey("admin owner: new admin");
        bytes32 key = StatelessSigner.publicKey(newSk);
        bytes32 digest = _updateDigest(owner, 2, verifier, key, false);
        bytes memory oldSig = StatelessSigner.sign(adminSk, digest);
        // without the new key's signature, and with the old key's in its place
        assertFalse(_send(address(owner), abi.encodeCall(IAdminOwner.update, (verifier, key, false, oldSig, ""))));
        assertFalse(_send(address(owner), abi.encodeCall(IAdminOwner.update, (verifier, key, false, oldSig, oldSig))));
        assertTrue(
            _send(
                address(owner),
                abi.encodeCall(IAdminOwner.update, (verifier, key, false, oldSig, StatelessSigner.sign(newSk, digest)))
            ),
            "keep update"
        );
        (address v, bytes32 k) = _admin(owner);
        assertEq(v, verifier);
        assertEq(k, key);
        assertTrue(_send(address(safe), _transfer(tree, 0)), "transfer after the keep update");
        assertFalse(_send(address(owner), _setCall(adminSk, 3, 2, extSk)), "the old admin key");
        assertTrue(_send(address(owner), _setCall(newSk, 3, 2, extSk)), "the new admin key");
    }

    /// An app asks the Safe about a message (EIP-1271 through the fallback handler); the device's key signed it
    function test_message() public {
        assertTrue(_send(address(owner), _setCall(adminSk, 1, 1, extSk)), "setSlot");
        bytes32 appHash = keccak256("an app's typed data");
        bytes32 msgHash = SafeHarness.messageHash(appHash);
        bytes32 smh = safe.safeMessageHash(msgHash);
        assertEq(smh, _safeMessageHash(address(safe), msgHash), "the Safe's message hash");
        bytes memory keySig = StatelessSigner.sign(extSk, _messageDigest(owner, address(safe), 1, 1, smh));
        bytes memory sigs = _one(_messageSig(1, address(safe), msgHash, keySig));
        assertEq(IERC1271(address(safe)).isValidSignature(appHash, sigs), MAGIC);
        // not another message
        vm.expectRevert();
        IERC1271(address(safe)).isValidSignature(keccak256("other typed data"), sigs);
    }

    // --- the freeze: EIP-8425 (Draft) refuses secp256k1 transactions and removes the ecRecover precompile ---

    /// After the freeze a call to the ecRecover precompile (address 1) succeeds and returns nothing, as a call to an
    /// account without code does: "Contracts relying on ecRecover must handle empty return data" (EIP-8425). An
    /// elliptic-curve signature that recovered its signer before recovers nobody after.
    function _freeze() internal {
        bytes32 m = keccak256("m");
        (uint8 v, bytes32 r, bytes32 s) = vm.sign(0xA11CE, m);
        assertEq(ecrecover(m, v, r, s), vm.addr(0xA11CE), "before the freeze");
        vm.mockCall(address(1), bytes(""), bytes(""));
        (bool ok, bytes memory ret) = address(1).staticcall(abi.encode(m, v, r, s));
        assertTrue(ok, "a call to address 1 succeeds");
        assertEq(ret.length, 0, "ecRecover returns nothing");
        assertEq(ecrecover(m, v, r, s), address(0), "after the freeze");
    }

    /// A Safe whose owner is an AdminOwner works after the freeze as before: none of its checks calls ecRecover. A
    /// device's one-time keys sign transfers; the admin key sets another slot, whose device enrols a tree and signs;
    /// an app's message is answered through the fallback handler. (On a network the transactions must then come from
    /// an account whose own signature isn't secp256k1.)
    function test_freeze() public {
        WotsKey memory tree = _pairAndEnrol();
        assertTrue(_send(address(safe), _transfer(tree, 0)), "transfer before the freeze");

        _freeze();
        assertTrue(_send(address(safe), _transfer(tree, 0)), "transfer after the freeze");
        assertTrue(_send(address(safe), _transfer(tree, 0)), "another");
        assertEq(recipient.balance, 1 wei + 3 gwei);

        // operation 2: the admin key sets slot 2 (setting 2); its device enrols a tree from the Safe's nonce and signs
        assertTrue(_send(address(owner), _setCall(adminSk, 2, 2, extSk)), "setSlot after the freeze");
        uint256 start = safe.nonce();
        WotsKey memory tree2 = _tree(owner, "second device", address(safe), 2, 2, start, H);
        bytes32 digest = _treeDigest(owner, address(safe), 2, 2, tree2.root, H, start);
        assertTrue(
            _send(
                address(owner),
                abi.encodeCall(
                    IAdminOwner.enroll, (address(safe), 2, tree2.root, H, start, StatelessSigner.sign(extSk, digest))
                )
            ),
            "enroll after the freeze"
        );
        SafeTx memory t = SafeHarness.transfer(recipient, 1 gwei, safe.nonce());
        bytes memory cd = SafeHarness.execCalldata(t, _one(_txSig(tree2, start, 0, 2, address(safe), t, safe.hash(t))));
        assertTrue(_send(address(safe), cd), "slot 2's transfer after the freeze");
        assertEq(safe.nonce(), 4);

        // an app's message, signed by slot 1's key
        bytes32 appHash = keccak256("an app's typed data");
        bytes32 msgHash = SafeHarness.messageHash(appHash);
        bytes32 smh = safe.safeMessageHash(msgHash);
        bytes memory keySig = StatelessSigner.sign(extSk, _messageDigest(owner, address(safe), 1, 1, smh));
        bytes memory sigs = _one(_messageSig(1, address(safe), msgHash, keySig));
        assertEq(IERC1271(address(safe)).isValidSignature(appHash, sigs), MAGIC, "message after the freeze");
    }

    /// Gas of each step as a transaction of its own (Forge's isolate mode: intrinsic gas and the calldata floor
    /// included, today's prices for new state, no refunds earned)
    function test_gas() public {
        console.log(string.concat("Safe ", _version(), ", transaction gas"));
        bytes memory cd = abi.encodePacked(keccak256("gas"), vm.getCode("AdminOwner.sol:AdminOwner"));
        _log("AdminOwner's code, once per chain", _gas(Create2Deployment.DEPLOYER, cd), cd.length);
        cd = abi.encodePacked(
            AdminOwnerDeployment.SALT,
            AdminOwnerDeployment.initCode(AdminOwnerDeployment.predictCode(), verifier, keccak256("another member"))
        );
        _log("a member's owner", _gas(Create2Deployment.DEPLOYER, cd), cd.length);

        cd = _setCall(adminSk, 1, 1, extSk);
        _log("setSlot: a device's key in an empty slot", _gas(address(owner), cd), cd.length);
        WotsKey memory tree;
        (tree, cd) = _enrollCall(1, 0);
        _log("enroll: a device's first tree for a Safe", _gas(address(owner), cd), cd.length);
        _gas(address(safe), _transfer(tree, 0)); // nonce 0 -> 1
        cd = _transfer(tree, 0);
        _log("transfer, one-time key of a device", _gas(address(safe), cd), cd.length);

        StatelessKey memory newSk = StatelessSignerF.testKey("admin owner: new admin");
        bytes32 key = StatelessSigner.publicKey(newSk);
        bytes32 digest = _updateDigest(owner, 2, verifier, key, false);
        cd = abi.encodeCall(
            IAdminOwner.update,
            (verifier, key, false, StatelessSigner.sign(adminSk, digest), StatelessSigner.sign(newSk, digest))
        );
        _log("update to another admin key, keep (two signatures)", _gas(address(owner), cd), cd.length);
        cd = _setCall(newSk, 3, 1, extSk);
        _log("setSlot: a slot set again", _gas(address(owner), cd), cd.length);
        (tree, cd) = _enrollCall(3, 2);
        _log("enroll: a later tree for the same Safe", _gas(address(owner), cd), cd.length);
        cd = _transfer(tree, 2);
        _log("transfer after it", _gas(address(safe), cd), cd.length);
    }
}

contract SafeAdminOwnerV141Test is SafeAdminOwnerTest {
    function _version() internal pure override returns (string memory) {
        return "v1.4.1";
    }
}

contract SafeAdminOwnerV150Test is SafeAdminOwnerTest {
    function _version() internal pure override returns (string memory) {
        return "v1.5.0";
    }
}
