#!/usr/bin/env python3
"""The signer's requests that a board takes (docs/signer-protocol.md, kinds 09, 10 and 11) and the digests that their
proofs are of, written from the document and the contract's encoding, without the board's Rust. For the harness and for
trials with a test build. The hash and the check of a signature are upstream's reference signer's
(contracts/vendor/lean-sphincs/evm/sphincs.py).

usage: python3 -IB hardware/board-signer/tools/signer_requests.py   (checks itself against the shared vectors)
"""
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
_spec = importlib.util.spec_from_file_location("sphincs", ROOT / "contracts/vendor/lean-sphincs/evm/sphincs.py")
sphincs = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(sphincs)
keccak256 = sphincs.keccak256

SEPOLIA = 11155111
PROFILES = {1: json.loads((ROOT / "contracts/flat-owner.json").read_text())["profiles"]["leanSphincsF"]["id"],
            4: json.loads((ROOT / "contracts/flat-leansphincs-160.json").read_text())["profile"]["id"]}
TYPES = {"domain": "EIP712Domain(uint256 chainId,address verifyingContract)",
         "tx": "SafeTx(address to,uint256 value,bytes data,uint8 operation,uint256 safeTxGas,uint256 baseGas,"
               "uint256 gasPrice,address gasToken,address refundReceiver,uint256 nonce)",
         "message": "SafeMessage(bytes message)"}


def w(v) -> bytes:
    """One ABI word: a number, or bytes that are padded on the left like an address."""
    return v.to_bytes(32, "big") if isinstance(v, int) else v.rjust(32, b"\0")


def h(*words) -> bytes:
    return keccak256(b"".join(w(v) for v in words))


def tag(s: str) -> bytes:
    return keccak256(s.encode())


class Wallet:
    """What the header and the context of a request name. `owner` and `safe` follow from the first manager key; the
    default is the wallet of the shared vectors."""
    genesis = bytes.fromhex("6e030e565ee5c881a76bd7b71cd2da83edc80d7b7e7b1431e0a48a61c7eb8a36")
    owner = bytes.fromhex("12d17AF4b76f8B564558BC54eDC58b8Ba68B1a3C")
    safe = bytes.fromhex("64D059a3fBbe61D56C9624cAC425FC8c13ec5eD2")

    def __init__(self, chain=SEPOLIA, plan=b"\x91" * 32, stamp=b"\x92" * 32, row=1 << 64, scope=None, rights=24):
        self.chain, self.plan, self.stamp, self.row = chain, plan, stamp, row
        self.scope, self.rights = scope or self.safe, rights

    def _header(self, kind):
        return b"WLQ1" + bytes([kind]) + self.chain.to_bytes(8, "big") + self.genesis

    def _statement(self, op, row, stamp, body):
        domain = h(tag("Winterlock.flat.v1"), self.chain, self.owner, self.plan)
        return h(domain, op, row, stamp, body)

    # --- kind 09: a key for this place, in the first epoch ---

    def enrol(self, deadline: int) -> bytes:
        return (self._header(9) + self.plan + self.stamp + b"\1" + self.genesis + b"\4" + self.row.to_bytes(16, "big")
                + bytes(32 + 8 + 8) + self.scope + bytes([self.rights]) + deadline.to_bytes(8, "big"))

    def possession(self, material: bytes, deadline: int) -> bytes:
        """What the new key signs: the grant's edit, as operation 2 in the manager's row."""
        profile = bytes.fromhex(PROFILES[4][2:])
        return self._statement(2, 0, self.stamp, h(self.row, 0, 0, 0, profile, material, self.scope, 0, 0, self.rights,
                                                   deadline))

    def registration(self, material: bytes) -> bytes:
        """The stamp of the key's votes once it is granted."""
        profile, manager = bytes.fromhex(PROFILES[4][2:]), bytes.fromhex(PROFILES[1][2:])
        write = h(tag("Winterlock.write.v1"), 0, 0, 0, self.row, profile, material, self.scope, 0, 0, self.rights)
        domain = h(tag("Winterlock.flat.v1"), self.chain, self.owner, self.plan)
        place = h(domain, self.row, write, 0, 1)
        fact = [h(tag("Winterlock.fact.v1"), role, p) for role, p in ((1, manager), (2, profile))]
        return h(tag("Winterlock.registration.v1"), self.stamp, place, *fact)

    # --- kinds 10 and 11, by the key with this stamp ---

    def _vote(self, kind, stamp, site, content):
        name = site.encode()
        return (self._header(kind) + self.plan + self.row.to_bytes(16, "big") + stamp + self.scope
                + len(name).to_bytes(2, "big") + name + len(content).to_bytes(4, "big") + content)

    def _vote_digest(self, stamp, struct, message, nonce):
        domain = h(tag(TYPES["domain"]), self.chain, self.scope)
        digest = keccak256(b"\x19\x01" + domain + struct)
        return self._statement(6, self.row, stamp, h(self.row, self.scope, digest, int(message), nonce, 0))

    def pay(self, stamp, to, value=0, data=b"", nonce=0, gas=(0, 0, 0), receiver=bytes(20), site=""):
        """(request, digest) of a Safe transaction: a plain call."""
        content = (to + w(value) + b"\0" + b"".join(w(g) for g in gas) + bytes(20) + receiver + w(nonce) + data)
        struct = h(tag(TYPES["tx"]), to, value, keccak256(data), 0, *gas, 0, receiver, nonce)
        return self._vote(0x10, stamp, site, content), self._vote_digest(stamp, struct, False, nonce)

    def message(self, stamp, text: bytes, site=""):
        """(request, digest) of a personal message."""
        personal = keccak256(b"\x19Ethereum Signed Message:\n" + str(len(text)).encode() + text)
        struct = h(tag(TYPES["message"]), keccak256(personal))
        return self._vote(0x11, stamp, site, text), self._vote_digest(stamp, struct, True, 0)


def reply(request: bytes, answer: bytes) -> bytes:
    """The body of the reply to this request."""
    if answer[:5] != b"WLA1" + request[4:5] or answer[5:37] != keccak256(request):
        raise ValueError("not the reply to this request")
    return answer[37:]


def holds(material: bytes, digest: bytes, proof: bytes) -> bool:
    """Whether a member's proof is one of this digest by the key with this material."""
    pk, signature = proof[:40], proof[40:]
    return keccak256(pk) == material and sphincs.verify(pk, digest + bytes(8), signature)


def main():
    f = json.loads((ROOT / "android/rust/fixtures/signer_requests.json").read_text())
    cases = {c["name"]: c for c in f["accepted"]}
    raw = {name: bytes.fromhex(c["request"][2:]) for name, c in cases.items()}
    # the vectors' own plan, stamps and dates, read from their requests
    r = raw["payment key of a device without the words on 11155111"]
    plan, stamp, deadline = r[45:77], r[77:109], int.from_bytes(r[-8:], "big")
    wallet = Wallet(plan=plan, stamp=stamp)
    c = cases["payment key of a device without the words on 11155111"]
    made = bytes.fromhex(c["made"][2:])
    assert wallet.enrol(deadline) == r
    assert "0x" + wallet.possession(made, deadline).hex() == c["statements"][0]["digest"]
    assert "0x" + wallet.registration(made).hex() == c["registration"]
    ones, twos, dai = b"\x11" * 20, b"\x22" * 20, bytes.fromhex("1c7D4B196Cb0C7B01d743Fbc6116a902379C7238")
    transfer = bytes.fromhex("a9059cbb") + w(twos) + w(2_500_000)
    voter = raw["ETH payment"][93:125]
    for name, (request, digest) in {
        "ETH payment": wallet.pay(voter, ones, 10**16, nonce=7),
        "ETH payment with a network fee": wallet.pay(voter, ones, 1, nonce=7, gas=(60_000, 150_000, 1), receiver=twos),
        "token payment": wallet.pay(voter, dai, data=transfer, nonce=7),
        "contract call": wallet.pay(voter, ones, 5, bytes.fromhex("deadbeef00"), 7, site="app.example.org"),
        "cancellation": wallet.pay(voter, Wallet.safe, nonce=7),
        "personal message, text": wallet.message(voter, b"Sign in to example.org\nNonce: 4217", "example.org"),
        "personal message, bytes": wallet.message(voter, b"\x00\xff\x10"),
    }.items():
        assert request == raw[name], name
        assert "0x" + digest.hex() == cases[name]["vote"], name
    print("signer_requests.py: 8 requests and their digests as in the shared vectors")


if __name__ == "__main__":
    main()
