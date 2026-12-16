#!/usr/bin/env python3
"""Translate the ERC-8373 conformance vectors into Winterlock cases.

Run with python3 -I; standard library only:

    python3 -I generate.py --vectors DIR --out cases.json
    python3 -I generate.py --vectors DIR --check cases.json

DIR holds the four vector files under their own file names, downloaded at the
commits pinned below (README.md gives the commands). The script checks every
file against its pinned git blob ID and every case against the content digest
recorded in the table, translates each case with the table, and writes the case
file that contracts/test/flat/Erc8373Vectors.t.sol runs. It stops when a file
is not the pinned one, when a case changed or has no entry, or when the table
names a case that the files do not have.
"""

import argparse
import hashlib
import json
import pathlib
import sys

MASTER = "5653da1b018f9e1a54eb18cb425ab7de2f34cff4"
PULL_HEAD = "3308489354dfdb6ba305ca12db3ff5aad1d2549d"

SOURCES = {
    "cutoff": {
        "file": "assets/erc-8373/pq-key-binding-v1.cutoff-vectors.json",
        "commit": MASTER,
        "ref": "ethereum/ERCs master",
        "blob": "16b568c3867557d7745f4b9611bdc780d4cbe3f9",
        "sections": ["cases"],
    },
    "rotation": {
        "file": "assets/erc-8373/pq-key-binding-v1.rotation-vectors.json",
        "commit": MASTER,
        "ref": "ethereum/ERCs master",
        "blob": "37d15f9dc519ecb07b333264480a9e0d3f3e06c6",
        "sections": ["cases"],
    },
    "revocation": {
        "file": "assets/erc-8373/pq-key-binding-v1.revocation-vectors.json",
        "commit": MASTER,
        "ref": "ethereum/ERCs master",
        "blob": "1bbf648b7f4deddca94d24c1868f9e1d5c8577bf",
        "sections": ["cases"],
    },
    "successor_paths": {
        "file": "assets/erc-8373/pq-key-binding-v1.successor-paths-vectors.json",
        "commit": PULL_HEAD,
        "ref": "head commit of the open pull request ethereum/ERCs#2361",
        "blob": "81f00e053db1bcf4f402c1a6bf0c7be706363ac3",
        "sections": [
            "succession_cases",
            "recovery_distinct_key_cases",
            "anchor_finality_cases",
            "rotation_resolution_cases",
            "held_rotation_admission_cases",
        ],
    },
}

SPEC = [
    {"file": "ERCS/erc-8373.md", "commit": MASTER, "blob": "4304718a532b7a3f49077050f0dfef9c22b29db1"},
    {"file": "ERCS/erc-8373.md", "commit": PULL_HEAD, "blob": "be341c1fac99f444c66e8ec7c275171e16f9ceef"},
]

# ---------------------------------------------------------------------------
# The Winterlock side of every scenario.

CREATED_AT = 1
LINK_CAP = 8
ALLOWED = ["Bootstrap(L)", "Grant(L)", "Grant(M)", "Possession(M)", "Transaction(T)"]
PROFILE = {"L0": "L", "M0": "M", "M1": "M", "M2": "M", "C": "M", "X": "M", "T0": "T"}

DIFFERENCES = {
    "replacement": "A slot holds one key at a time and a rotation replaces it. ERC-8373 keeps the classical key beside the bound PQ key and asks for a PQ companion after the cutoff. In Winterlock, once the slot holds a key of profile M, every grant from the slot is signed by that key alone, and a signature by the replaced key is refused at any time.",
    "same-second": "ERC-8373 orders by anchor time, so events in one block share a time: an artifact at t == R is revoked, and a successor must be anchored strictly later than its predecessor. Winterlock orders the links of a history by the hash chain, that is, by execution order: in one second, a grant executed before a removal counts, and a rotation may follow the previous installation in the same block.",
    "no-binding-rule": "ERC-8373 refuses every artifact of an identity that has no binding at all. The Winterlock guard judges a vote from the voter's own path: a grant by the legacy key installed before the cutoff counts whether or not the slot later moves to a PQ profile.",
    "current-policy": "The guard reads the Safe's settings when a vote executes and applies them to every link of the path. A fact the Safe stops allowing (setAllowed(fact, false)) refuses links of that fact whenever they were installed. The v1 profile of ERC-8373 has no list of allowed profiles. A changed cutoff corresponds to a new configuration in ERC-8373, and the Safe changes it by its own vote.",
    "live-state": "A vote counts only while the voting credential is live when the vote executes. Removing the credential, retiring its group or its profile, or a reset to a new era ends the credentials it covers, including ones granted before; their later votes are refused. Removing an issuer alone does not affect credentials it granted earlier. In ERC-8373 a revocation never changes the result for an artifact anchored before it.",
    "migration-before-cutoff": "The move of the slot from the legacy profile L to M is itself a grant by the legacy key, with the fact Grant(L). If it is installed at or after the cutoff on Grant(L), every path through it is refused. In ERC-8373 the cutoff applies to artifacts: an artifact in force under a binding anchored after the cutoff is admitted with a valid companion.",
}

CONCEPTS = {
    "namespace": "Statement schema namespace. Winterlock links carry profile IDs and facts only, so no decision can depend on a namespace.",
    "companion": "A PQ companion as an optional second signature beside a classical one. A Winterlock grant carries one signature, by the issuing slot's live key.",
    "unchecked": "A signature that is present but not checked (evidence unverifiable). The owner checks every signature on chain when a grant is submitted and refuses the grant otherwise.",
    "activation": "Delayed activation (activated_at). A Winterlock credential takes effect when it is installed.",
    "unanchored": "Bindings without an anchor. Every Winterlock link is installed on chain with its block time; a key that was never installed cannot sign.",
    "revocation-before-target": "A revocation record anchored before the binding it names. A Winterlock removal applies to the credential that is live in the row when the removal executes.",
    "succession": "Succession of ownership through a registry transfer. A Winterlock member has no registry owner; a new key enters a row only with the signature of that row's key, of another manager or of a recovery credential.",
    "ownership": "Ownership of the identity at a position, read from registry transfers, and rotations held while it is not established. A Winterlock member has no registry owner.",
    "terminal": "Terminal records (terminal_owner, terminal_incident) and fleet recovery with seed epochs and recovery commitments. Winterlock has no incident records; its reset is released by a recovery credential or a manager and accepted by the new key.",
    "finality": "Finality of anchors as a decision input. The owner and the guard decide inside the chain when a transaction executes; a reorganization removes the decision together with the records it read.",
    "positions": "Positions (chainId, block, transaction, log) of registry records and their comparison across chains. Winterlock history links carry no positions; each link's context commits to the chain ID and the owner address.",
}


def fact(role, profile):
    return f"{role}({profile})"


def link(authority, acceptance=None):
    return {"authority": authority, "acceptance": acceptance or "none"}


def step(at, action, row, key, *, issuer=None, signer=None, proof="valid", possession=None, expect="ok",
         installs=None, note=None):
    s = {"at": at, "action": action, "row": row, "key": key}
    if issuer is not None:
        s["issuer"] = issuer
    if signer is not None:
        s["signer"] = signer
        s["proof"] = proof
    if possession is not None:
        s["possession"] = possession
    s["expect"] = expect
    if installs is not None and expect == "ok":
        s["link"] = installs
    if note:
        s["note"] = note
    return s


def create(at=CREATED_AT):
    return step(at, "create", "slot", "L0", installs=link(fact("Bootstrap", "L")),
                note="member created; its genesis key L0 holds the slot")


def scenario(steps, vote, result, refused_by=None, cutoff=None, asserts="ERC-8373 decision", label=None):
    s = {}
    if label:
        s["label"] = label
    s["asserts"] = asserts
    used = {x.get(k) for x in steps for k in ("key", "signer")} - {None, "none"}
    s["keys"] = [{"name": n, "profile": PROFILE[n]} for n in PROFILE if n in used]
    s["allowed"] = ALLOWED
    s["cutoffs"] = [] if cutoff is None else [{"fact": fact("Grant", "L"), "limit": cutoff}]
    s["steps"] = steps
    s["vote"] = vote
    s["expected"] = {"result": result}
    if result == "refused":
        s["expected"]["refused_by"] = refused_by
    return s


class Unmappable(Exception):
    pass


# ---------------------------------------------------------------------------
# Translation of the three v1 sets (one chain of bindings, one artifact).

RANK = {"create": 0, "co": 1, "binding": 2, "removal": 3, "artifact": 4, "late-removal": 5}


def translate_v1(doc, case, *, chain_from_file=False, evidence="path", artifact_first=False, result=None,
                 asserts="ERC-8373 decision", label=None, artifact_signer=None):
    bindings = doc["bindings"] if chain_from_file else case.get("bindings", doc.get("bindings"))
    if bindings is None:
        raise Unmappable("no chain")
    records = case.get("revocations", doc.get("revocations", []))
    cutoff = case.get("consumer_cutoff", doc.get("consumer_cutoff"))
    artifact = case["artifact"]

    events = [(CREATED_AT, RANK["create"], ("create",))]
    removals = {}
    for i, b in enumerate(bindings):
        if b.get("binding_anchor_time") is None or "activated_at" in b:
            raise Unmappable("binding without anchor or with activated_at")
        events.append((b["binding_anchor_time"], RANK["binding"], ("binding", i)))
        times = [b["revoked_at"]] if "revoked_at" in b else []
        times += [r["revocation_anchor_time"] for r in records
                  if b.get("content_address") is not None and r["revokes_content_address"] == b["content_address"]]
        if times:
            removals[i] = sorted(times)
    named = {b.get("content_address") for b in bindings}
    if any(r["revokes_content_address"] not in named for r in records):
        raise Unmappable("revocation record names no binding")
    for i, times in removals.items():
        events.append((times[0], RANK["removal"], ("removal", i)))
        events += [(t, RANK["late-removal"], ("late-removal", i)) for t in times[1:]]
    if removals:
        events.append((CREATED_AT, RANK["co"], ("co",)))
    claimed = artifact["anchor_time"]
    installed_at = claimed if artifact["anchored"] else claimed + 1
    events.append((installed_at, RANK["removal"] - 0.5 if artifact_first else RANK["artifact"], ("artifact",)))
    events.sort(key=lambda e: (e[0], e[1]))
    if len({(t, r) for t, r, _ in events}) != len(events):
        raise Unmappable("two events of the same kind share a time")

    keys_of = {b["pq_pubkey"]: f"M{i}" for i, b in reversed(list(enumerate(bindings)))}
    slot, last, steps, artifact_ok = "L0", "L0", [], None
    for at, _, event in events:
        kind = event[0]
        if kind == "create":
            steps.append(create(at))
        elif kind == "co":
            steps.append(step(at, "grant", "co", "C", issuer="slot", signer=slot, possession="valid",
                              installs=link(fact("Grant", PROFILE[slot]), fact("Possession", "M")),
                              note="second manager, needed to remove the slot's credential"))
        elif kind == "binding":
            new = f"M{event[1]}"
            if slot is None:
                steps.append(step(at, "grant", "slot", new, issuer="co", signer="C", possession="valid",
                                  installs=link(fact("Grant", "M"), fact("Possession", "M")),
                                  note=f"binding {event[1]}: the second manager installs a successor in the empty slot"))
            else:
                steps.append(step(at, "rotate", "slot", new, signer=slot, possession="valid",
                                  installs=link(fact("Grant", PROFILE[slot]), fact("Possession", "M")),
                                  note=f"binding {event[1]}: the slot rotates from {slot} to {new}"))
            slot = last = new
        elif kind == "removal":
            if slot != f"M{event[1]}":
                raise Unmappable("revocation of a binding that does not hold the slot")
            steps.append(step(at, "remove", "slot", "none", issuer="co", signer="C",
                              note=f"revocation of binding {event[1]}: the second manager removes the slot's credential"))
            slot = None
        elif kind == "late-removal":
            if slot is not None:
                raise Unmappable("a later revocation would remove a successor")
            steps.append(step(at, "remove", "slot", "none", issuer="co", signer="C", expect="refused",
                              note="later revocation of the same binding: the slot is already empty"))
        else:
            companion = artifact.get("pq_companion")
            if companion is None:
                signer, proof = artifact_signer or slot or last, "valid"
                if (slot or "L0") != "L0" and cutoff is not None and installed_at >= cutoff:
                    raise Unmappable("in-force artifact without companion after the cutoff")
            else:
                if "valid" not in companion:
                    raise Unmappable("companion not checked")
                signer = keys_of.get(companion["pq_pubkey"], "X")
                proof = "valid" if companion["valid"] else "invalid"
            artifact_ok = slot is not None and signer == slot and proof == "valid"
            steps.append(step(at, "grant", "device", "T0", issuer="slot", signer=signer, proof=proof,
                              expect="ok" if artifact_ok else "refused",
                              installs=link(fact("Grant", PROFILE[signer])),
                              note="the artifact: a grant to the device"))

    vote = {"row": "device", "evidence": evidence}
    if not artifact["anchored"]:
        vote = {"row": "device", "evidence": "claimed_time", "claimed_time": claimed}
    if vote["evidence"] != "path":
        vote["recorded_path_counts"] = True
    if result is None:
        result = {"ADMIT": "counts", "REJECT": "refused"}[case["expected"]["decision"]]
        if result == "counts" and not (artifact_ok and vote["evidence"] == "path"):
            raise Unmappable("the translation cannot count")
    refused_by = "owner" if not artifact_ok else "guard"
    return scenario(steps, vote, result, refused_by, cutoff, asserts=asserts, label=label)


def v1(**options):
    return lambda doc, case: [translate_v1(doc, case, **options)]


def same_second(doc, case):
    return [
        translate_v1(doc, case, result="refused", asserts="Winterlock answer",
                     label="removal executed first in the second"),
        translate_v1(doc, case, artifact_first=True, result="counts", asserts="Winterlock answer",
                     label="grant executed first in the second"),
    ]


def no_binding(doc, case):
    return [translate_v1(doc, case, result="counts", asserts="Winterlock answer")]


# ---------------------------------------------------------------------------
# Translation of a successor-path rotation: the tip and one successor.

def translate_rotation(case, *, result=None, asserts="ERC-8373 decision"):
    tip, binding = case["tip"], case["binding"]
    proof = "valid" if binding.get("continuity_signature") == "predecessor_pq" else "missing"
    possession = {"verified": "valid", "refuted": "invalid"}[binding["possession"]]
    rotated = proof == "valid" and possession == "valid"
    at = binding["anchor_time"]
    steps = [
        create(),
        step(tip["anchor_time"], "rotate", "slot", "M0", signer="L0", possession="valid",
             installs=link(fact("Grant", "L"), fact("Possession", "M")), note="the tip: the slot holds M0"),
        step(at, "rotate", "slot", "M1", signer="M0", proof=proof, possession=possession,
             expect="ok" if rotated else "refused", installs=link(fact("Grant", "M"), fact("Possession", "M")),
             note="the successor: M0 signs the rotation (continuity) and M1 proves possession"),
        step(at, "grant", "device", "T0", issuer="slot", signer="M1", expect="ok" if rotated else "refused",
             installs=link(fact("Grant", "M")), note="observable: a grant signed by the successor's key"),
    ]
    if result is None:
        result = {"admit": "counts", "refuse": "refused"}[case["expected"]["decision"]]
    return scenario(steps, {"row": "device", "evidence": "path"}, result, "owner", asserts=asserts)


def rotation(doc, case):
    if case.get("recovery") is not None or case["binding"].get("succession_transfer") is not None:
        raise Unmappable("not a rotation")
    return [translate_rotation(case)]


def same_block_rotation(doc, case):
    return [translate_rotation(case, result="counts", asserts="Winterlock answer")]


# ---------------------------------------------------------------------------
# The table. Key: (set, section, index). Value: (case name, content digest,
# status, justification, builder or concept). Status "mapped" and "difference"
# carry a builder; "difference" also names the entry of DIFFERENCES.

M, D, N = "mapped", "difference", "no counterpart"

TABLE = {}


def entry(set_, section, index, name, digest, status, justification, how=None, why=None):
    TABLE[(set_, section, index)] = {
        "name": name, "digest": digest, "status": status, "justification": justification, "how": how, "why": why,
    }


C = ("cutoff", "cases")
entry(*C, 0, "pre-cutoff anchored (after baseline registration), no companion", "b5dd257be842", M,
      "A grant by the slot's key M0, installed after the slot moved to M and before the cutoff, counts. Before C the ERC admits an in-force artifact with or without a companion.", v1())
entry(*C, 1, "namespace opacity — binding under a FOREIGN schema namespace enforces IDENTICALLY (schema is opaque to the enforcer)", "9fbf8c73d451", N,
      "Winterlock has no statement schema namespace; links carry profile IDs and facts only.", why="namespace")
entry(*C, 2, "post-cutoff, valid companion under in-force key", "3cf918efd508", M,
      "A grant after the cutoff signed by the slot's in-force key M0 counts: the guard has no cutoff on Grant(M).", v1())
entry(*C, 3, "post-cutoff, no companion", "ffc8de6ee530", N,
      "An in-force artifact without a PQ companion has no Winterlock form: once the slot holds M0, every grant from it is signed by M0. A grant signed by the replaced key L0 is refused at any time, not only after the cutoff.", why="companion")
entry(*C, 4, "post-cutoff, companion present and CHECKED-invalid (refuted)", "356656b0812a", M,
      "A grant after the cutoff whose signature is invalid for the slot's key M0 is refused by the owner when submitted.", v1())
entry(*C, 5, "post-cutoff, valid companion but under a NON-in-force key", "6472159212da", M,
      "A grant after the cutoff signed by a key X that the slot does not hold is refused by the owner when submitted.", v1())
entry(*C, 6, "post-cutoff, companion present but UNCHECKED (unverifiable, not refuted)", "ee50ea221f29", N,
      "Winterlock has no unchecked signature: the owner checks the grant's signature on chain or refuses the grant.", why="unchecked")
entry(*C, 7, "pre_baseline — artifact anchored BEFORE the baseline's own anchor B (admitted classical-only, NOT governed)", "fb37f1116c3c", M,
      "A grant by the legacy key L0 before the slot moves to M (pre_baseline) is installed before the cutoff on Grant(L), so it counts.", v1())
entry(*C, 8, "revocation slot — artifact anchored BEFORE revocation still governed (stays valid)", "42b6da9abe59", M,
      "A grant by M0 before a second manager removes the slot's credential still counts after the removal: the guard checks only the device's own path.", v1())
entry(*C, 9, "revocation slot — artifact anchored AT/AFTER revocation no longer governed (REFUTED even pre-cutoff)", "75bb3e00a734", M,
      "After the slot's credential was removed, a grant signed with M0 is refused by the owner, before the cutoff too: the slot has no live key.", v1())
entry(*C, 10, "boundary t == B-1 — one second before the baseline anchor: pre_baseline (resolved null, legacy admit)", "6fda027d29f5", M,
      "A grant by L0 one second before the slot moves to M is before the cutoff, so it counts.", v1())
entry(*C, 11, "boundary t == B — at the baseline anchor: in_force (activation inclusive; baseline governs FROM B, not before)", "b09ab4a572e3", M,
      "A grant in the second of the move to M, executed after the move, is signed by M0 and counts. Executed before it, it would be signed by L0 and also count, since B < C.", v1())
entry(*C, 12, "fail-closed — UNAVAILABLE chain (bindings=null, dependency unresolved) is unverifiable, never a silent admit", "ceba8c2ee826", M,
      "On the file's chain, a vote that carries no path is refused by the guard, while the recorded path counts.", v1(chain_from_file=True, evidence="none"))
entry(*C, 13, "successor non-retroactivity — artifact before the successor's anchor resolves to the BASELINE, not the successor", "5b5302f674d5", M,
      "A grant by M0 before the slot rotates to M1 counts after the rotation; its path names M0 as the issuer.", v1())
entry(*C, 14, "boundary t == R-1 — one second before revocation: still governed by the baseline (revocation exclusive on the pre side)", "312a096848be", M,
      "A grant by M0 one second before the slot's credential is removed counts.", v1())
entry(*C, 15, "boundary t == R — at the revocation anchor: authority_revoked, refused (NOT pre_baseline: t >= B)", "1054f00d3e0c", D,
      "ERC-8373 refuses an artifact at t == R. Winterlock orders the second by execution: a grant after the removal is refused, one before it counts.", same_second, "same-second")
entry(*C, 16, "resolved-empty chain (bindings=[], agent has zero bindings) — determinate refuse, NOT pre_baseline, distinct from unavailable", "5422fd74a4de", D,
      "ERC-8373 refuses an identity with no binding. In Winterlock a grant by L0 before the cutoff counts though the slot never moves to M.", no_binding, "no-binding-rule")
for i, digest, name in [
    (17, "c9a11cef6e12", "malformed — activated_at (0) BEFORE the binding's own anchor (100) cannot reopen retroactive authority: t=50 is unverifiable, NOT baseline/ADMIT"),
    (18, "999fbf69657e", "delayed activation — DORMANT GAP: binding anchored at 100 but activated_at=200; artifact at t=150 is pre_baseline (not yet governed), NOT in_force"),
    (19, "7c193a4fa107", "delayed activation boundary t == activated_at-1 (199): still pre_baseline — before the effective activation boundary B=200"),
    (20, "2a74e607a6ed", "delayed activation boundary t == activated_at (200): in_force — governance begins at B=activated_at, inclusive (B = effective boundary, not the anchor)"),
]:
    entry(*C, i, name, digest, N, "The case turns on activated_at; a Winterlock credential takes effect when it is installed.", why="activation")
entry(*C, 21, "unavailable-anchor — a derived key with NO immutable anchor (binding_anchor_time null) has no reproducible boundary B: unverifiable/REJECT, never a from-always admit (derivability != anchored authority)", "291b5d908fa5", N,
      "A key that was never installed has no Winterlock form: it cannot sign for the slot.", why="unanchored")
entry(*C, 22, "later-anchor-transition (BEFORE anchor) — the baseline while still unanchored: unverifiable/REJECT", "169174447dca", N,
      "An un-anchored binding has no Winterlock form: a key exists for the owner only once it is installed.", why="unanchored")
entry(*C, 23, "later-anchor-transition (AFTER anchor, t < B) — once anchored at 200, an artifact at 150 is pre_baseline, NOT retroactively governed by the now-anchored key", "047e4ea871ac", M,
      "A grant by L0 at 150, before the slot moves to M at 200, is before the cutoff and counts; the later move does not change it.", v1())
entry(*C, 24, "later-anchor-transition (AFTER anchor, t >= B) — an artifact at 200 is in_force under the now-anchored key", "a7a2a5901696", M,
      "A grant at 200 executed after the slot moved to M in that second is signed by M0 and counts.", v1())
entry(*C, 25, "unanchored binding ignored — un-anchored baseline + anchored successor(@200); artifact at 150 (before successor B) is pre_baseline, the un-anchored key never governs (not unverifiable, an anchored binding exists)", "dad817127424", N,
      "The case is about ignoring an un-anchored binding, which has no Winterlock form; without it, the case is case 23.", why="unanchored")
entry(*C, 26, "pre_baseline before the cutoff (cutoff C < B, t == C-1): admitted classical-only", "4a1e3405931c", M,
      "With the cutoff before B, a grant by L0 at C-1 satisfies installedAt < C and counts.", v1())
entry(*C, 27, "pre_baseline AT the cutoff (cutoff C < B, t == C): refused, the cutoff comparison is strict", "dc51b83adda7", M,
      "A grant by L0 installed at exactly C fails installedAt < C, so the guard refuses the device's vote.", v1())
entry(*C, 28, "pre_baseline AFTER the cutoff (cutoff C < B, t == B-1000000): refused, no binding in force to verify a companion under", "6e5cb5f6b37d", M,
      "A grant by L0 after the cutoff, while the slot still holds L0, is refused by the guard.", v1())
entry(*C, 29, "forged delayed genesis: binding anchored at 2000, activated_at 6000, after the cutoff (1000); forged artifact at 5000 is pre_baseline and refused", "3f6dd2461260", N,
      "The case turns on activated_at; without it the binding at 2000 would govern at 5000.", why="activation")
entry(*C, 30, "successor after revocation, gap: baseline revoked at 300, successor anchored at 500; artifact at 400 has no binding in force and is refused (pre-cutoff)", "e2cc8b466486", M,
      "Between the removal at 300 and the successor at 500 the slot is empty, so a grant signed with M0 at 400 is refused by the owner.", v1())
entry(*C, 31, "successor after revocation, in force: artifact at 600, before the cutoff, is governed by the successor and admitted classical-only", "1a65481a053d", M,
      "At 600 the slot holds M1, installed by the second manager at 500; a grant by M1 counts.", v1())
entry(*C, 32, "unproven artifact anchor, before the baseline and the cutoff: unverifiable, never pre_baseline admit", "3c06eb1d134c", M,
      "A grant by L0 installed one second after the claimed time; the voter's path states the claimed time, so the guard refuses. The recorded path counts.", v1())
entry(*C, 33, "unproven artifact anchor, in the in-force interval before the cutoff: unverifiable, never anchored_before_cutoff", "89478b941441", M,
      "As case 32 with a grant by M0: a path that states a time other than the recorded one is refused.", v1())
entry(*C, 34, "unproven artifact anchor, after the cutoff with a valid companion under the in-force key: unverifiable, the in-force key cannot be resolved without the anchor", "89fe8d6dfd72", M,
      "As case 33 after the cutoff: a path that states a time other than the recorded one is refused.", v1())
entry(*C, 35, "revoked successor, no fallback (N05): genesis at 10, rotation at 20 revoked at 30; artifact at 35 is authority_revoked, never governed by the retired genesis", "265170386808", M,
      "The slot moved to M0 at 10, rotated to M1 at 20 and was emptied at 30; at 35 a grant signed with the earlier key M0 is refused by the owner, as is any grant from the empty slot.", v1(artifact_signer="M0"))
entry(*C, 36, "revoked successor, control: the same chain, artifact at 25 is governed by the rotation", "84923966fe19", M,
      "Same history: a grant by M1 at 25, before the removal, counts.", v1())
entry(*C, 37, "earliest revocation wins (F05): revoked at 20, revoked again at 40; artifact at 30 stays authority_revoked", "0bce30512d48", M,
      "The removal at 20 is final: a grant signed with M0 at 30 is refused, and the second removal at 40 is refused because the slot is empty.", v1())
entry(*C, 38, "earliest revocation wins, control: the same chain, artifact at 19 is still governed", "a9e0eb2a7465", M,
      "Same history: a grant by M0 at 19, before the removal, counts.", v1())
for i, digest, name in [
    (39, "2a0fbf53c0e2", "activation not forward (F09): genesis anchored 100 activating 500, successor anchored 200 activating 200; the chain is malformed"),
    (40, "b701248df21e", "equal activation is forward: genesis activating 300, successor anchored 200 activating 300; artifact at 300 is governed by the successor, by chain order not list position"),
    (41, "b5d43d26aa33", "revoked before activation (R < B): anchored 20, activated_at 30, revoked at 25; artifact at 25 = R is unverifiable, not pre_baseline"),
    (42, "c3b101827f07", "revoked before activation (R < B), same chain: artifact at 24, before R, resolves as if the revocation did not exist (pre_baseline)"),
    (43, "a5c7b21aa2bc", "revoked before activation (R < B), same chain: artifact at 35, after B, is unverifiable, never governed by the revoked binding"),
    (44, "85d2b5d32465", "revoked before activation (R < B) by a listed revocation record, not revoked_at: artifact at 25 is unverifiable"),
    (45, "050d1baa5d41", "scheduled successor revoked before its activation (genesis 10; rotation anchored 20 activating 40, revoked 30): artifact at 15 is governed by genesis"),
    (46, "f882c8ed85f1", "scheduled successor revoked before its activation: artifact at 25, rotation anchored but not active, revocation not yet anchored, is governed by genesis"),
    (47, "f5af85c5391a", "scheduled successor revoked before its activation: artifact at 30 = R is unverifiable, no fallback to genesis"),
    (48, "7f5d30541ca9", "scheduled successor revoked before its activation: artifact at 45, after the rotation's B, is unverifiable; the revoked rotation never governs"),
    (49, "5ca9d1abb6b3", "R == B control: anchored 20, activated_at 30, revoked at 30; artifact at 29 is pre_baseline (an empty in-force interval is conformant)"),
    (50, "6e566289ac76", "R == B control: the same chain, artifact at 30 is authority_revoked"),
]:
    entry(*C, i, name, digest, N, "The case turns on activated_at; a Winterlock credential takes effect when it is installed.", why="activation")
entry(*C, 51, "revocation anchored before its own target (genesis 10; rotation anchored 20, revoked at 15): artifact at 17, before the rotation existed, is governed by genesis", "dfcf0cef895e", N,
      "A removal cannot name a credential installed later: it applies to the credential live in the row when it executes.", why="revocation-before-target")
entry(*C, 52, "revocation anchored before its own target: the same chain, artifact at 20, once the rotation is anchored, is unverifiable", "657d4d9c4d5a", N,
      "A removal cannot name a credential installed later, so no chain is malformed in this way.", why="revocation-before-target")

R = ("rotation", "cases")
entry(*R, 0, "artifact before any binding → ungoverned", "1920a0505c25", M,
      "A grant by L0 before the slot moves to M is before the cutoff and counts.", v1())
entry(*R, 1, "at genesis anchor → genesis governs", "5383640c1ed6", M,
      "A grant in the second of the move to M, executed after it, is signed by M0 and counts.", v1())
entry(*R, 2, "BETWEEN rotations → genesis still governs", "557f4b0e09b7", M,
      "A grant by M0 between the move to M and the rotation to M1 counts.", v1())
entry(*R, 3, "exactly AT rotation anchor → rotation-1 governs", "c0075b161fd3", M,
      "A grant in the second of the rotation, executed after it, is signed by M1 and counts.", v1())
entry(*R, 4, "after rotation → rotation-1 governs", "821f253e8cd3", M,
      "A grant by M1 after the rotation counts.", v1())
entry(*R, 5, "post-cutoff after rotation, companion under NEW in-force key → admit", "57eab40eeecd", M,
      "With the cutoff between the move to M and the rotation, a grant by M1 after the cutoff counts: Grant(M) has no cutoff and the move from L0 was before it.", v1())
entry(*R, 6, "post-cutoff after rotation, companion under RETIRED key → reject (rotation enforced)", "4da12231b21d", M,
      "After the rotation to M1, a grant signed with the replaced key M0 is refused by the owner.", v1())

V = ("revocation", "cases")
entry(*V, 0, "before binding existed → ungoverned", "b11b16fda8f9", M,
      "A grant by L0 before the slot moves to M is before the cutoff and counts.", v1())
entry(*V, 1, "after binding, BEFORE revocation → governed (stays valid)", "74828aa55a3f", M,
      "A grant by M0 before the removal counts after the removal.", v1())
entry(*V, 2, "exactly AT revocation anchor time → no longer governed", "6c912b62cf2f", D,
      "ERC-8373 refuses an artifact at t == R. Winterlock orders the second by execution: a grant after the removal is refused, one before it counts.", same_second, "same-second")
entry(*V, 3, "after revocation → no longer governed", "9d85d7775470", M,
      "After the removal, a grant signed with M0 is refused by the owner.", v1())
entry(*V, 4, "pre-revocation post-cutoff, valid companion under the (then-live) key → admit", "4417f2efeac2", M,
      "With the cutoff between the move to M and the removal, a grant by M0 after the cutoff counts.", v1())
entry(*V, 5, "post-revocation post-cutoff, valid companion under the REVOKED key → still rejected (binding is gone)", "ae782aa5e542", M,
      "After the removal and the cutoff, a grant signed with M0 is refused by the owner.", v1())

S = ("successor_paths", "succession_cases")
SUCCESSION = "The binding is a succession of ownership through a registry transfer, which has no Winterlock form."
for i, digest, name, line, why in [
    (0, "fe0a207a1efa", "#2338 case 8 under (a): buyer succession in the sale's block, buyer-key companion after", SUCCESSION, "succession"),
    (1, "c0d28cdc3baf", "#2338 case 11 under (a): buyer succession, companion under the SELLER's PQ key", SUCCESSION, "succession"),
    (2, "6f9b94ddf6c4", "standalone buyer genesis (no predecessor) while the seller's chain has a tip", SUCCESSION + " A member has one bootstrap, made at creation.", "succession"),
    (3, "d119cfdfffdc", "buyer names a predecessor that is not the tip", SUCCESSION + " A link always names its issuer's live stamp.", "succession"),
    (4, "fe28d3b411e2", "succession transfer to someone else (the escrow), buyer claims it", SUCCESSION, "succession"),
    (5, "5389623c8ac0", "succession transfer anchored after b", SUCCESSION, "succession"),
    (6, "a0d2be31845f", "buyer sold on before binding: a later transfer away precedes b", SUCCESSION, "succession"),
    (7, "6c868042ed0f", "succession transfer not yet final", SUCCESSION, "succession"),
    (8, "4518621c42db", "succession transfer evidence fails", SUCCESSION, "succession"),
    (9, "c53aa7aee78e", "succession transfer before the tip's anchor", SUCCESSION, "succession"),
    (10, "c107181f5753", "buyer without proof of possession of its PQ key", SUCCESSION + " Possession proofs exist in Winterlock, but not on this path.", "succession"),
    (11, "c853480e6771", "terminal_owner applies at t_b: succession does not bypass it", "The case turns on a terminal_owner record and a succession.", "terminal"),
    (12, "0c406c991aa8", "unlifted terminal_incident, succession only: refused", "The case turns on a terminal_incident record and a succession.", "terminal"),
    (13, "3f3374550407", "unlifted terminal_incident, fleet recovery committing to the buyer's keys", "The case turns on a fleet recovery after a terminal_incident.", "terminal"),
    (14, "cd8d4bf943d4", "unlifted terminal_incident, recovery to the buyer's keys, but the succession transfer is to the escrow", "The case turns on a fleet recovery and a succession transfer.", "terminal"),
    (15, "3a1dfebf0b4d", "no incident, a recovery presented with the succession", "The case turns on a fleet recovery record presented with a succession.", "terminal"),
    (16, "ec88f9840a00", "succession with an incomplete transfer history", SUCCESSION, "succession"),
    (17, "d2ec69b2627f", "succession on the recovery path with an incomplete transfer history", "The case turns on a fleet recovery and a registry transfer history.", "terminal"),
    (18, "23021e1854db", "CONTROL: incomplete history, but the named transfer goes to someone else", SUCCESSION, "succession"),
    (19, "acb29773aaac", "succession_transfer given as a bare time instead of a position", "The case is about the form of a succession_transfer position.", "positions"),
    (20, "5af462425410", "seller rotation after the sale (established non-owner), seller continuity signature", "The rotation is refused because registry transfers establish another owner; a member has no registry owner.", "ownership"),
    (21, "8337783d3a8a", "owner rotation before any transfer", "The rotation is admitted because the registry shows its key as owner; a member has no registry owner.", "ownership"),
    (22, "100f18fe6d93", "rotation whose ownership cannot be established (transfer read incomplete)", "The rotation is held because registry ownership is not established; a member has no registry owner.", "ownership"),
    (25, "91c8692e94d8", "succession_transfer on another chain (chainId 10), same block, index and log", "The case compares registry positions across chains.", "positions"),
    (26, "7d80269b3a54", "successor anchored on another chain (chainId 10)", "The case compares a succession's registry positions across chains.", "positions"),
    (27, "406957b5e063", "succession_transfer position object without chainId", "The case is about the form of a succession_transfer position.", "positions"),
    (28, "14fa921c72f8", "successor anchor not final", "The case turns on the finality of the successor's anchor.", "finality"),
    (29, "60455d243433", "successor anchor not final, and it names a non-tip predecessor", "The case turns on the finality of the successor's anchor.", "finality"),
    (30, "eb8ecbb18245", "CONTROL: successor anchor final, non-tip predecessor", SUCCESSION, "succession"),
    (31, "ceadaff6e527", "successor anchor not final on the recovery path", "The case turns on the finality of the successor's anchor on the recovery path.", "finality"),
]:
    entry(*S, i, name, digest, N, line, why=why)
entry(*S, 23, "rotation on an identity whose subject names no registry", "a771bdc89885", M,
      "A rotation of the slot from M0 to M1, signed by M0 with M1's possession proof, is installed, and a grant signed by M1 counts. No registry step applies.", rotation)
entry(*S, 24, "ordinary rotation without continuity signature", "82d25d4156a4", M,
      "A rotation without M0's signature is refused by the owner, so a grant signed by M1 is refused too. The ERC decides at 8(b), before any registry step.", rotation)

K = ("successor_paths", "recovery_distinct_key_cases")
for i, digest, name, line in [
    (0, "f443aeb80c0b", "F5: fleet recovery to a new PQ key, by the owner before any sale", "The case turns on a fleet recovery after a terminal_incident and on registry ownership."),
    (1, "ab8b90cd9087", "F5: fleet recovery reusing the incident binding's PQ key", "The case turns on a fleet recovery after a terminal_incident. Read from the code: a Winterlock reset refuses a successor key equal to the releasing credential's key, and does not compare it with the replaced manager's key."),
    (2, "17daa36c7e76", "F5 with succession: buyer recovers to the seller's PQ key", "The case turns on a fleet recovery and a succession transfer."),
    (3, "f83c47c8706b", "seller's fleet recovery after the sale (established non-owner)", "The case turns on a fleet recovery and registry ownership."),
    (4, "6ea65657defd", "fleet recovery whose ownership cannot be established (transfer read incomplete)", "The case turns on a fleet recovery and registry ownership."),
]:
    entry(*K, i, name, digest, N, line, why="terminal")

F = ("successor_paths", "anchor_finality_cases")
for i, digest, name in [
    (0, "300732b60fe0", "all decision-bearing anchors final"),
    (1, "358b1fef14c1", "artifact anchor not final"),
    (2, "c81df5681585", "in-force binding anchor not final"),
    (3, "cd961f44ffad", "earlier binding anchor not final"),
    (4, "75b32cfa62f5", "revocation before the artifact not final"),
    (5, "c165690b7393", "fleet seed_epoch_rotation record setting the current epoch not final"),
    (6, "6ecf2e31d1a0", "recovery-route designation anchor not final"),
    (7, "1b809b524228", "fleet epoch and route designation both final"),
    (8, "e053dcace782", "statement anchored after the artifact not final"),
]:
    entry(*F, i, name, digest, N, "Finality is an input of the case; an on-chain check has no such input.", why="finality")

Q = ("successor_paths", "rotation_resolution_cases")
for i, digest, name in [
    (0, "e41960e21d7e", "artifact after an owner rotation"),
    (1, "9a2b5a81855a", "artifact after a rotation by an established non-owner"),
    (2, "499a07264bc1", "artifact after a rotation whose ownership is not established"),
    (3, "9f5d7b962bbe", "artifact at the rotation's anchor time, ownership not established"),
    (4, "b93b57348842", "artifact before a rotation whose ownership is not established"),
]:
    entry(*Q, i, name, digest, N, "The case is decided by registry ownership of the rotation; a member has no registry owner.", why="ownership")

H = ("successor_paths", "held_rotation_admission_cases")
for i, digest, name in [
    (0, "63e18a764c52", "owner rotation after a held rotation"),
    (1, "123865ba9efd", "owner rotation after a held rotation whose dependency is a position not yet final"),
    (2, "f3d38d794d3f", "buyer succession after a held rotation"),
    (3, "d15c877a8d08", "the held rotation itself, presented again once its ownership is established"),
    (4, "a1153b9db396", "a successor anchored before a held rotation is not held by it"),
    (5, "9c6bda328ecd", "a hold in the successor's own block, later transaction (same anchor time)"),
    (6, "649692719ab0", "a hold in the successor's own block, later log only (same anchor time)"),
]:
    entry(*H, i, name, digest, N, "The case turns on a rotation held for unestablished registry ownership; Winterlock holds no rotations.", why="ownership")
entry(*H, 7, "a successor in the tip's own block, later transaction", "789da2cfad6b", D,
      "ERC-8373 refuses a successor anchored in its predecessor's block. Winterlock installs a rotation in the same second as the previous one, and a grant by the new key counts.", same_block_rotation, "same-second")
entry(*H, 8, "a successor in the tip's own block, later log only", "931673606150", D,
      "As case 7: Winterlock orders links by the hash chain, not by time, so the same-block rotation is installed.", same_block_rotation, "same-second")


# ---------------------------------------------------------------------------

def blob_id(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def digest(case):
    canonical = json.dumps(case, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return hashlib.sha256(canonical.encode()).hexdigest()[:12]


def build(vectors):
    problems, cases, seen = [], [], set()
    for set_, src in SOURCES.items():
        path = vectors / pathlib.PurePosixPath(src["file"]).name
        data = path.read_bytes()
        if blob_id(data) != src["blob"]:
            problems.append(f"{path.name}: git blob {blob_id(data)}, pinned {src['blob']}")
            continue
        doc = json.loads(data)
        for section in src["sections"]:
            for index, case in enumerate(doc[section]):
                key = (set_, section, index)
                seen.add(key)
                row = TABLE.get(key)
                if row is None:
                    problems.append(f"{set_} {section}[{index}]: no table entry ({case['name']})")
                    continue
                if row["name"] != case["name"] or row["digest"] != digest(case):
                    problems.append(f"{set_} {section}[{index}]: case changed (digest {digest(case)})")
                    continue
                out = {
                    "id": f"{set_}/{section}/{index}",
                    "source": {"set": set_, "file": src["file"], "commit": src["commit"], "section": section,
                               "index": index, "name": case["name"], "digest": digest(case)},
                    "status": row["status"],
                    "justification": row["justification"],
                    "erc_expected": case.get("expected"),
                }
                if case.get("expected_artifact") is not None:
                    out["erc_expected_artifact"] = case["expected_artifact"]
                if row["status"] == N:
                    out["concept"] = row["why"]
                else:
                    if row["status"] == D:
                        out["difference"] = row["why"]
                    try:
                        out["scenarios"] = row["how"](doc, case)
                    except Unmappable as error:
                        problems.append(f"{out['id']}: {error}")
                        continue
                cases.append(out)
    for key in TABLE:
        if key not in seen:
            problems.append(f"{key}: table entry without a case")
    if problems:
        raise SystemExit("\n".join(problems))

    summary = {}
    for c in cases:
        counts = summary.setdefault(c["source"]["set"], {"total": 0, M: 0, D: 0, N: 0, "scenarios": 0})
        counts["total"] += 1
        counts[c["status"]] += 1
        counts["scenarios"] += len(c.get("scenarios", []))
    return {
        "about": "ERC-8373 conformance cases (CC0) translated into Winterlock terms. Generated by generate.py from the pinned vectors and its mapping table; see README.md. Run by contracts/test/flat/Erc8373Vectors.t.sol.",
        "sources": [{"set": k, "file": v["file"], "commit": v["commit"], "ref": v["ref"], "git_blob": v["blob"]}
                    for k, v in SOURCES.items()],
        "spec": SPEC,
        "winterlock": {
            "created_at": CREATED_AT,
            "link_cap": LINK_CAP,
            "rows": {"slot": 0, "co": 1, "device": 3},
            "profiles": {
                "L": "legacy profile: the profile of the member's genesis key (in the tests the built-in leanSPHINCS-f profile, signed through a stand-in for its verifier); it plays the part of the ERC's classical key",
                "M": "PQ profile that the Safe trusts without a cutoff (a symbolic test profile); it plays the part of the ERC's bound PQ keys",
                "T": "one-time transaction key profile of the device (a symbolic test profile)",
            },
        },
        "statuses": {
            M: "the case has a Winterlock counterpart; the runner checks the ERC-8373 decision",
            D: "Winterlock answers differently on purpose; the runner checks Winterlock's answer",
            N: "the case turns on a concept that Winterlock does not have",
            "failing": "mapped, but Winterlock does not give the ERC-8373 decision; the runner fails on it",
        },
        "digest": "first 12 hex digits of the SHA-256 of the case object serialized with sorted keys, separators ',' and ':' and no ASCII escaping",
        "differences": {k: {"text": v, "cases": [c["id"] for c in cases if c.get("difference") == k]}
                        for k, v in DIFFERENCES.items()},
        "concepts": {k: {"text": v, "cases": [c["id"] for c in cases if c.get("concept") == k]}
                     for k, v in CONCEPTS.items()},
        "summary": summary,
        "cases": cases,
    }


def dumps(value, indent=0):
    """JSON with every object or list that fits in 116 characters on one line."""
    flat = json.dumps(value, ensure_ascii=False, separators=(", ", ": "))
    if not isinstance(value, (dict, list)) or len(flat) + indent <= 116 or not value:
        return flat
    pad = " " * (indent + 1)
    if isinstance(value, dict):
        items = [f"{pad}{json.dumps(k, ensure_ascii=False)}: {dumps(v, indent + 1)}" for k, v in value.items()]
        return "{\n" + ",\n".join(items) + "\n" + " " * indent + "}"
    return "[\n" + ",\n".join(pad + dumps(v, indent + 1) for v in value) + "\n" + " " * indent + "]"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--vectors", required=True, type=pathlib.Path)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--out", type=pathlib.Path)
    group.add_argument("--check", type=pathlib.Path)
    args = parser.parse_args()
    text = dumps(build(args.vectors)) + "\n"
    if args.out:
        args.out.write_text(text, encoding="utf-8")
        return 0
    if args.check.read_text(encoding="utf-8") != text:
        print(f"{args.check} differs from the generated case file", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
