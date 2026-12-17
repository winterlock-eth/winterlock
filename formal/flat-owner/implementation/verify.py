"""Generate Blanc certificates for the deployed owner and its leanSphincs-f and D6 adapters.

The untrusted producer is pinned by owner-evm. The default run rebuilds all of
its output in a fresh directory, with no imported FlatV artifacts from previous
runs, and checks every proof folder.

Developer mode (`work`, `only`): a persistent work directory keeps the compiled
modules. A module is compiled again only when its .lean bytes, the Lean
arguments or one of its imports changed (an import in the work directory by
its own key, any other import by its .olean bytes and Lake trace). `only`
compiles the base (certificate, lift and dispatch) and the named proof folders
with what they import, and runs the result checks of those folders alone.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile

from .creation import generate as member

HERE = Path(__file__).resolve().parent
FLAT = HERE.parent
OWNER = FLAT.parent / "owner-evm"
BLANC = OWNER / ".lake/packages/blanc"
# The repository's Blanc patch (formal/patches/README.md): it adds the EXTCODECOPY the runtime and the member's creation
# code use to Blanc's lifter and checker.
BLANC_PATCH = runpy.run_path(str(FLAT.parent / "patches/blanc.py"))


def prepare_blanc():
    """Apply the Blanc patch where this proof reads Blanc: owner-evm's packages, whose Blanc lifts the code and checks
    the certificates, and those of the two verifier projects whose builds the proof imports. Require each build to be
    up to date with it. Lake may fetch Blanc afresh at any time, so each check runs this before it lifts or compiles."""
    try:
        BLANC_PATCH["prepare"](OWNER, FLAT.parent / "lsf-evm", FLAT.parent / "wots-evm", built=True)
    except BLANC_PATCH["PatchError"] as e:
        raise SystemExit(str(e))
NAMESPACE = "Blanc.Lift.FlatSafeOwner"
SHA256 = "ce2b2139d947b4fdb425f19c38cd567059b6bf7c577dcc0984b9b493d25617ae"
RESULTS = ["code_size", "cert_execs_staticcall", "cert_check", "jumps_ok", "lifted", "member_run"]
ADAPTER_NAMESPACE = "Blanc.Lift.LeanSphincsProfile"
ADAPTER_SHA256 = "1721a744a77a98f6f2574114797c00424bcb9be51bf54dd545d6029cede5f61f"
RANGES = 600
PARTS = 3
RETIRE = ("BoolReturn", "ExtCopy", "PresenceInstructions", "RetireCalls", "RetireHash", "RowEra",
          "PresenceCheck", "RowMemory", "ProfileMemory", "RetireGate", "PresenceProfile",
          "PresenceEnvironment", "GenesisMaterial", "DigestHash", "GenesisHash", "GenesisRun", "HeadRead",
          "RowLoad", "RowLookup", "RetireManager", "DigestMemory", "RetireSlice", "RetireDecode",
          "RetirePacking", "RetireStores", "RetireBody", "RetireFront", "RetireRows", "RetireModel",
          "RetireAuthority", "RowLaw", "DigestProof", "Enrollment", "RetireAnswer", "RetireEncode",
          "AbiMemory", "AbiSelector", "RetireCheck", "RetireLoad", "BuiltinAsk", "BuiltinLsf",
          "BuiltinOriginal", "BuiltinD6", "BuiltinCheck", "PresenceVerifier", "RetireVerify", "RetireWrite",
          "Retire", "AbiWire", "AbiArgs", "AbiPayload", "VerifierPayload", "RetireReceipt", "VerifierCode",
          "AdapterForward",
          "AdapterRun", "EnrollmentDecode", "EnrollmentKinds", "EnrollmentValid", "EnrollmentCredential",
          "RetireBridge")
RETIRE_RESULTS = ["presence_memory", "profileRun", "builtinProfileRun", "presentIdRun", "presentRun",
                  "plainRun", "presentScratch", "activeRun", "Active.state", "observed_profile",
                  "presence_check", "observed_law", "rowLookup", "manager_check", "digest_bytes",
                  "retire_live", "retire_group", "other_group", "model_step", "preserve_lookup",
                  "Retired.step", "manager_pair", "row_corresponds", "read_law", "profile_law", "digest_law",
                  "enrollment_manager", "canonical_step", "canonical_reachable", "verifier_answer", "askRun",
                  "lsfCheck", "originalCheck", "d6Check", "builtinCheck", "check_presence_after",
                  "builtin_observed", "verifyAtRun", "verifyRun", "VerifyAt.observed",
                  "VerifyAt.builtin_direct", "afterVerify", "retire_logged", "retire_checked",
                  "retire_effect", "member_retire", "wire_bytes", "args_bytes", "payload_bytes",
                  "Accepts.state", "VerifyAt.accepts", "invocation", "invocation_key", "invocation_profile",
                  "verifier_payload", "verifier_of_answer", "verifier_code", "verifier_direct",
                  "adapter_dependency", "adapter_packed",
                  "forwards_of_run", "enrollment_valid_frame", "ValidEnrollment.manager",
                  "ValidEnrollment.credential_facts", "retire_bridge"]
PACKED = ("PackedDecode", "PackedInput", "PackedCall", "PackedProof")
PACKED_RESULTS = ["decoded", "packed_input", "called", "cert_check", "forwards"]
LSF_RESULTS = ["lsf_of_answer", "adapter_lsf_verify", "lsf_pinned", "adapter_lsf_sound", "retirement_lsf"]
OPERATIONS = ("Routes", "Trail", "Select", "Guards")
OPERATION_RESULTS = ["Routes.operation_paths", "Routes.view_storage", "Routes.mutator_checks", "Routes.deadline_check"]
EDIT = ("EditDefs", "EditCalls", "EditFront", "EditCopy", "EditPack", "EditEvents", "Registration", "EditDate",
        "EditKey", "EditAllowed", "EditRotation", "EditIssue", "EditPermission", "EditDigestHead",
        "EditDigestEncoding", "EditDigest", "EditRows", "EditValid", "EditChecks", "EditUpdate", "EditHeadEncoding",
        "EditAdvance", "EditFact", "EditEnc", "EditRegister", "EditPossession", "EditHistoryRoot", "EditJoin",
        "EditDeleteGuard", "EditSurvivor", "EditReach", "EditProof", "EditHistory", "EditJournal", "EditEffect",
        "EditView", "EditModel", "EditCredential", "EditSigner", "EditPermissionModel", "EditStamp", "EditFrame",
        "EditCandidate", "EditBridge", "EditPrior", "EditOpening", "EditLsf", "EditMember",
        "EditRoles", "EditSelector")
EDIT_RESULTS = ["Edit.copy", "Edit.eventKey", "Edit.datedHash", "Edit.storeRun", "Edit.allowedRun", "Edit.Allowed.current",
                "Edit.edit_digest_bytes", "Edit.untilGrant", "Edit.untilBranch", "Edit.advanceFields",
                "Edit.installRun", "Edit.untilJoin", "Edit.historyRun", "Edit.installPath", "Edit.deletePath",
                "Edit.finishManager", "Edit.reach",
                "Edit.edit_reach", "Edit.edit_bounds", "Edit.edit_permission", "Edit.edit_grant", "Edit.edit_survivor", "Edit.edit_path",
                "Edit.edit_delete", "Edit.edit_delete_logs", "Edit.edit_install_facts",
                "Edit.historyDigest_install", "Edit.historyHead_genesis", "Edit.edit_head", "Edit.edit_delete_blank",
                "Edit.edit_live", "Edit.delete_authority", "Edit.live_view", "Edit.submitted_facts",
                "Edit.Separated.apart", "Edit.stored_row", "Edit.installed_submitted",
                "Edit.installed_eq", "Edit.installed_live", "Edit.edit_credential", "Edit.key_bytes",
                "Edit.install_key_bytes", "Edit.edit_delete_blank_logs", "Edit.replacement_height",
                "Edit.digest_law", "Edit.granted", "Edit.possessed", "Edit.edit_delete_present",
                "Edit.edit_permission_model", "Edit.issuer_reusable", "Edit.stamp_bind", "Edit.edit_target", "Edit.edit_install_model_logs",
                "Edit.preserve_edit", "Edit.edit_checked", "Edit.issuer_found", "Edit.survivor_manager",
                "Edit.candidate_eq", "Edit.edit_rep", "Edit.edit_step", "Edit.edit_bridge",
                "Edit.prior", "Edit.Prior.digest_eq", "Edit.Prior.head_eq", "Edit.edit_emitted",
                "Edit.replay_eq", "Edit.edit_replay_logs", "Edit.edit_opening", "Edit.edit_journal",
                "Edit.accepts_lsf_at", "Edit.installed_material", "Edit.grant_lsf", "Edit.possession_lsf",
                "Edit.grant_sound_lsf", "Edit.possession_sound_lsf", "Edit.member_bridge",
                "Edit.edit_install_trace", "Edit.edit_install_logs", "Edit.edit_proofs", "Edit.edit_rotation_logs", "Edit.edit_rotation",
                "Edit.edit_delegation", "Edit.member_edit"]
SIGNATURE = (
    "SignDefs", "SignAbi", "SignVersion", "SignBody", "SignMagic", "SignFront", "SignHeader", "SignSlice",
    "SignSplit", "SignDomain", "SignDigest", "SignCheck", "SignReturn", "SignNonceRead",
    "SignNonceCall", "SignNonce", "SignVoteMemory", "SignEnvelope", "SignQuery", "SignPrior",
    "SignRights", "SignIndexArithmetic", "SignIndex", "SignStatement", "SignEncode",
    "SignApproval", "SignVerify", "SignResult", "SignProof", "SignLeaf", "SignLsf",
    "SignModel", "SignBridge", "SignMember", "SignReport",
)
SIGNATURE_RESULTS = [
    "Sign.selector_bind", "Sign.dispatch", "Sign.versionRun", "Sign.split", "Sign.digest", "Sign.nonceGuard",
    "Sign.envelope", "Sign.rights", "Sign.index", "Sign.index64", "Sign.approval", "Sign.verify",
    "Sign.signed_path", "Sign.signed", "Sign.tree_transaction", "Sign.signed_leaf", "Sign.leaf_unique",
    "Sign.row_decoded", "Sign.prior", "Sign.digest_eq", "Sign.model_check", "Sign.counted", "Sign.signed_bridge",
    "Sign.member_bridge", "Sign.signed_lsf", "Sign.sound_lsf",
]
SIGNATURE_METHODS = ("isValidSignature(bytes32,bytes)", "isValidSignature(bytes,bytes)")
CONFIGURE = (
    "ConfigCalls", "ConfigArgs", "ConfigFront", "ConfigCopy", "ConfigHash", "ConfigDigest", "ConfigGate",
    "ConfigAuthorize", "ConfigFinish", "ConfigPack", "ConfigRetire", "ConfigWrite", "ConfigEnableGuard",
    "ConfigEnableWrite", "ConfigPath", "ConfigStored", "ConfigProof", "ConfigModel", "ConfigGrant",
    "ConfigSwitch", "ConfigFrame", "ConfigStep", "ConfigBridge", "ConfigMember", "ConfigLsf", "ConfigReport",
)
CONFIGURE_RESULTS = [
    "Config.dispatch", "Config.copy", "Config.hash", "Config.gate", "Config.digest", "Config.authorize",
    "Config.path", "Config.enableGuard", "Config.writeProfile", "Config.enableWrite", "Config.retire",
    "Config.finish", "Config.stored", "Config.configure_logged", "Config.configure", "Config.managers",
    "Config.admission", "Config.retirement", "Config.digest_law", "Config.invocation_key",
    "Config.verifier_payload", "Config.configure_lsf", "Config.configure_lsf_model", "Config.preserve", "Config.grant",
    "Config.permittedSwitch", "Config.builtin_collision", "Config.step", "Config.configure_bridge",
    "Config.member_logs", "Config.member_bridge",
]
RESET = (
    "ResetFront", "ResetIssuer", "ResetGuard", "ResetDigestEncoding", "ResetDigest", "ResetVerify",
    "ResetCopy", "ResetAccept", "ResetPath", "ResetFacts", "ResetBegin", "ResetFinal",
    "ResetProof", "ResetEffect", "ResetModel", "ResetSigner", "ResetRepresentation", "ResetStep",
    "ResetGrant", "ResetBridge", "ResetMember", "ResetLsf", "ResetOpening", "ResetReport",
)
RESET_RESULTS = [
    "Reset.bounded_step",
    "Reset.dispatch", "Reset.issuer", "Reset.guard", "Reset.digestEncoding", "Reset.digest",
    "Reset.release", "Reset.accept", "Reset.planCopy", "Reset.root", "Reset.path",
    "Reset.facts", "Reset.beginRun", "Reset.rowArg", "Reset.finish", "Reset.reset", "Reset.final_manager",
    "Reset.reset_lsf", "Reset.effect", "Reset.nextCodec_plan", "Reset.next_row", "Reset.heir_live",
    "Reset.preserve_reset", "Reset.first_head", "Reset.genesisHead_of_history", "Reset.heads_of_history",
    "Reset.digest_law", "Reset.can_release", "Reset.signer",
    "Reset.release_payload", "Reset.accept_payload", "Reset.released", "Reset.accepted",
    "Reset.manager_of_acceptance", "Reset.step", "Reset.grant", "Reset.HistoryContext.context",
    "Reset.reset_bridge",
    "Reset.reset_step", "Reset.reset_emitted", "Reset.reset_replay_logs", "Reset.reset_journal",
    "Reset.member_logs", "Reset.member_bridge",
]
REFINEMENT = (
    "AllCases", "AllRetire", "AllHeight", "AllResult", "AllMain", "AllMember",
    "AllInvariant", "AllEncoding", "AllReport",
)
REFINEMENT_RESULTS = [
    "All.cases_of_run", "All.retire_step", "All.Bounded.initial", "All.Bounded.configure",
    "All.Bounded.edit", "All.Bounded.reset", "All.Bounded.retire", "All.Bounded.voter",
    "All.keyHeight_sign", "All.refines", "All.member_refines", "All.initial", "All.invariant", "All.advance",
    "Encoding.compiled_eq", "Encoding.fits", "Encoding.digest_collision", "Encoding.cross_role",
]
CREATION = (
    "InitArgs", "InitCalls", "InitFront", "InitDecode", "InitCheck", "InitReturn", "InitHash", "InitGenesis",
    "InitProfile", "InitAnnounce", "InitPath", "InitStorage", "InitDeposit", "InitSettlement", "InitMember",
    "InitResult", "InstallClean", "InstallSettlement", "InitInvariant", "InitGenesisOf", "InitOpening", "InitJournal",
    "InitJournalStep", "InitJournalMember", "InitReport",
)
CREATION_RESULTS = [
    "Init.Member.suffix_checked", "Init.Member.lifted", "Init.Member.member_init", "Init.Member.args_len",
    "Init.Member.creation_size", "Init.Member.window", "Init.Member.abi", "Init.Member.constant",
    "Init.Member.dispatch", "Init.Member.decode", "Init.Member.check", "Init.Member.profileId",
    "Init.Member.builtinLsf", "Init.Member.present", "Init.Member.keep", "Init.Member.nonzero",
    "Init.Member.plain", "Init.Member.domain", "Init.Member.fact", "Init.Member.bind",
    "Init.Member.genesisPlan", "Init.Member.writeEncode", "Init.Member.keyEncode", "Init.Member.genesis",
    "Init.Member.announce", "Init.Member.proxy_return", "Init.Member.path", "Init.Member.written",
    "Init.Member.first_fields", "Init.Member.member_plan", "Init.Member.member_head",
    "Init.Member.member_stamp", "Init.Member.code_material", "Init.Member.genesis_state",
    "Init.Member.bootstrap_reads", "Init.Member.bootstrap", "Init.Member.constructor_run",
    "Init.Member.constructor_frame", "Init.Member.install", "Init.Member.Installed.genesis",
    "Init.Member.Installed.bootstrap", "Init.Member.deployed", "Init.Member.checked", "Init.Member.refuses",
    "Init.Member.refuses_message", "FlatSafeOwner.Init.empty_storage", "FlatSafeOwner.Init.runtime_head",
    "FlatSafeOwner.Init.deposit", "FlatSafeOwner.Init.settlement", "Init.Member.raw_clean",
    "Init.Member.installs", "Init.Member.creation_iff", "Init.Member.codec_head", "Init.Member.Installed.initial",
    "FlatSafeOwner.genesisMaterial_runtime", "Init.Member.key_word", "Init.Member.fact_nonzero",
    "Init.Member.domain_parts", "Init.Member.genesisStamp_eq", "Init.Member.Installed.key",
    "Init.Member.Installed.genesisOf", "Init.Member.Installed.genesisHashes",
    "Init.Member.genesis_replay", "Init.Member.Installed.replay_logs", "Init.Member.Installed.journal",
    "FlatSafeOwner.Journal.initial", "FlatSafeOwner.Journal.Invariant.frame", "FlatSafeOwner.Journal.retire_linked",
    "FlatSafeOwner.Journal.advance", "FlatSafeOwner.Journal.member_advance",
]
TRACE = (
    "TraceOrigin", "TraceKeys", "TraceVote", "TraceAll", "TraceReceipt", "TraceManage", "TraceAdvance",
    "TraceMember", "TraceReusable", "TraceD6", "TraceReport",
)
HISTORY_RESULTS = ["History.run", "keys_valid", "Grant.reusable", "wots_enrolled", "tx_valid"]
TRACE_RESULTS = [
    "All.SignedInvariant.invariant", "All.SignedInvariant.initial", "All.signed_invariant",
    "All.advance_signed", "All.approval_origin", "Edit.grant_accepts", "Edit.possession_accepts",
    "Signed.verify", "Signed.reset", "Signed.edit",
    "Signed.initial", "Signed.advance", "Signed.member", "Sign.valid_lsf", "Sign.tx_valid_d6",
]
LIVE = ("LiveSwitch", "LiveDispatch", "LiveCode", "LiveWalk", "LivePlan", "InstallJumps", "InstallExact",
        "LiveReport")
LIVE_RESULTS = [
    "FlatSafeOwner.Live.routed", "FlatSafeOwner.Live.dispatched", "FlatSafeOwner.Live.succeeds",
    "FlatSafeOwner.Live.routes_checked", "FlatSafeOwner.Live.rx_extcodehash",
    "FlatSafeOwner.Live.rx_hash_after_size", "FlatSafeOwner.Live.rx_extcodecopy",
    "FlatSafeOwner.Live.plan_succeeds",
    "Init.Cert.jumpsOk_suffix", "Init.Member.jumps_ok", "Init.Member.jumps_creation",
    "Init.Member.exact_frame", "Init.Member.installs_exact",
]
BUILD = (
    "BuildWalk", "BuildState", "BuildFront", "BuildDecode", "BuildSteps", "BuildLeaf", "BuildHash",
    "BuildGenesis", "BuildTail", "BuildStore", "BuildAnnounce", "BuildReturn", "BuildCheck",
    "BuildAdvanceErase", "BuildInstall", "BuildReport",
)
BUILD_RESULTS = [
    "buf_size", "build_front", "build_decode", "hash_store", "hash_load", "hash_log", "Pinned.state",
    "erase_exact", "build_builtin", "build_keep", "build_presence", "build_hash", "build_fact",
    "build_fact_configured", "build_plan", "build_write", "build_key", "build_register_domain",
    "build_register_link", "build_register", "build_configured", "build_written", "build_store",
    "build_announce", "build_return", "build_check", "build_raw", "build_install",
]
VIEWS = (
    "ViewRead", "ViewWalks", "ViewFlags", "ViewPlan", "ViewActivity", "ViewRetired", "ViewEntry",
    "ViewRow", "ViewHistory", "ViewQuery",
    "ViewHeadEncode", "ViewHead", "ViewProfileEncode", "ViewProfile",
    "ViewDigestArgs", "ViewDigest", "ViewGrant",
    "ViewConfigureDigest", "ViewRetireDigest", "ViewApprovalArgs", "ViewApprovalDigest",
    "ViewProxy", "ViewReport",
)
VIEW_RESULTS = [
    "readView", "decodeWord", "decodeExact", "decodeGroup", "returnWord", "returnBool",
    "finishWord", "flag", "planW_fwd", "planHash", "era", "activeW_fwd", "active", "retired",
    "entered", "id_decode", "widths", "encode", "rowAt", "encodeExact", "rowAt_succeeds",
    "history_fwd", "historyRoot", "historyRoot_succeeds",
    "encodeHead", "head", "encodeProfile", "profileBlank_fwd", "profileOf",
    "digestBody", "retireArgs", "configureArgs", "resetArgs", "editArgs",
    "approvalArgs", "editDigest", "resetDigest", "configureDigest", "retireDigest", "approvalDigest",
]
VIEW_METHODS = (
    "rowAt(uint128)", "planHash()", "era()", "retired(bytes32)", "head(uint64)", "active(bytes32)", "profileOf(bytes32)",
    "editDigest(uint128,uint128,(bytes32,bytes32,address,uint64,uint8,uint8),bool,uint64)",
    "resetDigest(uint128,(uint64,uint128,bytes32,bytes32),bool,uint64)",
    "configureDigest(uint128,bytes32,bool,uint64)", "retireDigest(uint128,uint64,uint64)",
    "approvalDigest((uint128,address,bytes32,bool,uint256,uint8))", "historyRoot(uint128)",
    "MANAGE()", "ROTATE()", "ISSUE()", "TX()", "MESSAGE()", "RECOVER()",
)
PROGRESS = (
    "LiveMemory", "LiveSpent", "LiveExt", "LiveLeaf", "LiveActive",
    "LivePlanHash", "LiveLoad", "LiveGenesis", "LiveGenesisWalk", "LiveRowAt",
    "LiveStatement", "LiveCopy", "LiveStaticFrame", "LiveCap", "LivePrepare",
    "LiveReply", "LiveAnswer", "LiveDecode", "LiveBuiltin", "LiveVerify", "LiveBuiltinOriginal",
    "LiveCall", "LiveVerifyTable", "LiveManager", "LiveHead", "LiveDigest",
    "LiveHeadAll", "LiveRetireCheck", "LiveRetireStore",
    "LiveSurvival", "LiveD6", "LiveD6Answer", "LiveVerifyWalk", "LiveEntry", "LiveRetire", "LiveRetireReport",
)
PROGRESS_RESULTS = [
    "startRoom", "startSize", "era_fwd", "load_fwd", "genesis_fwd",
    "rowAt_fwd", "active_fwd", "plan_fwd", "domain_fwd", "statementOf_fwd",
    "args_fwd", "call_capped", "prepare", "reply", "answer",
    "arg128_fwd", "arg64_fwd", "decode_fwd", "deadline_fwd", "slice_fwd",
    "add_fwd", "builtin141_fwd", "verify_fwd", "verifyOriginal_fwd", "argWire32", "check_fwd", "verifyTable_fwd",
    "ProfilePresent.preserved", "VerifyWalk.lsf", "VerifyWalk.original", "VerifyWalk.table", "VerifyWalk.d6", "current_fwd", "manager_fwd",
    "head_fwd", "headEvery_fwd", "headPubEvery_fwd", "statement_fwd", "retireDigest_fwd",
    "retireDigestEvery_fwd", "retireCheck_fwd", "retireVerify_fwd",
    "retireHead_fwd", "retireEmit_fwd", "Manager.of_frame", "retireBody_fwd", "retireFront_fwd",
    "retire_succeeds", "mul151_fwd", "enc158_fwd", "ask155Root_fwd", "d6Ask_fwd", "d6Key_fwd", "d6_fwd",
    "builtin141D6_fwd", "pinned3_code", "D6Verifies.preserved", "verifyD6_fwd",
    "d6_not_precompile", "d6_ordinary", "d6_image_keccak", "d6_pinned", "d6_extHash", "d6_root_answer",
    "d6_verifies",
]
VOTES = (
    "VoteArgs", "VoteSlice", "VoteNonceRuns", "VoteVersion", "VoteSplit", "VoteDigest",
    "VoteKey", "VoteVote", "VoteReady", "VoteNonce", "VoteValidate", "VoteEntry", "VoteSuccess",
    "VoteD6", "VoteReport",
)
VOTE_RESULTS = [
    "bytesArg", "unpack32", "unpack66", "slice147", "load148", "add149",
    "sub146", "staticcallAt", "staticcallGrow", "Reaches.staticcallAll", "Reaches.staticcallGrow", "gate",
    "header_fwd", "splitTail_fwd", "split_fwd", "copy209_fwd", "join53_fwd", "digest_fwd",
    "dec150_fwd",
    "encode152_fwd", "voteTail_fwd", "voteTree_fwd", "voteChecks_fwd", "voteFlag_fwd", "vote_fwd", "pinned_code",
    "Ready.keep", "index_eq", "Voting.keep", "Voting.path", "Ready.voting", "ReadyD6.voting", "decode190", "nonce_word", "nonceCall", "nonceGuard", "allocateCall",
    "allocate", "validate", "copy125_fwd", "body115_fwd", "body111_fwd", "magic_fwd",
    "entry237_fwd", "entry234_fwd", "succeeds", "succeedsVoting", "succeedsD6", "d6_succeeds",
]
CATALOG = (
    "CatalogArgs", "CatalogHash", "CatalogDigest", "CatalogWrite", "CatalogBegin",
    "CatalogAuthorize", "CatalogFinish", "CatalogRetire", "CatalogEnable", "CatalogSuccess",
    "CatalogReport",
)
CATALOG_RESULTS = [
    "tuple192", "decode", "arg160", "boolArg", "allocate", "copy", "encode", "hash", "begin",
    "digest", "authorize", "storeProfile", "finish", "mark", "markWord", "retire", "PresentFor.kept",
    "guard", "enableWrite", "wrRetire_kept", "wrEnable_kept", "body", "entry", "succeeds",
]
ACTIONS = (
    "RecoverEntry", "RecoverCopy", "UpdateEntry", "UpdateHead", "UpdateWriteDate", "UpdateHistory",
    "UpdateEncoding", "UpdateOpeningAllowed", "UpdateValid", "RecoverEntryIssuer", "UpdateAdvance",
    "UpdateWriteContext", "UpdateWriteKey", "UpdateWriteEvents", "UpdateOpening", "RecoverEntryDigest",
    "UpdateWriteInstall", "RecoverEntryRelease", "UpdateEntryDigest", "UpdateEnd", "RecoverEntryGuard",
    "UpdateDelete", "UpdateEntryGrant", "UpdatePossession", "RecoverEntryAccept", "UpdatePlace", "UpdateRemove",
    "RecoverFinishBegin", "UpdateEnroll", "RecoverFinish", "UpdateAction", "UpdateSuccess", "PinnedCode",
    "RecoverSuccessInputs", "RecoverFinishInstall", "RecoverSuccess", "ActionReport",
)
ACTIONS_RESULTS = [
    "Live.Update.decode", "Live.Update.front", "Live.Update.entry",
    "Live.Update.headPubAll_fwd", "Live.Update.opening", "Live.Update.allowed_fwd", "Live.Update.encodeKey_fwd",
    "Live.Update.encodeBody_fwd", "Live.Update.join17_fwd", "Live.Update.digest", "Live.Update.grant",
    "Live.Update.deleteGuard", "Live.Update.copy", "Live.Update.deleteEvent_fwd", "Live.Update.advance_fwd",
    "Live.Update.clear", "Live.Update.remove", "Live.Update.valid_fwd", "Live.Update.oneTime_fwd",
    "Live.Update.possession", "Live.Update.history_fwd", "Live.Update.date_fwd", "Live.Update.install_fwd",
    "Live.Update.place", "Live.Update.enroll", "Live.Update.finish", "Live.Update.action", "Live.Update.body",
    "Live.Update.succeeds", "Live.keccak_empty", "Live.pinned_ne_empty", "Live.pinned_code",
    "Live.Recover.decode", "Live.Recover.copy", "Live.Recover.root", "Live.Recover.rowArg",
    "Live.Recover.encode", "Live.Recover.digest", "Live.Recover.issuer", "Live.Recover.oneTime",
    "Live.Recover.guard", "Live.Recover.release", "Live.Recover.accept", "Live.Recover.finish",
    "Live.Recover.finishBegin", "Live.Recover.finishInstall", "Live.Recover.installedManager",
    "Live.Recover.facts", "Live.Recover.body", "Live.Recover.entry", "Live.Recover.Prepared.verifier",
    "Live.Recover.ReleaseLsf.walk", "Live.Recover.AcceptLsf.walk", "Live.Recover.PreparedLsf.prepared",
    "Live.Recover.succeeds", "Live.Recover.succeeds_lsf",
]
REFERENCE = (
    "ReferenceKey", "ReferenceManager", "ReferenceCall", "ReferenceMember", "ReferenceReport",
)
REFERENCE_RESULTS = [
    "Reference.Reusable.sound", "Config.ReferenceContext.context",
    "Reset.ReferenceContext.context", "Edit.ReferenceContext.context",
    "All.ReferenceRetire.context", "Sign.ReferenceContext.context", "Reference.sound",
    "Reference.refines", "Reference.member_refines",
]
ADAPTER_LIVE = (
    "AdapterChild", "LsfRuns", "LsfDecode", "LsfJumps", "LsfReply", "LsfCall", "LsfSuccess",
    "LsfApproval", "LsfOwner", "WotsRuns", "WotsChild", "WotsJumps", "WotsDecode", "WotsBounds",
    "WotsKey", "WotsCommit", "LiveEncodeBound", "WotsEncode", "WotsReply", "WotsAnswer", "WotsForward",
    "WotsSuccess", "WotsApproval", "WotsOwner", "LsfManagement", "AdapterReport",
)
ADAPTER_LIVE_RESULTS = [
    "Init.Member.error_eq", "FlatSafeOwner.Live.verifier_child", "FlatSafeOwner.Live.lsf_length",
    "FlatSafeOwner.Live.lsf_runs", "LeanSphincsProfile.jumps_ok", "LeanSphincsProfile.dispatch",
    "LeanSphincsProfile.reply", "LeanSphincsProfile.payload_size", "LeanSphincsProfile.verified",
    "LeanSphincsProfile.succeeds", "FlatSafeOwner.Live.lsf_accepts", "FlatSafeOwner.Live.lsf_extHash",
    "FlatSafeOwner.Live.lsf_direct", "FlatSafeOwner.Live.lsf_retire_succeeds",
    "FlatSafeOwner.Live.lsf_table_retire_succeeds", "FlatSafeOwner.Live.lsf_vote_succeeds",
    "FlatSafeOwner.Live.lsf_table_vote_succeeds",
    "D6Profile.verifier_decoded", "D6Profile.verifier_runs", "D6Profile.valid_runs", "D6Profile.call",
    "D6Profile.valid", "D6Profile.Valid.index64", "D6Profile.jumps_ok", "D6Profile.Live.dispatch",
    "D6Profile.Live.bounds", "D6Profile.Live.slice", "D6Profile.Live.read", "D6Profile.Live.bindKey",
    "D6Profile.Live.body_size", "D6Profile.Live.allocation", "D6Profile.Live.encode",
    "D6Profile.Live.reply", "D6Profile.Live.finish", "D6Profile.Live.answer",
    "D6Profile.Live.forward", "D6Profile.Live.shape", "D6Profile.Live.succeeds",
    "FlatSafeOwner.Live.d6_accepts", "FlatSafeOwner.Live.d6_table_vote_succeeds",
    "FlatSafeOwner.Live.LsfSignature.walk",
    "FlatSafeOwner.Live.LsfSignature.possession", "FlatSafeOwner.Live.lsf_configure_succeeds",
    "FlatSafeOwner.Live.lsf_edit_succeeds", "FlatSafeOwner.Live.lsf_reset_succeeds",
]
MEMBER = ("MemberExit", "MemberRelay", "MemberVote", "MemberView", "MemberVoid", "MemberMutation",
          "MemberReport")
MEMBER_RESULTS = [
    "exit_error", "delegated", "memberGas_funds", "relay", "succeedsVoting", "view_relay", "flag",
    "planHash", "era", "active", "retired", "rowAt_succeeds", "historyRoot_succeeds", "head",
    "profileOf", "editDigest", "resetDigest", "configureDigest", "retireDigest", "approvalDigest",
    "void_relay", "retire_succeeds", "catalog_succeeds", "update_succeeds", "recover_succeeds",
]
MIGRATION = (
    "MigrationState", "MigrationConfig", "MigrationRotate", "MigrationSurvivor", "MigrationHandover",
    "MigrationSequence", "MigrationRetired", "MigrationProxy", "MigrationExit",
    "MigrationReturned", "MigrationVoid", "MigrationMember", "MigrationContinue", "MigrationReport",
)
MIGRATION_RESULTS = [
    "Admitted.resume", "Admitted.active", "Admitted.keep", "Holds.resume", "Holds.current",
    "Holds.usable", "Holds.keep", "Change.execute", "enable", "retire", "Admitted.reusable",
    "Rotation.prepare", "manager_after", "SurvivorAfter.other", "SurvivorAfter.held", "rotate", "blocked",
    "again", "migrate", "migrate_original", "permanent",
    "MemberCall.reserve", "MemberCall.deliver", "MemberCall.enter", "sameStep", "helper_exit",
    "member_migrate", "member_original", "MemberCall.funded", "member_again",
]
TAGS = (
    "TagState", "TagInit", "TagConfig", "TagEdit", "TagReset", "TagRetire", "TagCoverage",
    "TagAdvance", "TagFuture", "TagRuntime", "RegistryState", "RegistryConfig", "RegistryEdit",
    "RegistryReset", "RegistryAll", "RegistryVote", "TagMember", "TagReport",
)
TAG_RESULTS = [
    "Init.tags_of_reads", "Init.tags", "Config.tags", "Edit.stored_tag", "Edit.tags", "Reset.tags_of_effect",
    "Reset.tags", "All.retire_tags", "Tags.transport", "Watched.initial", "All.retire_lookup",
    "Watched.post", "Watched.advance", "Future.initial", "Future.keep", "Future.post",
    "Reset.context_of_history", "Reach.initial", "Reach.advance",
    "profile_eq", "Registered.keep", "Config.registered", "All.retire_registered", "Edit.registered",
    "Registered.inspection", "Registered.environment", "Init.registered_at", "Reset.registered",
    "Registry.initial", "Registry.stable", "Registry.post", "Registry.binding", "Registry.interprets",
    "Registry.voter", "Reach.member",
]
MUTATORS = (
    "configure(uint128,(address,bytes32,address,bytes32,bytes32,bool),bool,(uint64,bytes),uint128)",
    "edit(uint128,uint128,(bytes32,bytes32,address,uint64,uint8,uint8),(uint64,bytes),bytes,uint128)",
    "reset(uint128,(uint64,uint128,bytes32,bytes32),(uint64,bytes),(uint64,bytes))",
    "retireGroup(uint128,uint64,(uint64,bytes),uint128)",
)


D6_SHA256 = "25e72eba69ce4215e9fd37779a6bb7626ab29d2ee2df7452ec86fbe3c61303a2"
D6 = (
    "D6Lift", "D6Input", "D6Verifier", "D6Decode", "D6Call", "D6Commit", "D6Encode",
    "D6Bounds", "D6Slice", "D6Reference", "D6Gate", "D6Read", "D6Dispatch",
    "D6Forward", "D6Root", "D6Bind", "D6Adapter", "D6Builtin", "SignD6", "D6Model", "D6Counted", "D6Report",
)
D6_RESULTS = [
    "D6Profile." + name for name in (
        "cert_check", "lifted", "canonical", "Canonical.split", "decoded", "yes", "dispatch",
        "bounds", "sliced", "decodeKey", "readKey", "rootChecked", "commit", "bind", "encode",
        "called", "forward", "verifier_of_answer", "verify_root", "accepted",
    )
] + [
    "FlatSafeOwner.adapter_d6_verify", "FlatSafeOwner.d6_leaf", "FlatSafeOwner.Sign.d6_accepts",
    "FlatSafeOwner.Sign.signed_d6", "FlatSafeOwner.Sign.signed_d6_pinned",
    "FlatSafeOwner.D6Valid.verify", "FlatSafeOwner.Sign.sound_d6", "FlatSafeOwner.Sign.counted_d6",
]

# Proof folders a developer run can name with `only`, each with its modules in the order of the full run.
# The guard (implementation/guard and its bundle) is not covered for this runtime and is not in the pipeline.
FOLDERS = {
    "retire": (*RETIRE, *PACKED, "AdapterLsf"),
    "operations": OPERATIONS, "edit": ("EditLogFrame", *EDIT), "signature": SIGNATURE,
    "configure": CONFIGURE, "reset": RESET, "refinement": REFINEMENT, "creation": CREATION, "d6": D6,
    "history": TRACE, "liveness": LIVE, "construction": BUILD, "views": VIEWS, "progress": PROGRESS,
    "votes": VOTES, "catalog": CATALOG, "generations": TAGS, "actions": ACTIONS,
    "reference": REFERENCE, "migration": MIGRATION, "adapters": ADAPTER_LIVE, "member": MEMBER,
}
LEAN_ARGS = ["-j2", "-s32768", "-DmaxRecDepth=4096", "-DmaxHeartbeats=3000000"]
IMPORT = re.compile(r"^import\s+(\S+)", re.M)
# Pinned statements: each checked result's type, printed by Lean and hashed, against a committed list.
STATEMENTS = HERE / "statements.json"
AXIOM_NAME = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[.*\])$", re.M)
# Generated certificates: a pin lists such a module as `@module` and hashes its source, which the
# pinned bytes and the lifter determine, instead of following its thousand definitions.
LEAVES = ("FlatV.Cert", "FlatV.AdapterCert", "FlatV.D6Cert", "Local.Cert", "LsfV.Cert", "WotsD6.Cert")
PIN_KINDS = ("statement", "type", "uses", "definition")
STATEMENT_COMMAND = r"""import Lean

/-! Statement pins, printed for the check script to hash.

`#pin [M₁, M₂] c₁ c₂ …` prints, for each result `cᵢ`, tab-separated lines:
* `statement cᵢ <text>`: its type as Lean prints it (full names, proofs shown), for review;
* `type cᵢ <canonical>`: its type as a complete expression (below);
* `uses cᵢ <d₁> <d₂> …`: every project constant the result reaches, transitively, through
  the types and values of definitions, the types and constructors of inductive types and
  structures, and the types of constructors and recursors. Theorems are not followed: a
  proof's type is fixed where it is used. A constant of a leaf module `Mⱼ` (a generated
  certificate, fixed by the bytes it was generated from) is listed as `@Mⱼ` and not
  followed. A result that is not a theorem reaches its own value.

Then `definition d <module> <canonical>` once for each listed constant.

A project constant is one declared in a module of the project's own libraries (`projectRoots`).
Lean core, Mathlib, Jaune and the Blanc library (`externalRoots`) are pinned by the toolchain
and the lake manifests. A module of any other library stops the command with an error, so a new
library is classified before it is pinned.

The canonical form numbers the distinct subterms of a declaration and writes each once,
nothing elided: bound variables by index, sorts and constants with their universe levels,
applications, binders with their name, kind and type, let terms, literals and projections.
Metadata, which the kernel ignores, is skipped. -/

open Lean Elab Command Meta

namespace FlatPin

def projectRoots : List Name :=
  [`FlatV, `Local, `Flat, `Device, `OwnerEvm, `Owner, `OwnerV, `LsfEvm, `LsfV, `LeanSphincsF,
   `WotsEvm, `WotsD6, `Wots]

def externalRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `LeanExport, `Batteries, `Qq, `Aesop, `ProofWidgets, `ImportGraph,
   `LeanSearchClient, `Plausible, `Mathlib, `Cache, `Jaune, `JauneConsensus, `Examples,
   `UnionAxiomsFixture, `Blanc, `Aeneas, `Cli]

def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  let m ← env.header.moduleNames[idx.toNat]?
  if projectRoots.contains m.getRoot then some m else none

partial def level : Level → String
  | .zero => "0"
  | .succ l => s!"(+ {level l})"
  | .max a b => s!"(max {level a} {level b})"
  | .imax a b => s!"(imax {level a} {level b})"
  | .param n => s!"(p {n})"
  | .mvar _ => "(?)"

def binder : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "s" | .instImplicit => "c"

/-- Subterms are shared only when equal with binder names and kinds (`Expr.equal`). -/
structure Key where
  e : Expr

instance : BEq Key := ⟨fun a b => a.e.equal b.e⟩
instance : Hashable Key := ⟨fun a => a.e.hash⟩

abbrev Ser := StateM (Std.HashMap Key Nat × Array String)

partial def node (e : Expr) : Ser Nat := do
  if let .mdata _ b := e then return ← node b
  if let some i := (← get).1.get? ⟨e⟩ then return i
  let text ← match e with
    | .bvar i => pure s!"b {i}"
    | .fvar _ => pure "?f"
    | .mvar _ => pure "?m"
    | .sort l => pure s!"S {level l}"
    | .const n ls => pure s!"c {n.toString.quote} {ls.map level}"
    | .app f a => do pure s!"a {← node f} {← node a}"
    | .lam n t b bi => do pure s!"l {n.toString.quote} {binder bi} {← node t} {← node b}"
    | .forallE n t b bi => do pure s!"f {n.toString.quote} {binder bi} {← node t} {← node b}"
    | .letE n t v b nd => do pure s!"L {n.toString.quote} {nd} {← node t} {← node v} {← node b}"
    | .lit (.natVal n) => pure s!"n {n}"
    | .lit (.strVal s) => pure s!"s {s.quote}"
    | .mdata _ b => do pure s!"{← node b}"
    | .proj s i b => do pure s!"j {s.toString.quote} {i} {← node b}"
  modify fun (m, out) => (m.insert ⟨e⟩ out.size, out.push text)
  return (← get).2.size - 1

/-- The canonical form of the given expressions, numbered together. -/
def canonical (es : List Expr) : String :=
  let (ids, (_, out)) := (es.mapM node).run ({}, #[])
  String.intercalate "; " out.toList ++ s!" | {ids}"

def names (ns : List Name) : String := s!"{ns.map (·.toString.quote)}"

/-- The canonical form of a declaration. -/
def decl : ConstantInfo → String
  | .defnInfo d => s!"def {names d.levelParams} {repr d.safety} " ++ canonical [d.type, d.value]
  | .opaqueInfo d => s!"opaque {names d.levelParams} {d.isUnsafe} " ++ canonical [d.type, d.value]
  | .thmInfo d => s!"theorem {names d.levelParams} " ++ canonical [d.type]
  | .axiomInfo d => s!"axiom {names d.levelParams} {d.isUnsafe} " ++ canonical [d.type]
  | .inductInfo d => s!"inductive {names d.levelParams} {d.numParams} {d.numIndices} {names d.all} " ++
      s!"{names d.ctors} {d.numNested} {d.isRec} {d.isUnsafe} {d.isReflexive} " ++ canonical [d.type]
  | .ctorInfo d => s!"constructor {names d.levelParams} {d.induct.toString.quote} {d.cidx} {d.numParams} " ++
      s!"{d.numFields} {d.isUnsafe} " ++ canonical [d.type]
  | .recInfo d => s!"recursor {names d.levelParams} {names d.all} {d.numParams} {d.numIndices} " ++
      s!"{d.numMotives} {d.numMinors} {d.k} {d.isUnsafe} " ++ canonical [d.type]
  | .quotInfo d =>
    let kind := match d.kind with | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"
    s!"quot {names d.levelParams} {kind} " ++ canonical [d.type]

/-- The constants a declaration names directly. -/
def deps : ConstantInfo → Array Name
  | .defnInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .opaqueInfo d => d.type.getUsedConstants ++ d.value.getUsedConstants
  | .inductInfo d => d.type.getUsedConstants ++ d.ctors.toArray
  | .ctorInfo d => d.type.getUsedConstants.push d.induct
  | info => info.type.getUsedConstants

end FlatPin

open FlatPin in
elab "#pin " "[" leaves:ident,* "]" ids:ident* : command => do
  let env ← getEnv
  let leaves := leaves.getElems.map (·.getId)
  for m in env.header.moduleNames do
    unless projectRoots.contains m.getRoot || externalRoots.contains m.getRoot do
      throwError "#pin: module {m} is in neither the project's libraries nor the external ones"
  let mut all : NameSet := {}
  for id in ids do
    let name ← liftCoreM <| realizeGlobalConstNoOverload id
    let info ← getConstInfo name
    let text ← liftTermElabM <| withOptions (fun o => o
        |>.setBool `pp.fullNames true |>.setBool `pp.proofs true |>.setBool `pp.deepTerms true
        |>.set `pp.maxSteps (100000000 : Nat) |>.setBool `pp.oneline false) do
      return (← ppExpr info.type).pretty 1000000000
    logInfo m!"statement\t{name}\t{text.replace "\n" " "}"
    logInfo m!"type\t{name}\t{names info.levelParams} {canonical [info.type]}"
    -- The project constants the result reaches; leaf modules stop the walk.
    let mut seen : NameSet := {}
    let mut used : NameSet := {}
    let mut leafUsed : Array String := #[]
    let mut todo := (info.type.getUsedConstants.push name).toList
    repeat
      match todo with
      | [] => break
      | n :: rest =>
        todo := rest
        if seen.contains n then continue
        seen := seen.insert n
        let some m := moduleOf env n | continue
        let some c := env.find? n | continue
        if c matches .thmInfo _ then continue
        if leaves.contains m then
          unless leafUsed.contains s!"@{m}" do leafUsed := leafUsed.push s!"@{m}"
        else
          used := used.insert n
          todo := (deps c).toList ++ todo
    all := used.toList.foldl (·.insert ·) all
    let line := (used.toList.map toString).toArray ++ leafUsed |>.qsort (· < ·)
    logInfo m!"uses\t{name}{String.join (line.toList.map ("\t" ++ ·))}"
  for name in all.toList.toArray.qsort (·.toString < ·.toString) do
    if let some c := env.find? name then
      logInfo m!"definition\t{name}\t{(moduleOf env name).getD .anonymous}\t{decl c}"
"""


def generate_adapter(adapter, work, name="Adapter", namespace=ADAPTER_NAMESPACE, sha256=ADAPTER_SHA256):
    if hashlib.sha256(adapter).hexdigest() != sha256:
        raise SystemExit(f"{namespace} changed. Review the adapter proof before changing its pin.")
    src = work / "FlatV"
    target = work / name.lower()
    target.mkdir()
    image = target / "runtime.hex"
    image.write_text(adapter.hex() + "\n")
    check = src / f"{name}Check.lean"
    subprocess.run([
        sys.executable, "-I", "-B", BLANC / "scripts/lift/lift.py", "--blanc-root", BLANC,
        "--hex", image, "--sha256", sha256, "--namespace", namespace,
        "--cert-out", src / f"{name}Cert.lean", "--check-out", check, "--report-dir", target,
    ], cwd=target, check=True)
    check.write_text(check.read_text().replace(f"import {namespace}.Cert", f"import FlatV.{name}Cert"))


def generate(runtime, adapter, work, d6):
    if hashlib.sha256(runtime).hexdigest() != SHA256:
        raise SystemExit("FlatSafeOwner runtime changed. Review the proof target before changing its pin.")
    src = work / "FlatV"
    src.mkdir()
    image = work / "runtime.hex"
    image.write_text(runtime.hex() + "\n")
    subprocess.run([
        sys.executable, "-I", "-B", BLANC / "scripts/lift/lift.py", "--blanc-root", BLANC,
        "--hex", image, "--sha256", SHA256, "--namespace", NAMESPACE,
        "--cert-out", src / "Cert.lean", "--check-out", src / "Check.lean",
        "--report-dir", work, "--check-ranges", str(RANGES), "--check-fuse-jumps",
        "--check-parts", str(PARTS),
    ], cwd=work, check=True)
    # Keep generated modules out of the dependency checkout. The regular
    # owner-evm build does not need Blanc's optional range checker.
    for path in src.glob("Check*.lean"):
        text = path.read_text().replace(f"import {NAMESPACE}.", "import FlatV.")
        path.write_text(text.replace("import Blanc.Lift.CheckRange\n", "import FlatV.Range\n"))
    shutil.copyfile(BLANC / "Blanc/Lift/CheckRange.lean", src / "Range.lean")
    shutil.copyfile(BLANC / "Blanc/ExecutionErrorKeep.lean", src / "MigrationKeep.lean")
    shutil.copyfile(FLAT / "proxy/Forward.lean", src / "Forward.lean")
    shutil.copyfile(BLANC / "Blanc/Lift/FrameSkip.lean", src / "FrameSkip.lean")
    shutil.copyfile(FLAT / "storage/Layout.lean", src / "Layout.lean")
    # All four mutations use the same checked set of non-emitting calls.
    shutil.copyfile(BLANC / "Blanc/Lift/LogSilent.lean", src / "LogSilent.lean")
    for folder, modules in FOLDERS.items():
        if folder != "retire":
            for name in modules:
                shutil.copyfile(HERE / folder / f"{name}.lean", src / f"{name}.lean")
    generate_adapter(adapter, work)
    generate_adapter(d6, work, "D6", "Blanc.Lift.D6Profile", D6_SHA256)
    for name in FOLDERS["retire"]:
        shutil.copyfile(HERE / "retire" / f"{name}.lean", src / f"{name}.lean")
    for name in ("Calls", "Execution", "Lift", "Dispatch"):
        shutil.copyfile(HERE / f"{name}.lean", src / f"{name}.lean")
    (src / "StatementCommand.lean").write_text(STATEMENT_COMMAND)


class Compiler:
    """Compile work-directory modules once per run, each after its work-directory imports.

    With `cache`, a module whose key (its bytes, the Lean arguments and the keys of its
    imports) matches the last successful compile keeps its .olean and recorded output."""

    def __init__(self, work, env, cache):
        self.work, self.env, self.cache = work, env, cache
        self.lean = shutil.which("lean") or Path.home() / ".elan/bin/lean"
        self.paths = [Path(p) for p in env["LEAN_PATH"].split(os.pathsep) if p and Path(p) != work]
        self.outputs, self.keys, self.external = {}, {}, {}
        self.compiled = self.reused = 0

    def source(self, module):
        package, name = module.split(".", 1)
        return self.work / package / f"{name}.lean"

    def local(self, module):
        return module.split(".", 1)[0] in ("FlatV", "Local") and self.source(module).exists()

    def imports(self, module):
        return IMPORT.findall(self.source(module).read_text())

    def external_key(self, module):
        if module not in self.external:
            rel = Path(*module.split("."))
            digest = hashlib.sha256(module.encode())
            for root in self.paths:
                olean = root / rel.with_suffix(".olean")
                if olean.exists():
                    digest.update(olean.read_bytes())
                    trace = root / rel.with_suffix(".trace")
                    if trace.exists():
                        digest.update(json.loads(trace.read_text()).get("depHash", "").encode())
                    break
            else:
                digest.update(b"missing")
            self.external[module] = digest.hexdigest()
        return self.external[module]

    def key(self, module):
        if module not in self.keys:
            digest = hashlib.sha256(json.dumps([str(self.lean), LEAN_ARGS, self.env.get("ELAN_TOOLCHAIN")]).encode())
            digest.update(self.source(module).read_bytes())
            for name in self.imports(module):
                digest.update(name.encode())
                digest.update((self.key(name) if self.local(name) else self.external_key(name)).encode())
            self.keys[module] = digest.hexdigest()
        return self.keys[module]

    def compile(self, module):
        """Compile one module whose work-directory imports are compiled. Return Lean's output."""
        if module in self.outputs:
            return self.outputs[module]
        package, name = module.split(".", 1)
        stamp = self.work / ".cache" / f"{module}.key"
        saved = self.work / ".cache" / f"{module}.out"
        olean = self.work / package / f"{name}.olean"
        if self.cache and stamp.exists() and saved.exists() and olean.exists() and \
                stamp.read_text() == self.key(module):
            print(f"Unchanged {module}", flush=True)
            self.reused += 1
            self.outputs[module] = saved.read_text()
            return self.outputs[module]
        print(f"Checking {module}", flush=True)
        if self.cache:
            stamp.unlink(missing_ok=True)
        args = [self.lean, *LEAN_ARGS, "-o", f"{package}/{name}.olean", f"{package}/{name}.lean"]
        result = subprocess.run(args, cwd=self.work, env=self.env, text=True, stdout=subprocess.PIPE)
        if result.returncode:
            raise SystemExit(result.stdout or f"Lean failed for {name} ({result.returncode})")
        if self.cache:
            stamp.parent.mkdir(exist_ok=True)
            saved.write_text(result.stdout)
            stamp.write_text(self.key(module))
        self.compiled += 1
        self.outputs[module] = result.stdout
        return result.stdout

    def ensure(self, module, done=()):
        """Compile a module after its work-directory imports, depth first."""
        if module in self.outputs:
            return self.outputs[module]
        if module in done:
            raise SystemExit(f"Import cycle through {module}")
        if not self.source(module).exists():
            raise SystemExit(f"{module} is not in the work directory (needed by {done[-1] if done else 'the pipeline'}).")
        for name in self.imports(module):
            if self.local(name):
                self.ensure(name, (*done, module))
        return self.compile(module)

    def ensure_all(self, modules, jobs):
        """Compile modules in order. Consecutive certificate parts share their imports and run
        side by side, at most `jobs` at once: a range covers at most RANGES tree nodes, which
        bounds peak RAM on CI runners."""
        outputs, i = {}, 0
        while i < len(modules):
            j = i
            while j < len(modules) and re.fullmatch(r"FlatV\.CheckPart\d+", modules[j]):
                j += 1
            if j - i > 1:
                for part in modules[i:j]:
                    for name in self.imports(part):
                        if self.local(name):
                            self.ensure(name)
                with ThreadPoolExecutor(max_workers=jobs) as pool:
                    outputs.update(zip(modules[i:j], pool.map(self.compile, modules[i:j])))
                i = j
            else:
                outputs[modules[i]] = self.ensure(modules[i])
                i += 1
        return outputs


def flat(names):
    return [name if name.startswith("Local.") else "FlatV." + name for name in names]


def steps(member_modules):
    """The full run in order: (folder, prerequisites, modules, check). A check receives the
    concatenated output of its modules and the run context."""
    parts = [f"CheckPart{i}" for i in range(PARTS)]
    return [
        ("base", ("Cert", "Forward", "Calls", "Execution", "Range", "CheckTries", *parts, "Check"), ("Lift",),
         check_lift),
        ("base", (), ("Dispatch",), lambda out, ctx: verify_dispatch(out, ctx.selectors, ctx.check_axioms)),
        ("retire", ("FrameSkip", "Layout", "LogSilent"), RETIRE,
         lambda out, ctx: verify_retire(out, ctx.methods, ctx.check_axioms)),
        ("retire", ("AdapterCert", "AdapterCheck"), PACKED, check_packed),
        ("retire", (), ("AdapterLsf",), check_lsf),
        ("operations", (), OPERATIONS, lambda out, ctx: verify_operations(out, ctx.methods, ctx.check_axioms)),
        ("edit", (), EDIT, lambda out, ctx: verify_edit(out, ctx.methods, ctx.check_axioms)),
        ("signature", (), SIGNATURE, lambda out, ctx: verify_signature(out, ctx.methods, ctx.check_axioms)),
        ("configure", (), CONFIGURE, lambda out, ctx: verify_configure(out, ctx.methods, ctx.check_axioms)),
        ("reset", (), RESET, lambda out, ctx: verify_reset(out, ctx.methods, ctx.check_axioms)),
        ("refinement", (), REFINEMENT, lambda out, ctx: verify_refinement(out, ctx.check_axioms)),
        ("d6", (), ("D6Cert", "D6Check", *D6), check_d6),
        ("creation", tuple("Local." + name for name in member_modules), CREATION,
         lambda out, ctx: verify_creation(out, ctx.check_axioms)),
        ("history", (), TRACE, report(verify_history, len(HISTORY_RESULTS) + len(TRACE_RESULTS),
                                      "signed history results")),
        ("liveness", (), LIVE, report(verify_live, len(LIVE_RESULTS), "forward execution results")),
        ("construction", (), BUILD, report(verify_build, len(BUILD_RESULTS), "constructor execution results")),
        ("progress", (), PROGRESS, report(verify_progress, len(PROGRESS_RESULTS), "retirement execution results")),
        ("votes", (), VOTES, report(verify_votes, len(VOTE_RESULTS), "signature execution results")),
        ("catalog", (), CATALOG, report(verify_catalog, len(CATALOG_RESULTS), "configuration execution results")),
        ("generations", (), TAGS, report(verify_tags, len(TAG_RESULTS), "generation and storage results")),
        ("actions", (), ACTIONS, report(verify_actions, len(ACTIONS_RESULTS), "edit and reset execution results")),
        ("views", (), VIEWS, check_views),
        ("reference", (), REFERENCE, report(verify_reference, len(REFERENCE_RESULTS),
                                            "reference verifier results")),
        ("migration", ("MigrationKeep",), MIGRATION, report(verify_migration, len(MIGRATION_RESULTS),
                                                            "single-manager migration results")),
        ("adapters", (), ADAPTER_LIVE, check_adapters),
        ("member", (), MEMBER, report(verify_member, len(MEMBER_RESULTS), "member-entry results")),
        ("creation", (), ("Fixture",), check_fixture),
    ]


def report(check, count, what):
    def run(out, ctx):
        check(out, ctx.check_axioms)
        print(f"Checked {count} {what}.")
    return run


def check_lift(output, ctx):
    extra = ctx.check_axioms(output, NAMESPACE, RESULTS)
    if extra:
        raise SystemExit(f"Unexpected Lean output: {extra[:3]}")
    if (ctx.work / "implementation.bin").read_bytes() != ctx.runtime:
        raise SystemExit("The Lean implementation image differs from the deployed implementation.")
    print(f"Checked {len(RESULTS)} FlatSafeOwner lift results. All {len(ctx.runtime)} bytes match.")


def check_packed(output, ctx):
    if ctx.check_axioms(output, ADAPTER_NAMESPACE, PACKED_RESULTS):
        raise SystemExit("Unexpected output in the adapter proof.")
    if (ctx.work / "adapter.bin").read_bytes() != ctx.adapter:
        raise SystemExit("The proved adapter differs from the deployed adapter.")


def check_lsf(output, ctx):
    if ctx.check_axioms(output, NAMESPACE, LSF_RESULTS):
        raise SystemExit("Unexpected output in the leanSphincs-f proof.")
    print(f"Checked {len(RETIRE_RESULTS)} retirement and helper results. "
          f"Checked {len(PACKED_RESULTS) + len(LSF_RESULTS)} adapter and verifier results. "
          f"All {len(ctx.adapter)} adapter bytes match.")


def check_d6(output, ctx):
    verify_d6(output, ctx.check_axioms, (ctx.work / "d6.bin").read_bytes(), ctx.d6)
    print(f"Checked {len(D6_RESULTS)} D6 proofs. All {len(ctx.d6)} adapter bytes match.")


def check_views(output, ctx):
    verify_views(output, ctx.methods, ctx.check_axioms)
    print(f"Checked {len(VIEW_RESULTS)} getter results and the member relay.")


def check_adapters(output, ctx):
    extra = ctx.check_axioms(output, "Blanc.Lift", ADAPTER_LIVE_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected adapter execution output: {extra[:3]}")
    print(f"Checked {len(ADAPTER_LIVE_RESULTS)} verifier and adapter execution results.")


def check_fixture(output, ctx):
    if (ctx.work / "creation.bin").read_bytes() != ctx.fixture:
        raise SystemExit("The certified creation image differs from the deployment fixture.")
    print(f"Checked {len(CREATION_RESULTS)} creation results and {len(ctx.fixture)} fixture bytes.")


def sha256(text):
    return hashlib.sha256(text.encode()).hexdigest()


def leaf_hash(compiler, module):
    """SHA-256 of a generated certificate's source: in the work directory or a verifier package."""
    rel = Path(*module.split(".")).with_suffix(".lean")
    for root in (compiler.work, FLAT.parent / "lsf-evm", FLAT.parent / "wots-evm"):
        if (root / rel).exists():
            return hashlib.sha256((root / rel).read_bytes()).hexdigest()
    raise SystemExit(f"No source for the generated certificate {module}.")


def print_statements(compiler, outputs, jobs):
    """For each module that printed axioms, compile FlatV.StatementsOf<module>, which imports only
    that module and pins each result it reported (`#pin`, in STATEMENT_COMMAND). One module per
    report keeps the imports exactly those that already compiled together.

    Return ({result: {"statement", "type", "uses"}}, {definition: {"module", "hash"}}): the readable
    statement, the SHA-256 of the canonical type, the project definitions the result reaches, and
    the SHA-256 of each definition's canonical form (of the source, for a generated certificate)."""
    pins = {}
    for module, text in outputs:
        names = AXIOM_NAME.findall(text)
        if not names:
            continue
        pin = "FlatV.StatementsOf" + re.sub(r"[^A-Za-z0-9]", "", module.removeprefix("FlatV."))
        source = f"import FlatV.StatementCommand\nimport {module}\n\n#pin [{', '.join(LEAVES)}]\n" + \
            "".join(f"  {name}\n" for name in names)
        path = compiler.source(pin)
        if not path.exists() or path.read_text() != source:
            path.write_text(source)
        pins[pin] = names
    if not pins:
        return {}, {}
    compiler.ensure("FlatV.StatementCommand")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        printed = dict(zip(pins, pool.map(compiler.compile, pins)))
    results, definitions = {}, {}
    for pin, names in pins.items():
        here = {}
        for line in printed[pin].splitlines():
            kind, _, rest = line.partition("\t")
            name, _, rest = rest.partition("\t")
            if kind not in PIN_KINDS or not name:
                raise SystemExit(f"Unexpected output from {pin}: {line[:200]}")
            if kind == "definition":
                module, _, canonical = rest.partition("\t")
                entry = {"module": module, "hash": sha256(canonical)}
                if definitions.setdefault(name, entry) != entry:
                    raise SystemExit(f"{pin} printed {name} differently from an earlier pin module.")
            else:
                here.setdefault(name, {})[kind] = rest
        if sorted(here) != sorted(set(names)):
            raise SystemExit(f"{pin} printed pins for {len(here)} of {len(set(names))} results.")
        for name, item in here.items():
            if sorted(item) != ["statement", "type", "uses"]:
                raise SystemExit(f"{pin} printed an incomplete pin for {name}.")
        for name, item in here.items():
            uses = tuple(sorted(item["uses"].split("\t"))) if item["uses"] else ()
            for leaf in (use for use in uses if use.startswith("@")):
                definitions.setdefault(leaf, {"module": leaf[1:], "hash": leaf_hash(compiler, leaf[1:])})
            results[name] = {"statement": " ".join(item["statement"].split()), "type": sha256(item["type"]),
                             "uses": uses}
    return results, definitions


def compare_statements(work, results, definitions, full, write, toolchain):
    """Compare the pins with statements.json. A result fails when its canonical type changed or when
    a project definition it reaches changed, was added or was dropped. A full run also requires
    every pinned result to be printed. `write` records the printed pins."""
    def pin(item):
        return {"type": item["type"],
                "uses": sha256("".join(f"{use} {definitions[use]['hash']}\n" for use in item["uses"]))}
    pins = {name: pin(item) for name, item in results.items()}
    used = {use for item in results.values() for use in item["uses"]}
    with (work / "statements.txt").open("w") as out:
        out.write("# Results: the statement, then the project definitions it reaches.\n")
        for name in sorted(results):
            out.write(f"{name}\t{results[name]['statement']}\n  uses: {' '.join(results[name]['uses'])}\n")
        out.write("\n# Definitions: name, module, SHA-256 of the canonical form.\n")
        out.write("".join(f"{use}\t{definitions[use]['module']}\t{definitions[use]['hash']}\n"
                          for use in sorted(used)))
    manifest = json.loads(STATEMENTS.read_text()) if STATEMENTS.exists() else None
    if write:
        keep = not full and manifest is not None
        pinned = dict(manifest["results"]) if keep else {}
        known = dict(manifest["definitions"]) if keep else {}
        pinned.update(pins)
        known.update({use: definitions[use]["hash"] for use in used})
        STATEMENTS.write_text(json.dumps({
            "about": "For each checked result: the SHA-256 of its type in canonical form (every argument, universe "
                     "and coercion explicit) and of the hashes of the project definitions it reaches; for each "
                     "definition, the SHA-256 of its canonical form, or of the source of a generated certificate "
                     "(#pin in verify.py). Regenerate with check-proxy.py --implementation --write-statements after "
                     "reviewing every change.",
            "toolchain": toolchain, "results": dict(sorted(pinned.items())),
            "definitions": dict(sorted(known.items()))}, indent=1) + "\n")
        print(f"Wrote {len(pinned)} pinned results and {len(known)} definitions to {STATEMENTS}.")
        return
    if manifest is None:
        if full:
            raise SystemExit(f"{STATEMENTS.name} is missing. Review the statements in {work / 'statements.txt'} "
                             "and write it with --write-statements.")
        print(f"{STATEMENTS.name} is missing: {len(pins)} results pinned, none compared.")
        return
    if manifest.get("toolchain") != toolchain:
        raise SystemExit(f"Statements were pinned under {manifest.get('toolchain')}, this run uses {toolchain}. "
                         "Review the printed statements and regenerate with --write-statements.")
    pinned, known = manifest["results"], manifest["definitions"]
    unpinned = sorted(name for name in pins if name not in pinned)
    retyped = sorted(name for name in pins if name in pinned and pinned[name]["type"] != pins[name]["type"])
    reached = sorted(name for name in pins if name in pinned and name not in retyped and
                     pinned[name]["uses"] != pins[name]["uses"])
    absent = sorted(set(pinned) - set(pins)) if full else []
    changed = sorted(use for use in used if known.get(use) != definitions[use]["hash"])
    for use in changed:
        users = sum(use in results[name]["uses"] for name in reached)
        print(f"{'Changed' if use in known else 'New'} definition: {use} ({definitions[use]['module']}), "
              f"reached by {users} results below")
    for label, names in (("Changed statement", retyped), ("Changed definitions reached by", reached),
                         ("Result without a pin", unpinned), ("Pinned result not checked", absent)):
        shown = names if label != "Changed definitions reached by" else names[:20]
        for name in shown:
            print(f"{label}: {name}")
            if name in results and label != "Changed definitions reached by":
                print(f"  now: {results[name]['statement']}")
        if len(shown) < len(names):
            print(f"{label}: {len(names) - len(shown)} more (statements.txt lists what each result reaches)")
    if retyped or reached or unpinned or absent:
        raise SystemExit(f"{len(retyped) + len(reached) + len(unpinned) + len(absent)} results differ from "
                         f"{STATEMENTS.name}. If every change is intended, regenerate with --write-statements.")
    print(f"Checked {len(pins)} results and the {len(used)} project definitions they reach against {STATEMENTS.name}.")


def check_files(work, runtime, adapter, methods, env, check_axioms, fixture, d6, *, only=None, cache=False,
                jobs=2, member_modules=(), write_statements=False):
    """Compile and check every step of the full run, or with `only` the base and the named folders."""
    compiler = Compiler(work, env, cache)

    class Context:
        pass
    ctx = Context()
    ctx.work, ctx.runtime, ctx.adapter, ctx.methods, ctx.check_axioms = work, runtime, adapter, methods, check_axioms
    ctx.fixture, ctx.d6 = fixture, d6
    ctx.selectors = sorted(int(s, 16) for s in methods.values())
    selected = [step for step in steps(member_modules) if only is None or step[0] in ("base", *only)]
    statements, definitions = {}, {}
    for folder, prerequisites, modules, check in selected:
        compiler.ensure_all(flat(prerequisites), jobs)
        outputs = compiler.ensure_all(flat(modules), jobs)
        output = "".join(outputs[name] for name in flat(modules))
        check(output, ctx)
        # The proxy results print their axioms in Forward, a prerequisite of the lift step.
        printed = [(m, compiler.outputs[m]) for m in ("FlatV.Forward",) if "Lift" in modules]
        found, reached = print_statements(compiler, [*printed, *outputs.items()], jobs)
        statements.update(found)
        for name, entry in reached.items():
            if definitions.setdefault(name, entry) != entry:
                raise SystemExit(f"Two pin modules printed {name} differently.")
    compare_statements(work, statements, definitions, only is None, write_statements, env.get("ELAN_TOOLCHAIN"))
    if only is None:
        print(f"Checked {len(EDIT_RESULTS)} edit, {len(SIGNATURE_RESULTS)} signature, "
              f"{len(CONFIGURE_RESULTS)} configuration and {len(RESET_RESULTS)} reset results. "
              f"Checked {len(RESULTS)} FlatSafeOwner lift results and {len(ctx.selectors)} selectors. "
              f"All {len(runtime)} bytes match. "
              f"Checked {len(RETIRE_RESULTS)} retirement and helper results and {len(OPERATION_RESULTS)} path results. "
              f"Checked {len(PACKED_RESULTS) + len(LSF_RESULTS)} adapter and verifier results. "
              f"All {len(adapter)} adapter bytes match. "
              f"Checked {len(REFINEMENT_RESULTS)} conditional refinement results.")
    else:
        print(f"Checked the base and {', '.join(only) or 'no folders'}: "
              f"{compiler.compiled} modules compiled, {compiler.reused} unchanged.")
    return compiler


def verify_retire(output, methods, check_axioms):
    lines = check_axioms(output, NAMESPACE, RETIRE_RESULTS)
    signature = MUTATORS[3]
    if signature not in methods or lines != [str(int(methods[signature], 16))]:
        raise SystemExit("The proved retirement selector differs from the compiled method.")


def verify_operations(output, methods, check_axioms):
    lines = check_axioms(output, NAMESPACE, OPERATION_RESULTS)
    if not all(name in methods for name in MUTATORS) or json.loads(" ".join(lines)) != [
            int(methods[name], 16) for name in MUTATORS]:
        raise SystemExit("The proved mutating selectors differ from the compiled methods.")


def verify_edit(output, methods, check_axioms):
    lines = check_axioms(output, NAMESPACE, EDIT_RESULTS)
    if MUTATORS[1] not in methods or lines != [str(int(methods[MUTATORS[1]], 16))]:
        raise SystemExit("The proved edit selector differs from the compiled method.")


def verify_configure(output, methods, check_axioms):
    lines = check_axioms(output, NAMESPACE, CONFIGURE_RESULTS)
    if MUTATORS[0] not in methods or lines != [str(int(methods[MUTATORS[0]], 16))]:
        raise SystemExit("The proved configuration selector differs from the compiled method.")


def verify_reset(output, methods, check_axioms):
    lines = check_axioms(output, NAMESPACE, RESET_RESULTS)
    if MUTATORS[2] not in methods or lines != [str(int(methods[MUTATORS[2]], 16))]:
        raise SystemExit("The proved reset selector differs from the compiled method.")


def verify_d6(output, check_axioms, image, deployed):
    extra = check_axioms(output, "Blanc.Lift", D6_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected D6 output: {extra[:3]}")
    if image != deployed:
        raise SystemExit("The proved D6 adapter differs from the deployed adapter.")


def verify_live(output, check_axioms):
    extra = check_axioms(output, "Blanc.Lift", LIVE_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected forward execution output: {extra[:3]}")


def verify_build(output, check_axioms):
    extra = check_axioms(output, "Blanc.Lift.Init.Member", BUILD_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected constructor execution output: {extra[:3]}")


def verify_views(output, methods, check_axioms):
    rest = check_axioms(output, "FlatProxy", ["delegated"])
    lines = check_axioms("\n".join(rest), NAMESPACE + ".Views", VIEW_RESULTS)
    # Every method except the four mutations and two signature methods must
    # occur exactly once in the getter proof inventory.
    expected = set(methods).difference(MUTATORS, SIGNATURE_METHODS)
    if sorted(expected) != sorted(VIEW_METHODS):
        raise SystemExit("Getter proof inventory differs from the compiled ABI.")
    if json.loads(" ".join(lines)) != [
            int(methods[name], 16) for name in VIEW_METHODS]:
        raise SystemExit("The proved getter selectors differ from the compiled methods.")


def verify_progress(output, check_axioms):
    extra = check_axioms(output, NAMESPACE + ".Live", PROGRESS_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected retirement execution output: {extra[:3]}")


def verify_votes(output, check_axioms):
    extra = check_axioms(output, NAMESPACE + ".Live.Vote", VOTE_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected signature execution output: {extra[:3]}")


def verify_catalog(output, check_axioms):
    extra = check_axioms(output, NAMESPACE + ".Live.Catalog", CATALOG_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected configuration execution output: {extra[:3]}")


def verify_actions(output, check_axioms):
    extra = check_axioms(output, NAMESPACE, ACTIONS_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected edit and reset execution output: {extra[:3]}")


def verify_reference(output, check_axioms):
    extra = check_axioms(output, NAMESPACE, REFERENCE_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected reference verifier output: {extra[:3]}")


def verify_migration(output, check_axioms):
    extra = check_axioms(output, NAMESPACE + ".Live.Migration", MIGRATION_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected migration output: {extra[:3]}")


def verify_member(output, check_axioms):
    extra = check_axioms(output, NAMESPACE + ".Live.Member", MEMBER_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected member-entry output: {extra[:3]}")


def verify_tags(output, check_axioms):
    extra = check_axioms(output, NAMESPACE, TAG_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected generation output: {extra[:3]}")


def verify_history(output, check_axioms):
    rest = check_axioms(output, "Flat.Agile.Provenance", HISTORY_RESULTS)
    extra = check_axioms("\n".join(rest), NAMESPACE, TRACE_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected signed history output: {extra[:3]}")


def verify_creation(output, check_axioms):
    extra = check_axioms(output, "Blanc.Lift", CREATION_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected creation output: {extra[:3]}")


def verify_refinement(output, check_axioms):
    extra = check_axioms(output, NAMESPACE, REFINEMENT_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected refinement output: {extra[:3]}")


def verify_signature(output, methods, check_axioms):
    lines = check_axioms(output, NAMESPACE, SIGNATURE_RESULTS)
    if not all(name in methods for name in SIGNATURE_METHODS) or json.loads(" ".join(lines)) != [
            int(methods[name], 16) for name in SIGNATURE_METHODS]:
        raise SystemExit("The proved signature selectors differ from the compiled methods.")


def verify_dispatch(output, selectors, check_axioms):
    lines = check_axioms(output, NAMESPACE, ["selector_cases"])
    if json.loads(" ".join(lines)) != selectors:
        raise SystemExit("The proved selector list differs from the compiled interface.")
    print(f"Checked {len(selectors)} selectors.")


def needs_member(work, only):
    """Whether the named folders reach the generated creation modules."""
    if only is None or "creation" in only:
        return True
    names = [name for folder in only for name in flat(FOLDERS[folder])]
    seen = set()
    while names:
        name = names.pop()
        if name.startswith("Local.") or name == "FlatV.Fixture":
            return True
        path = work / "FlatV" / f"{name.split('.', 1)[1]}.lean"
        if name in seen or not name.startswith("FlatV.") or not path.exists():
            continue
        seen.add(name)
        names.extend(IMPORT.findall(path.read_text()))
    return False


def sync(stage, work, member_generated):
    """Copy the fresh generation into the work directory. Files with the same bytes keep their
    compiled modules; modules the generation no longer produces are removed with their output.
    A run that does not generate the creation modules leaves them as they are."""
    fresh = {path.relative_to(stage) for path in stage.rglob("*") if path.is_file()}
    for rel in sorted(fresh):
        target = work / rel
        if not target.exists() or target.read_bytes() != (stage / rel).read_bytes():
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(stage / rel, target)
    for package in ("FlatV", "Local"):
        for path in (work / package).glob("*.lean") if (work / package).exists() else ():
            module = f"{package}.{path.stem}"
            kept = (not member_generated and (package == "Local" or module == "FlatV.Fixture")) or \
                path.stem.startswith("StatementsOf")
            if path.relative_to(work) not in fresh and not kept:
                for stale in (path, path.with_suffix(".olean"), work / ".cache" / f"{module}.key",
                              work / ".cache" / f"{module}.out"):
                    stale.unlink(missing_ok=True)


def model_modules():
    """Every model module (`Flat.*`) that a checked proof module imports. lake builds each one in
    place before any proof module reads it, so a changed or new model file is never read stale."""
    sources = [FLAT / "proxy/Forward.lean", FLAT / "storage/Layout.lean",
               *(HERE / f"{name}.lean" for name in ("Calls", "Execution", "Lift", "Dispatch")),
               *(HERE / folder / f"{name}.lean" for folder, names in FOLDERS.items() for name in names)]
    found = {name for path in sources for name in IMPORT.findall(path.read_text()) if name.startswith("Flat.")}
    if not found:
        raise SystemExit("No model imports found. Check the proof module list.")
    return sorted(found)


def verify(runtime, adapter, methods, check_axioms, creation, init_pin, material, d6, *, work=None, only=None,
           jobs=2, write_statements=False):
    """The default run uses a fresh temporary directory and checks every folder. `work` keeps a
    persistent directory and reuses unchanged modules; `only` names the folders to check."""
    if only is not None:
        unknown = sorted(set(only) - set(FOLDERS))
        if unknown:
            raise SystemExit(f"Unknown proof folders {unknown}. Choose from {sorted(FOLDERS)}.")
    prepare_blanc()
    lake = shutil.which("lake") or Path.home() / ".elan/bin/lake"
    subprocess.run([lake, "build", *model_modules()], cwd=FLAT, check=True)
    deps = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=OWNER, text=True).strip()
    with tempfile.TemporaryDirectory() as tmp:
        if work is None:
            root = Path(tmp)
            stage = root
        else:
            root = Path(work).resolve()
            root.mkdir(parents=True, exist_ok=True)
            stage = Path(tmp) / "stage"
            stage.mkdir()
        generate(runtime, adapter, stage, d6)
        member_modules = ()
        if needs_member(stage, only):
            member.generate(stage, BLANC, creation, runtime, init_pin)
            member.fixture(stage, init_pin, material)
            member_modules = member.MODULES
        if work is not None:
            sync(stage, root, bool(member_modules))
        # The EVM helper library supplies call semantics. Each verifier supplies its own proof.
        projects = [FLAT, FLAT.parent / "lsf-evm", FLAT.parent / "wots-evm"]
        paths = os.pathsep.join([str(root), deps, *(str(p / ".lake/build/lib/lean") for p in projects)])
        env = dict(os.environ, LEAN_PATH=paths, ELAN_TOOLCHAIN=(OWNER / "lean-toolchain").read_text().strip())
        check_files(root, runtime, adapter, methods, env, check_axioms, init_pin + material, d6,
                    only=only, cache=work is not None, jobs=jobs, member_modules=member_modules,
                    write_statements=write_statements)
