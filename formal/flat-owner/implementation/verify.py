"""Generate Blanc certificates for the deployed owner and its leanSphincs-f and D6 adapters.

The untrusted producer is pinned by owner-evm. Rebuild all of its output
in a fresh directory, with no imported FlatV artifacts from previous runs.
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from .creation import generate as member

HERE = Path(__file__).resolve().parent
FLAT = HERE.parent
OWNER = FLAT.parent / "owner-evm"
BLANC = OWNER / ".lake/packages/blanc"
NAMESPACE = "Blanc.Lift.FlatSafeOwner"
SHA256 = "9ed1f48705802474a6e2d91a2303afbc41c5b0b040d72d9a9c86350f745e5ed8"
RESULTS = ["code_size", "cert_execs_staticcall", "cert_check", "jumps_ok", "lifted", "member_run"]
ADAPTER_NAMESPACE = "Blanc.Lift.LeanSphincsProfile"
ADAPTER_SHA256 = "1721a744a77a98f6f2574114797c00424bcb9be51bf54dd545d6029cede5f61f"
PARTS = 3
RETIRE = ("RetireCalls", "RetireSlice", "RetireDecode", "RetireHash", "RowMemory", "RowLoad",
          "RowLookup", "ProfileMemory", "BoolReturn", "RetireGate", "RetireManager", "RetireAnswer", "RetireEncode",
          "AbiMemory", "DigestHash", "DigestMemory", "RetireFront", "RetireCheck", "RetireLoad",
          "RetireVerify", "RetireBody", "RetirePacking", "RetireStores", "RetireWrite", "Retire",
          "RetireRows", "RetireModel", "RetireAuthority", "RetireReceipt", "RowLaw", "DigestProof",
          "AbiSelector", "AbiWire", "AbiArgs", "AbiPayload", "VerifierKey", "VerifierProfile",
          "VerifierPayload", "Enrollment", "EnrollmentDecode", "EnrollmentKinds", "EnrollmentValid",
          "EnrollmentCredential", "PresenceInstructions", "PresenceCheck", "PresenceProfile",
          "PresenceEnvironment", "PresenceVerifier", "AdapterForward", "AdapterRun", "RetireBridge")
RETIRE_RESULTS = ["rowLookup", "presence_memory", "manager_check", "verifier_answer", "digest_bytes",
                  "verifier_binding", "retire_logged", "retire_checked", "retire_effect", "member_retire", "retire_live",
                  "retire_group", "other_group", "model_step", "preserve_lookup", "Retired.step",
                  "manager_pair", "invocation", "verifier_of_answer", "row_corresponds", "read_law",
                  "digest_law", "wire_bytes", "args_bytes", "payload_bytes", "invocation_key",
                  "invocation_profile", "invocation_encoding", "verifier_payload",
                  "enrollment_manager", "canonical_step", "canonical_reachable", "enrollment_valid_frame",
                  "ValidEnrollment.manager", "ValidEnrollment.credential_facts", "presence_check",
                  "observed_profile", "profile_law", "verifier_code", "verifier_direct",
                  "adapter_dependency", "adapter_packed", "forwards_of_run", "retire_bridge"]
PACKED = ("PackedDecode", "PackedInput", "PackedCall", "PackedProof")
PACKED_RESULTS = ["decoded", "packed_input", "called", "cert_check", "forwards"]
LSF_RESULTS = ["lsf_of_answer", "adapter_lsf_verify", "adapter_lsf_sound", "retirement_lsf"]
OPERATIONS = ("Routes", "Trail", "Select", "Guards")
OPERATION_RESULTS = ["Routes.operation_paths", "Routes.view_storage", "Routes.mutator_checks"]
EDIT = ("EditDefs", "EditCalls", "EditFront", "EditCopy", "EditPack", "EditFields",
        "EditEvents", "Registration", "EditDate", "EditMetadata",
        "EditKey", "EditLocate", "EditAllowed", "EditRows", "EditRotation", "EditIssue", "EditPermission",
        "EditDomain", "EditDigestHead", "EditDigestEncoding", "EditDigest", "EditChecks", "EditUpdate",
        "EditHeadEncoding", "EditAdvanceRead", "EditAdvanceWrite", "EditAdvance", "EditFact", "EditEnc",
        "EditRegister", "EditRelay", "EditResult", "EditLive", "EditSurvivor", "EditTransfer",
        "EditPossession", "EditDeleteGuard", "EditClear", "EditDelete", "EditReach",
        "EditAnswer", "EditAuthorization", "EditProof", "EditModel", "EditWire", "EditHistory",
        "EditStamp", "EditFrame", "EditTarget", "EditPermissionModel", "EditSurvivorModel", "EditEnvironment",
        "EditCandidate", "EditBridge", "EditOpening", "EditJournal", "EditMember", "EditLsf")
EDIT_RESULTS = ["Edit.eventLogs", "Edit.datedHash", "Edit.datedLogs", "Edit.installLogged", "Edit.registrationLogs",
                "Edit.edit_permission", "Edit.edit_path", "Edit.edit_live", "Edit.edit_survivor",
                "Edit.edit_install_trace", "Edit.edit_install_logs",
                "Edit.edit_delete_logs", "Edit.edit_delete", "Edit.delete_authority", "Edit.edit_head", "Edit.edit_other",
                "Edit.copy", "Edit.install",
                "Edit.edit_grant", "Edit.edit_proofs", "Edit.edit_install_facts", "Edit.edit_rotation_logs",
                "Edit.edit_credential", "Edit.edit_rotation", "Edit.edit_delegation",
                "Edit.member_edit", "Edit.edit_delete_blank_logs", "Edit.install_key_bytes", "Edit.edit_install_model_logs",
                "Edit.key_bytes", "Edit.Prior.digest_eq", "Edit.Prior.head_eq",
                "Edit.stamp_bind", "Edit.edit_permission_model", "Edit.issuer_reusable", "Edit.candidate_eq",
                "Edit.edit_survivor_model", "Edit.edit_rep", "Edit.edit_bridge", "Edit.edit_emitted",
                "Edit.replay_eq", "Edit.edit_replay_logs", "Edit.edit_opening", "Edit.edit_journal", "Edit.member_bridge",
                "Edit.grant_lsf", "Edit.possession_lsf", "Edit.sound_lsf"]
SIGNATURE = (
    "SignDefs", "SignAbi", "SignBody", "SignMagic", "SignFront", "SignHeader", "SignSlice",
    "SignSplit", "SignDomain", "SignDigest", "SignCheck", "SignReturn", "SignNonceRead",
    "SignNonceCall", "SignNonce", "SignVoteMemory", "SignEnvelope", "SignQuery", "SignPrior",
    "SignRights", "SignIndexArithmetic", "SignIndex", "SignStatement", "SignEncode",
    "SignApproval", "SignVerify", "SignResult", "SignProof", "SignLeaf", "SignLsf",
    "SignModel", "SignBridge", "SignMember", "SignReport",
)
SIGNATURE_RESULTS = [
    "Sign.selector_bind", "Sign.dispatch", "Sign.split", "Sign.digest", "Sign.nonceGuard",
    "Sign.envelope", "Sign.rights", "Sign.index", "Sign.index64", "Sign.approval", "Sign.verify",
    "Sign.signed_path", "Sign.signed", "Sign.tree_transaction", "Sign.signed_leaf", "Sign.leaf_unique",
    "Sign.prior", "Sign.digest_eq", "Sign.model_check", "Sign.counted", "Sign.signed_bridge",
    "Sign.member_bridge", "Sign.signed_lsf", "Sign.sound_lsf",
]
SIGNATURE_METHODS = ("isValidSignature(bytes32,bytes)", "isValidSignature(bytes,bytes)")
CONFIGURE = (
    "ConfigFront", "ConfigAnswer", "ConfigArgs", "ConfigGate", "ConfigDigest", "ConfigAuthorize",
    "ConfigProfile", "ConfigCopy", "ConfigHash", "ConfigBegin", "ConfigFinish", "ConfigRetire",
    "ConfigWrite", "ConfigEnableWrite", "ConfigEnableGuard", "ConfigStored", "ConfigPath",
    "ConfigProof", "ConfigModel", "ConfigManager", "ConfigFrame", "ConfigGrant", "ConfigSwitch",
    "ConfigStep", "ConfigBridge", "ConfigMember", "ConfigLsf", "ConfigReport",
)
CONFIGURE_RESULTS = [
    "Config.dispatch", "Config.copy", "Config.hash", "Config.gate", "Config.digest",
    "Config.approved", "Config.authorize", "Config.path", "Config.enableGuard", "Config.writeProfile",
    "Config.enableWrite", "Config.retire", "Config.configure_logged", "Config.configure", "Config.managers", "Config.admission",
    "Config.retirement", "Config.configure_lsf", "Config.preserve", "Config.grant",
    "Config.permittedSwitch", "Config.step", "Config.configure_bridge", "Config.member_logs", "Config.member_bridge",
]
RESET = (
    "ResetFront", "ResetGuard", "ResetIssuer", "ResetDigestEncoding", "ResetDigestDomain",
    "ResetDigestHead", "ResetDigest", "ResetVerify", "ResetCopy", "ResetRoot", "ResetRelease",
    "ResetAccept", "ResetPath", "ResetModel", "ResetSigner", "ResetStep", "ResetGrant",
    "ResetBeginHash", "ResetFacts", "ResetInstall", "ResetBegin", "ResetProof", "ResetEffectDefs",
    "ResetEffect", "ResetRepresentation", "ResetBridge", "ResetOpening", "ResetMember", "ResetLsf", "ResetReport",
)
RESET_RESULTS = [
    "Reset.bounded_step",
    "Reset.dispatch", "Reset.issuer", "Reset.guard", "Reset.digestEncoding", "Reset.digest",
    "Reset.prepare", "Reset.verify", "Reset.release", "Reset.accept", "Reset.path", "Reset.facts",
    "Reset.beginPlan", "Reset.install", "Reset.reset", "Reset.final_manager", "Reset.reset_lsf",
    "Reset.effect", "Reset.nextCodec_plan", "Reset.next_row", "Reset.heir_live",
    "Reset.preserve_reset", "Reset.signer", "Reset.checked", "Reset.manager_of_acceptance",
    "Reset.step", "Reset.grant", "Reset.reset_bridge", "Reset.reset_emitted",
    "Reset.reset_replay_logs", "Reset.reset_journal", "Reset.member_logs", "Reset.member_bridge",
]
REFINEMENT = (
    "AllCases", "AllRetire", "AllHeight", "AllResult", "AllMain", "AllMember",
    "AllInvariant", "AllEncoding", "AllReport",
)
REFINEMENT_RESULTS = [
    "All.cases_of_run", "All.retire_step", "All.Bounded.initial", "All.Bounded.configure",
    "All.Bounded.edit", "All.Bounded.reset", "All.Bounded.retire", "All.Bounded.voter",
    "All.refines", "All.member_refines", "All.initial", "All.invariant", "All.advance",
    "Encoding.compiled_eq", "Encoding.fits", "Encoding.digest_collision", "Encoding.cross_role",
]
CREATION = (
    "InitDeposit", "InitStorage", "InitCalls", "InitDecode", "InitArgs", "InitFront",
    "InitProfile", "InitFact", "InitPlan", "InitProfileWrite", "InitReturn", "InitStart",
    "InitPath", "InitRowEvents", "InitRowFields", "InitRowMetadata", "InitRowFull", "InitRowKey",
    "InitRow", "InitDomain", "InitHeadEncoding", "InitAdvanceRead", "InitAdvanceWrite",
    "InitAdvance", "InitRegister", "InitRelay", "InitBeginHash", "InitBeginRoot", "InitBegin",
    "InitHead", "InitComplete", "InitApply", "InitEnd", "InitProof", "InitOpening", "InitMember",
    "InitSettlement", "InitResult", "InstallClean", "InstallSettlement",
    "InitJournal", "InitJournalStep", "InitJournalMember", "InitReport",
)
CREATION_RESULTS = [
    "Init.Member.suffix_checked", "Init.Member.lifted", "Init.Member.member_init",
    "Init.Member.args_len", "Init.Member.creation_size", "Init.Member.window", "Init.Member.abi",
    "Init.Member.dispatch", "Init.Member.decode", "Init.Member.profile",
    "Init.Member.writeProfile", "Init.Member.bootstrapFact", "Init.Member.start",
    "Init.Member.beginPlan", "Init.Member.advanceFields", "Init.Member.register",
    "Init.Member.firstHead", "Init.Member.eventRoom", "Init.Member.installFields", "Init.Member.complete",
    "Init.Member.firstManager", "Init.Member.firstBook", "Init.Member.proxy_return",
    "Init.Member.path", "Init.Member.constructor_run", "Init.Member.constructor_frame",
    "Init.Member.install", "Init.Member.genesis_replay", "Init.Member.Installed.replay_logs",
    "Init.Member.Installed.journal", "Init.Member.deployed", "FlatSafeOwner.Init.empty_storage",
    "FlatSafeOwner.Init.deposit", "FlatSafeOwner.Init.settlement",
    "FlatSafeOwner.Init.bootstrap_reads", "FlatSafeOwner.Init.bootstrap",
    "FlatSafeOwner.Init.registered", "FlatSafeOwner.Init.interprets",
    "Init.Member.raw_clean", "Init.Member.installs", "Init.Member.creation_iff",
    "FlatSafeOwner.Journal.initial", "FlatSafeOwner.Journal.Invariant.frame",
    "FlatSafeOwner.Journal.retire_linked", "FlatSafeOwner.Journal.advance",
    "FlatSafeOwner.Journal.member_advance",
]
TRACE = (
    "TraceOrigin", "TraceKeys", "TraceVote", "TraceAll", "TraceReceipt", "TraceManage", "TraceAdvance",
    "TraceMember", "TraceReusable", "TraceD6", "TraceReport",
)
HISTORY_RESULTS = ["History.run", "keys_valid", "Grant.reusable", "wots_enrolled", "tx_valid"]
TRACE_RESULTS = [
    "All.SignedInvariant.invariant", "All.SignedInvariant.initial", "All.signed_invariant",
    "All.advance_signed", "All.approval_origin", "Signed.verify", "Signed.reset", "Signed.edit",
    "Signed.initial", "Signed.advance", "Signed.member", "Sign.valid_lsf", "Sign.tx_valid_d6",
]
LIVE = ("LiveSwitch", "LiveDispatch", "LiveCode", "LivePlan", "InstallJumps", "InstallExact", "LiveReport")
LIVE_RESULTS = [
    "FlatSafeOwner.Live.routed", "FlatSafeOwner.Live.dispatched", "FlatSafeOwner.Live.succeeds",
    "FlatSafeOwner.Live.routes_checked", "FlatSafeOwner.Live.rx_extcodehash",
    "FlatSafeOwner.Live.rx_hash_after_size", "FlatSafeOwner.Live.plan_succeeds",
    "Init.Cert.jumpsOk_suffix", "Init.Member.jumps_ok", "Init.Member.jumps_creation",
    "Init.Member.exact_frame", "Init.Member.installs_exact",
]
BUILD = (
    "BuildWalk", "BuildState", "BuildFront", "BuildDecode", "BuildPresence", "BuildCheck",
    "BuildReturn", "BuildPlan", "BuildWrite", "BuildFact", "BuildPrepare",
    "BuildEra", "BuildAdmit", "BuildKey", "BuildBegin", "BuildHead",
    "BuildAdvanceErase", "BuildAdvanceTail", "BuildAdvanceRead", "BuildAdvance",
    "BuildRegisterDomain", "BuildRegisterHash", "BuildRegisterLink", "BuildRegisterContext",
    "BuildRegister", "BuildLocate", "BuildFields", "BuildMeta", "BuildEvents", "BuildRelay",
    "BuildManager", "BuildBook", "BuildHash", "BuildInstall", "BuildReport",
)
BUILD_RESULTS = [
    "buf_size", "build_front", "build_decode", "build_presence", "build_check", "build_hash",
    "hash_store", "hash_load", "Pinned.state", "build_plan", "build_write", "build_finish",
    "build_fact", "build_prepare", "build_era", "hash_log", "build_admit", "build_key",
    "build_begin", "build_head", "erase_exact", "advance_tail", "advance_reaches", "build_advance",
    "build_register_domain", "build_register_link", "build_register_context", "build_register",
    "build_locate", "build_fields", "build_meta", "build_relay", "build_events", "build_manager",
    "build_return", "build_book", "build_raw", "build_install",
]
VIEWS = (
    "ViewPack", "ViewEncoder", "ViewQuery", "ViewFlags", "ViewPlan",
    "ViewForwardEncoder", "ViewForward", "ViewRead", "ViewRetired",
    "ViewHeadEncode", "ViewHead", "ViewMismatch", "ViewActivity",
    "ViewProfileEncode", "ViewProfile", "ViewDigest", "ViewDigestArgs", "ViewGrant",
    "ViewConfigureDigest", "ViewRetireDigest", "ViewApprovalArgs", "ViewApprovalDigest",
    "ViewGuard", "ViewProxy", "ViewMember", "ViewCall", "ViewSigner", "ViewThreshold", "ViewReport",
)
VIEW_RESULTS = [
    "widths", "encode", "id_decode", "rowAt", "decodeExact", "encodeExact", "rowAt_succeeds",
    "finishWord", "flag", "planHash", "era",
    "readView", "decodeWord", "returnBool", "retired", "decodeGroup", "encodeHead", "head",
    "presenceMiss", "active", "encodeProfile", "profileOf",
    "returnDigest", "digestBody", "retireArgs", "configureArgs", "resetArgs", "editArgs",
    "approvalArgs", "editDigest", "resetDigest", "configureDigest", "retireDigest", "approvalDigest",
    "rowOutput", "guardReply", "stable", "memberAnswers", "directAnswers",
    "implementationCall", "observed", "accepted", "countedCalls",
    "historyRoot", "historyRoot_succeeds", "guardHistoryReply", "memberHistoryAnswers", "directHistoryAnswers",
]
VIEW_METHODS = (
    "rowAt(uint128)", "planHash()", "era()", "retired(bytes32)", "head(uint64)", "active(bytes32)", "profileOf(bytes32)",
    "editDigest(uint128,uint128,(bytes32,bytes32,address,uint64,uint8,uint8),bool)",
    "resetDigest(uint128,(uint64,uint128,bytes32,bytes32),bool)",
    "configureDigest(uint128,bytes32,bool)", "retireDigest(uint128,uint64)",
    "approvalDigest((uint128,address,bytes32,bool,uint256,uint8))", "historyRoot(uint128)",
    "MANAGE()", "ROTATE()", "ISSUE()", "TX()", "MESSAGE()", "RECOVER()",
)
PROGRESS = (
    "LiveMemory", "LivePresence", "LiveStaticFrame", "LiveDecode", "LiveCommitEvent",
    "LiveDigestSeal", "LiveEncodeBound", "LivePrepare", "LiveRowEpoch", "LiveRowWrite",
    "LiveActiveMemory", "LiveArgsLoad", "LiveEnabled", "LiveCap", "LiveEntry",
    "LiveCommitManager", "LiveEncode", "LiveDigestPack", "LiveRowLoad", "LiveRowPrefix",
    "LiveActiveFetch", "LiveActiveGate", "LiveVerifierFetch", "LiveRights", "LiveSurvival",
    "LiveCommitStores", "LiveArgs", "LiveRow", "LiveActiveInit", "LiveVerifierGate",
    "LiveCommit", "LiveDigestRow", "LiveActive", "LiveVerifier", "LiveDigestDomain",
    "LiveManager", "LiveReply", "LiveDigest", "LiveEnd", "LiveAnswer", "LiveFront",
    "LivePreserve", "LiveApprove", "LiveRetire", "LiveRetireReport",
)
PROGRESS_RESULTS = [
    "arg128", "arg64", "readSlice", "decode", "startRoom", "startSize", "retireEntry",
    "presence_if", "profileSize", "activeGate", "activeInit", "activeFetch", "activeFinish",
    "active", "row_compare", "row_prefix", "row_load", "row_lookup", "rights", "manager_return",
    "manager", "CanManage.of_frame", "CanManage.survives",
    "digestPack", "hash_buffer", "digestRow", "digestDomain", "digestBody",
    "digest", "retireFront", "verifierGate", "verifierFetch", "verifier", "Arguments.charges",
    "Arguments.encoded_size", "encode", "argsPrefix", "args", "endOfArgs_num", "prepare",
    "call_capped", "reply", "answer", "approve", "Enabled.preserved", "CanManage.preserved",
    "ManagerReads.preserved", "commitEvent", "commitManager", "commitStores", "commit", "survivor",
    "commit_survives", "commit_after", "retire_body", "retire_succeeds",
]
VOTES = (
    "VoteAllocateMemory", "VoteReady", "VoteStatement", "VotePack", "VoteSplitWords",
    "VoteEntryAbi", "VoteIndexArithmetic", "VoteNonceRuns", "VoteRightsMask",
    "VoteAllocateCall", "VoteReturn", "VoteConfirm", "VoteDigestRun", "VoteSplitTail",
    "VoteEntryBody", "VoteEntryMagic", "VoteIndex", "VoteNonceReply", "VoteRights",
    "VoteAllocate", "VoteDigestFinal", "VoteSplit", "VoteEntry", "VoteNonceCall", "VoteVerify",
    "VoteDigestDomain", "VoteDigestMessage", "VoteDigestTx", "VoteNonce", "VoteCheck",
    "VoteDigest", "VoteValidateFront", "VoteValidate", "VoteSuccess", "VoteReport",
)
VOTE_RESULTS = [
    "unpack32", "unpack66", "body32", "body66", "emit", "entry32", "entry66", "splitTail",
    "split", "digestDomain", "digestTx", "digestMessage", "digest", "staticcallAt",
    "nonceReply", "nonceCall", "nonceGuard", "voteMemFrame", "allocateCall", "allocate",
    "rights", "index", "Ready.preserved", "statement", "pack", "confirm", "finish", "verify",
    "check", "validateFront", "validate", "succeeds",
]
CATALOG = (
    "CatalogEntry", "CatalogBeginArg", "CatalogBeginEncode", "CatalogPolicy",
    "CatalogAuthorizeDigest", "CatalogFinish", "CatalogWriteProfile", "CatalogBeginRest",
    "CatalogBeginHash", "CatalogGate", "CatalogAuthorize", "CatalogFinishRetire",
    "CatalogWrite", "CatalogBeginCopy", "CatalogBegin", "CatalogGuard", "CatalogApply",
    "CatalogSuccess", "CatalogReport",
)
CATALOG_RESULTS = [
    "tuple192", "boolean", "decode", "entry", "arg160", "boolArg", "allocate", "endArg",
    "rest", "copy", "encode", "hash", "begin", "digest", "authorize", "Available.preserved",
    "Change.preserved", "fresh", "guard", "storeProfile", "enableWrite", "retire", "finish",
    "unchanged", "applyChange", "body", "succeeds",
]
ACTIONS = (
    "RecoverCopyMemory", "RecoverEntry", "UpdateFactFinish", "UpdateOpeningBlank",
    "UpdateWriteContext", "UpdateWriteKey", "UpdateZero", "RecoverCopy", "RecoverEntryAssign",
    "UpdateCopyRest", "UpdateEntry", "UpdateFactPack", "UpdateWriteBind", "UpdateWriteDate", "UpdateWriteEvents",
    "UpdateWriteFields", "RecoverEntryRoot", "UpdateCopy", "UpdateFact",
    "UpdateOpeningLookup", "UpdateWriteLink", "UpdateWriteLocate", "UpdateAdvanceMemory",
    "UpdateOpeningArg", "UpdateWrite", "UpdateWriteRegister", "RecoverEntryEncode",
    "RecoverEntryInit", "GrantDomain", "RecoverEntrySeal", "RecoverFinishPost", "UpdateAdvanceEncode",
    "UpdateAdvanceFinish", "UpdateEnd", "UpdateOpeningRotate", "UpdateWriteDomain",
    "RecoverEntryPlan", "UpdateAdvanceTail", "UpdateEntryKey", "UpdateOpeningIssue",
    "UpdateValidOneTime", "UpdateValidReusable", "RecoverEntryStore", "UpdateAdvanceRead",
    "UpdateEncoding", "UpdateEntryEncode", "UpdateOpeningAllowed", "UpdateValid",
    "RecoverEntryIssuer", "RecoverEntryStart", "UpdateAdvance", "UpdateClearEvent",
    "UpdateCompare", "UpdateEntryPlan", "UpdateOpening", "UpdateValidDispatch",
    "RecoverEntryDigest", "UpdateDeleteGuard", "UpdateEntryStore", "UpdateWriteInstall",
    "RecoverEntryRelease", "UpdateEntryStart", "UpdateWriteManager", "RecoverEntryCarry",
    "RecoverEntryDistinct", "RecoverEntryRow", "RecoverFinishReady", "UpdateClearSlots",
    "UpdateEntryDigest", "RecoverEntryApproval", "RecoverEntryGuard", "RecoverFinishHash",
    "RecoverFinishInstall", "RecoverFinishLogs", "UpdateDelete", "UpdateEntryGrant",
    "UpdatePossession", "RecoverEntryAccept", "RecoverEntryOpening", "RecoverFinishAdmit",
    "RecoverFinishBase", "UpdatePlace", "UpdateRemove", "RecoverFinishBegin",
    "RecoverSuccessInputs", "UpdateEnroll", "RecoverFinish", "UpdateAction", "RecoverSuccess",
    "UpdateSuccess", "ActionReport",
)
ACTIONS_RESULTS = [
    "Edit.blankEncoding", "Live.compare_until_return", "Live.row_until_test", "Live.role",
    "Live.hash_value", "Live.SliceFits.cap", "Live.readAt", "Live.Recover.decode",
    "Live.Recover.entry", "Live.Update.factFinish", "Live.Update.chooseTarget",
    "Live.Update.encodeContext", "Live.Update.packKey", "Live.Update.eventKey",
    "Live.Update.zeroKey", "Live.Recover.copy", "Live.Recover.assign", "Live.Update.arg8",
    "Live.Update.copyRest", "Live.Update.decode", "Live.Update.entry", "Live.Update.factPack",
    "Live.Update.bind", "Live.Update.date", "Live.Update.events", "Live.Update.fields", "Live.Update.tags",
    "Live.Recover.rootInstall", "Live.Recover.root", "Live.Update.copy", "Live.Update.endArg",
    "Live.Update.fact", "Live.Update.targetLookup", "Live.Update.link", "Live.Update.locate",
    "Live.Update.headStore", "Live.Update.uint8", "Live.Update.uint160", "Live.Update.write",
    "Live.Update.register", "Live.Recover.encode", "Live.initHeadRun", "Live.sealGrant",
    "Live.Recover.finishPost", "Live.Update.encodeHeadForAdvance",
    "Live.Update.advanceFinish", "Live.Update.finish", "Live.Update.rotate",
    "Live.Update.domain", "Live.Recover.planCall", "Live.Update.advanceTail",
    "Live.Update.encodeAt", "Live.Update.encodeKey", "Live.Update.issue",
    "Live.Update.oneTime", "Live.Update.reusable", "Live.Recover.fill",
    "Live.Update.advanceRead", "Live.Update.encodeCandidate", "Live.Update.encode",
    "Live.Update.allowed", "Live.Update.valid", "Live.freshSame", "Live.approveIssuer",
    "Live.Recover.head", "Live.Update.advance", "Live.Update.clearEvent",
    "Live.Update.compareCandidate", "Live.Update.keyBody", "Live.Update.opening",
    "Live.Update.checkHeight", "Live.Update.candidate", "Live.Recover.digest",
    "Live.Update.deleteGuard", "Live.Update.fill", "Live.Update.install",
    "Live.Recover.release", "Live.Update.head", "Live.Update.SafeOther.preserved",
    "Live.Update.targetManager", "Live.Update.otherManagerCleared",
    "Live.Update.otherManager", "Live.Preserves.trans", "Live.Approval.preserved",
    "Live.Recover.differentKey", "Live.Recover.issuer", "Live.Recover.Ready.preserved",
    "Live.Recover.Ready.afterBegin", "Live.Update.clearSlots", "Live.Update.digest",
    "Live.Recover.approval", "Live.Recover.guard", "Live.Recover.finishHash",
    "Live.Recover.finishInstall", "Live.Recover.finishLogs", "Live.Update.clear",
    "Live.Update.grant", "Live.Update.possession", "Live.Recover.accept",
    "Live.Recover.opening", "Live.Recover.finishAdmit", "Live.Recover.finishBase",
    "Live.Update.place", "Live.Update.remove", "Live.Recover.finishBegin",
    "Live.Update.stamp_pre", "Live.Update.date_pre", "Live.Recover.approvals", "Live.Update.enroll",
    "Live.Recover.finish", "Live.Update.action", "Live.Recover.body", "Live.Recover.succeeds",
    "Live.Update.body", "Live.Update.succeeds",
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
    "LsfApproval", "LsfOwner", "LsfManagement", "WotsRuns", "WotsChild", "WotsJumps", "WotsDecode", "WotsBounds",
    "WotsKey", "WotsCommit", "WotsEncode", "WotsReply", "WotsAnswer", "WotsForward",
    "WotsSuccess", "WotsApproval", "WotsOwner", "AdapterReport",
)
ADAPTER_LIVE_RESULTS = [
    "Init.Member.error_eq", "FlatSafeOwner.Live.verifier_child", "FlatSafeOwner.Live.lsf_length",
    "FlatSafeOwner.Live.lsf_runs", "LeanSphincsProfile.jumps_ok", "LeanSphincsProfile.dispatch",
    "LeanSphincsProfile.reply", "LeanSphincsProfile.payload_size", "LeanSphincsProfile.verified",
    "LeanSphincsProfile.succeeds", "FlatSafeOwner.Live.lsf_accepts", "FlatSafeOwner.Live.lsf_approval",
    "FlatSafeOwner.Live.lsf_retire_succeeds", "FlatSafeOwner.Live.lsf_vote_succeeds",
    "FlatSafeOwner.Live.LsfSignature.approval", "FlatSafeOwner.Live.lsf_configure_succeeds",
    "FlatSafeOwner.Live.lsf_edit_succeeds", "FlatSafeOwner.Live.lsf_reset_succeeds",
    "D6Profile.verifier_decoded", "D6Profile.verifier_runs", "D6Profile.valid_runs", "D6Profile.call",
    "D6Profile.valid", "D6Profile.Valid.index64", "D6Profile.jumps_ok", "D6Profile.Live.dispatch",
    "D6Profile.Live.bounds", "D6Profile.Live.slice", "D6Profile.Live.read", "D6Profile.Live.bindKey",
    "D6Profile.Live.body_size", "D6Profile.Live.allocation", "D6Profile.Live.encode",
    "D6Profile.Live.reply", "D6Profile.Live.finish", "D6Profile.Live.answer",
    "D6Profile.Live.forward", "D6Profile.Live.shape", "D6Profile.Live.succeeds",
    "FlatSafeOwner.Live.d6_accepts", "FlatSafeOwner.Live.d6_approval",
    "FlatSafeOwner.Live.d6_vote_succeeds",
]
MIGRATION = (
    "MigrationState", "MigrationConfig", "MigrationRotate", "MigrationHandover",
    "MigrationSequence", "MigrationRetired", "MigrationProxy", "MigrationExit",
    "MigrationReturned", "MigrationVoid", "MigrationMember", "MigrationContinue", "MigrationReport",
)
MIGRATION_RESULTS = [
    "Admitted.resume", "Admitted.enabled", "Admitted.keep", "Holds.resume", "Holds.current",
    "Holds.usable", "Holds.keep", "Change.execute", "enable", "retire", "Admitted.reusable",
    "Rotation.prepare", "rotate", "blocked", "again", "migrate", "permanent",
    "MemberCall.reserve", "MemberCall.deliver", "MemberCall.enter", "sameStep", "helper_exit",
    "member_migrate", "MemberCall.funded", "member_again",
]
TAGS = (
    "TagState", "TagInit", "TagConfig", "TagEdit", "TagReset", "TagRetire", "TagCoverage",
    "TagAdvance", "TagFuture", "TagRuntime", "RegistryState", "RegistryConfig", "RegistryEdit",
    "RegistryReset", "RegistryAll", "RegistryVote", "TagMember", "TagReport",
)
TAG_RESULTS = [
    "Init.tags_of_reads", "Init.tags", "Config.tags", "Edit.tags", "Reset.tags_of_effect", "Reset.tags",
    "All.retire_tags", "Tags.transport", "Watched.initial", "admission_collision", "separated_or_collision",
    "Watched.post", "Watched.advance", "Future.initial", "Future.keep", "Future.post",
    "Reset.context_of_history", "Reach.initial", "Reach.advance",
    "profile_eq", "Registered.keep", "Config.registered", "All.retire_registered", "Edit.registered",
    "Registered.inspection", "Registered.environment", "Init.registered_at", "Reset.registered",
    "Registry.initial", "Registry.stable", "Registry.post", "Registry.binding", "Registry.interprets",
    "Registry.voter", "Reach.member",
]
MUTATORS = (
    "configure(uint128,(address,bytes32,address,bytes32,bytes32,bool),bool,bytes,uint128)",
    "edit(uint128,uint128,(bytes32,bytes32,address,uint64,uint8,uint8),bytes,bytes,uint128)",
    "reset(uint128,(uint64,uint128,bytes32,bytes32),bytes,bytes)",
    "retireGroup(uint128,uint64,bytes,uint128)",
)


GUARD = (
    "GuardBytes", "GuardPreview", "GuardRecords", "GuardBinding", "GuardReference",
    "GuardReplay", "GuardTests", "GuardReport",
)
GUARD_RESULTS = [
    "replay_chain", "approved_cutoffs", "Tests.late_authority", "Tests.late_acceptance",
    "word_length", "encode_length", "decode_iff", "scan_iff", "current_iff", "history_iff",
    "bounded", "journal_shape", "shapes", "digest_eq", "count", "binding", "oldest",
    "agrees_all", "exact_count", "authenticated", "current_reference", "history_reference",
    "complete", "Tests.tx_revert", "Tests.tx_denied", "Tests.current_extra", "Tests.malformed",
    "Tests.partial_link", "Tests.maximum", "Tests.over", "Tests.authority_denied",
    "Tests.acceptance_denied", "Tests.absent", "Tests.bind_revert", "Tests.mismatch",
    "Tests.reordered",
]


BUNDLE = (
    "BundleRead", "BundleFields", "BundleRow", "BundleEnvelope", "BundleFacts", "BundleOwner", "BundleVotes",
    "BundlePolicy", "BundleFinish", "BundleReport",
)
BUNDLE_RESULTS = [
    "same_parts", "wrong_offset", "unsupported", "noncanonical", "trailing", "split_agrees",
    "dispatch", "counted", "votes", "Counted.reference", "all_reference", "Parsed.finish", "Parsed.verified",
]


D6_SHA256 = "25e72eba69ce4215e9fd37779a6bb7626ab29d2ee2df7452ec86fbe3c61303a2"
D6 = (
    "D6Lift", "D6Input", "D6Verifier", "D6Decode", "D6Call", "D6Commit", "D6Encode",
    "D6Bounds", "D6Slice", "D6Reference", "D6Gate", "D6Read", "D6Dispatch",
    "D6Forward", "D6Root", "D6Bind", "D6Adapter", "SignD6", "D6Model", "D6Counted", "D6Report",
)
D6_RESULTS = [
    "D6Profile." + name for name in (
        "cert_check", "lifted", "canonical", "Canonical.split", "decoded", "yes", "dispatch",
        "bounds", "sliced", "decodeKey", "readKey", "rootChecked", "commit", "bind", "encode",
        "called", "forward", "verifier_of_answer", "verify_root", "accepted",
    )
] + [
    "FlatSafeOwner.adapter_d6_verify", "FlatSafeOwner.Sign.signed_d6", "FlatSafeOwner.Sign.signed_d6_pinned",
    "FlatSafeOwner.D6Valid.verify", "FlatSafeOwner.Sign.sound_d6", "FlatSafeOwner.Sign.counted_d6",
]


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
        "--report-dir", work, "--check-ranges", "600", "--check-fuse-jumps",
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
    for folder, modules in (("operations", OPERATIONS), ("edit", ("EditLogFrame", *EDIT)),
                            ("signature", SIGNATURE), ("configure", CONFIGURE),
                            ("reset", RESET), ("refinement", REFINEMENT), ("guard", (*GUARD, *BUNDLE)),
                            ("creation", CREATION), ("d6", D6), ("history", TRACE),
                            ("liveness", LIVE), ("construction", BUILD),
                            ("views", VIEWS), ("progress", PROGRESS), ("votes", VOTES),
                            ("catalog", CATALOG), ("generations", TAGS),
                            ("actions", ACTIONS), ("reference", REFERENCE),
                            ("migration", MIGRATION), ("adapters", ADAPTER_LIVE)):
        for name in modules:
            shutil.copyfile(HERE / folder / f"{name}.lean", src / f"{name}.lean")
    generate_adapter(adapter, work)
    generate_adapter(d6, work, "D6", "Blanc.Lift.D6Profile", D6_SHA256)
    for name in (*RETIRE, *PACKED, "AdapterLsf"):
        shutil.copyfile(HERE / "retire" / f"{name}.lean", src / f"{name}.lean")
    for name in ("Calls", "Execution", "Lift", "Dispatch"):
        shutil.copyfile(HERE / f"{name}.lean", src / f"{name}.lean")


def check_files(work, runtime, adapter, methods, env, check_axioms, fixture, d6):
    lean = shutil.which("lean") or Path.home() / ".elan/bin/lean"

    def compile_module(name, package="FlatV"):
        print(f"Checking {package}.{name}", flush=True)
        args = [lean, "-j2", "-s32768", "-DmaxRecDepth=4096", "-DmaxHeartbeats=3000000",
                "-o", f"{package}/{name}.olean", f"{package}/{name}.lean"]
        result = subprocess.run(args, cwd=work, env=env, text=True, stdout=subprocess.PIPE)
        if result.returncode:
            raise SystemExit(result.stdout or f"Lean failed for {name} ({result.returncode})")
        return result.stdout

    for name in ("Cert", "Forward", "Calls", "Execution", "Range", "CheckTries"):
        compile_module(name)
    # A range covers at most 600 tree nodes. Bound peak RAM on CI runners.
    with ThreadPoolExecutor(max_workers=2) as pool:
        list(pool.map(compile_module, [f"CheckPart{i}" for i in range(PARTS)]))
    compile_module("Check")
    output = compile_module("Lift")
    extra = check_axioms(output, NAMESPACE, RESULTS)
    if extra:
        raise SystemExit(f"Unexpected Lean output: {extra[:3]}")
    if (work / "implementation.bin").read_bytes() != runtime:
        raise SystemExit("The Lean implementation image differs from the deployed implementation.")
    selectors = sorted(int(s, 16) for s in methods.values())
    verify_dispatch(compile_module("Dispatch"), selectors, check_axioms)
    # All four mutations use the same checked set of non-emitting calls.
    shutil.copyfile(BLANC / "Blanc/Lift/LogSilent.lean", work / "FlatV/LogSilent.lean")
    check_retirement(compile_module, methods, check_axioms)
    check_adapter(compile_module, work, adapter, check_axioms)
    verify_operations("".join(compile_module(name) for name in OPERATIONS), methods, check_axioms)
    verify_edit("".join(compile_module(name) for name in EDIT), methods, check_axioms)
    guard_results = "".join(compile_module(name) for name in GUARD)
    extra = check_axioms(guard_results, NAMESPACE + ".Guard", GUARD_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected guard evidence output: {extra[:3]}")
    print(f"Checked {len(GUARD_RESULTS)} guard evidence and policy results.")
    verify_signature("".join(compile_module(name) for name in SIGNATURE), methods, check_axioms)
    bundle_results = "".join(compile_module(name) for name in BUNDLE)
    extra = check_axioms(bundle_results, NAMESPACE + ".Bundle", BUNDLE_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected counted vote output: {extra[:3]}")
    print(f"Checked {len(BUNDLE_RESULTS)} threshold bundle and policy results.")
    verify_configure("".join(compile_module(name) for name in CONFIGURE), methods, check_axioms)
    verify_reset("".join(compile_module(name) for name in RESET), methods, check_axioms)
    verify_refinement("".join(compile_module(name) for name in REFINEMENT), check_axioms)
    d6_output = "".join(compile_module(name) for name in ("D6Cert", "D6Check", *D6))
    verify_d6(d6_output, check_axioms, (work / "d6.bin").read_bytes(), d6)
    print(f"Checked {len(D6_RESULTS)} D6 proofs. All {len(d6)} adapter bytes match.")
    for name in member.MODULES:
        compile_module(name, "Local")
    verify_creation("".join(compile_module(name) for name in CREATION), check_axioms)
    verify_history("".join(compile_module(name) for name in TRACE), check_axioms)
    print(f"Checked {len(HISTORY_RESULTS) + len(TRACE_RESULTS)} signed history results.")
    verify_live("".join(compile_module(name) for name in LIVE), check_axioms)
    print(f"Checked {len(LIVE_RESULTS)} forward execution results.")
    verify_build("".join(compile_module(name) for name in BUILD), check_axioms)
    print(f"Checked {len(BUILD_RESULTS)} constructor execution results.")
    verify_progress("".join(compile_module(name) for name in PROGRESS), check_axioms)
    print(f"Checked {len(PROGRESS_RESULTS)} retirement execution results.")
    verify_votes("".join(compile_module(name) for name in VOTES), check_axioms)
    print(f"Checked {len(VOTE_RESULTS)} signature execution results.")
    verify_catalog("".join(compile_module(name) for name in CATALOG), check_axioms)
    print(f"Checked {len(CATALOG_RESULTS)} configuration execution results.")
    verify_tags("".join(compile_module(name) for name in TAGS), check_axioms)
    print(f"Checked {len(TAG_RESULTS)} generation and storage results.")
    verify_actions("".join(compile_module(name) for name in ACTIONS), check_axioms)
    print(f"Checked {len(ACTIONS_RESULTS)} edit and reset execution results.")
    verify_views("".join(compile_module(name) for name in VIEWS), methods, check_axioms)
    print(f"Checked {len(VIEW_RESULTS)} getter results.")
    verify_reference("".join(compile_module(name) for name in REFERENCE), check_axioms)
    print(f"Checked {len(REFERENCE_RESULTS)} reference verifier results.")
    compile_module("MigrationKeep")
    verify_migration("".join(compile_module(name) for name in MIGRATION), check_axioms)
    print(f"Checked {len(MIGRATION_RESULTS)} single-manager migration results.")
    adapter_results = "".join(compile_module(name) for name in ADAPTER_LIVE)
    extra = check_axioms(adapter_results, "Blanc.Lift", ADAPTER_LIVE_RESULTS)
    if extra:
        raise SystemExit(f"Unexpected adapter execution output: {extra[:3]}")
    print(f"Checked {len(ADAPTER_LIVE_RESULTS)} verifier and adapter execution results.")
    compile_module("Fixture")
    if (work / "creation.bin").read_bytes() != fixture:
        raise SystemExit("The certified creation image differs from the deployment fixture.")
    print(f"Checked {len(CREATION_RESULTS)} creation and journal results and {len(fixture)} fixture bytes.")
    print(f"Checked {len(EDIT_RESULTS)} edit, {len(SIGNATURE_RESULTS)} signature, "
          f"{len(CONFIGURE_RESULTS)} configuration and {len(RESET_RESULTS)} reset results. "
          f"Checked {len(RESULTS)} FlatSafeOwner lift results and {len(selectors)} selectors. All {len(runtime)} bytes match. "
          f"Checked {len(RETIRE_RESULTS)} retirement and helper results and {len(OPERATION_RESULTS)} path results. "
          f"Checked {len(PACKED_RESULTS) + len(LSF_RESULTS)} adapter and verifier results. "
          f"All {len(adapter)} adapter bytes match. Checked {len(REFINEMENT_RESULTS)} conditional refinement results.")


def check_retirement(compile_module, methods, check_axioms):
    for name in ("FrameSkip", "Layout", "LogSilent", "EditLogFrame"):
        compile_module(name)
    results = "".join(compile_module(name) for name in RETIRE)
    verify_retire(results, methods, check_axioms)


def check_adapter(compile_module, work, adapter, check_axioms):
    for name in ("AdapterCert", "AdapterCheck"):
        compile_module(name)
    results = "".join(compile_module(name) for name in PACKED)
    if check_axioms(results, ADAPTER_NAMESPACE, PACKED_RESULTS):
        raise SystemExit("Unexpected output in the adapter proof.")
    if (work / "adapter.bin").read_bytes() != adapter:
        raise SystemExit("The proved adapter differs from the deployed adapter.")
    if check_axioms(compile_module("AdapterLsf"), NAMESPACE, LSF_RESULTS):
        raise SystemExit("Unexpected output in the leanSphincs-f proof.")


def verify_retire(output, methods, check_axioms):
    lines = check_axioms(output, NAMESPACE, RETIRE_RESULTS)
    signature = "retireGroup(uint128,uint64,bytes,uint128)"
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
    lines = check_axioms(output, NAMESPACE + ".Views", VIEW_RESULTS)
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


def verify(runtime, adapter, methods, check_axioms, creation, init_pin, material, d6, *, after_check=None):
    lake = shutil.which("lake") or Path.home() / ".elan/bin/lake"
    subprocess.run([lake, "build", "Flat.External.Update", "Flat.Agile.Lifetime", "Flat.Safe.Model",
                    "Flat.Reconcile.Bounded"],
                   cwd=FLAT, check=True)
    deps = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=OWNER, text=True).strip()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        generate(runtime, adapter, work, d6)
        member.generate(work, BLANC, creation, runtime, init_pin)
        member.fixture(work, init_pin, material)
        # The EVM helper library supplies call semantics. Each verifier supplies its own proof.
        projects = [FLAT, FLAT.parent / "lsf-evm", FLAT.parent / "wots-evm"]
        paths = os.pathsep.join([tmp, deps, *(str(p / ".lake/build/lib/lean") for p in projects)])
        env = dict(os.environ, LEAN_PATH=paths, ELAN_TOOLCHAIN=(OWNER / "lean-toolchain").read_text().strip())
        check_files(work, runtime, adapter, methods, env, check_axioms, init_pin + material, d6)
        if after_check is not None:
            after_check(work)
