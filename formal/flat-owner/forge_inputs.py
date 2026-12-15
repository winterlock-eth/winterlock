"""Stage the flat deployment for the isolated proxy and storage checks."""

from pathlib import Path
import shutil

CONTRACTS = Path(__file__).resolve().parents[2] / "contracts"

# Forge scans the entire source tree. Limit the proof build to the deployment
# inputs, including the via-IR artifact loaded by name for the original profile.
INPUTS = (
    "foundry.toml",
    "flat-owner.json",
    "script/Create2Deployment.sol",
    "script/VerifierDeployment.sol",
    "script/DeployFlatOwner.s.sol",
    "src/LeanSphincsFVerifier.sol",
    "src/WotsVerifierD6.sol",
    "src/vendor/sphincs-minus/LeanSphincsAsm.sol",
    "src/interfaces/IStatelessVerifier.sol",
    "src/interfaces/IWotsVerifier.sol",
    "src/flat/FlatMember.sol",
    "src/flat/FlatOwner.sol",
    "src/flat/FlatSafeOwner.sol",
    "src/flat/Profiles.sol",
    "src/flat/Registration.sol",
)


def stage_deployment(work, script):
    for name in INPUTS:
        target = work / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(CONTRACTS / name, target)
    shutil.copyfile(script, work / "script" / script.name)
