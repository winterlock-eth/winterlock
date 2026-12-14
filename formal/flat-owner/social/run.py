"""Compare the current owner with the experimental removal delay in disposable Forge projects."""

import json
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parents[2] / "contracts"
FORGE = shutil.which("forge") or Path.home() / ".foundry/bin/forge"


def compare():
    with tempfile.TemporaryDirectory() as work:
        root = Path(work)
        for folder in ("src", "test/utils", "test/flat"):
            (root / folder).mkdir(parents=True, exist_ok=True)
        for folder in ("flat", "interfaces"):
            shutil.copytree(BASE / "src" / folder, root / "src" / folder)
        shutil.copy2(BASE / "src/LeanSphincsFVerifier.sol", root / "src")
        for path in (BASE / "test/utils").glob("StatelessSigner*.sol"):
            shutil.copy2(path, root / "test/utils")
        for name in ("FlatOwner.t.sol", "PermissionVectors.sol", "Quorum.sol", "FlatRecovery.t.sol"):
            shutil.copy2(BASE / "test/flat" / name, root / "test/flat")
        (root / "lib").symlink_to(BASE / "lib", target_is_directory=True)
        shutil.copy2(BASE / "foundry.toml", root)
        for variant in ("recover", "notice"):
            print(f"\n--- {variant} ---", flush=True)
            if variant == "notice":
                subprocess.run(["patch", "--fuzz=0", "src/flat/FlatOwner.sol"],
                               input=(HERE / (variant + ".patch")).read_bytes(), cwd=root, check=True)
                # The integrated tests deliberately allow immediate deletion.
                (root / "test/flat/FlatRecovery.t.sol").unlink()
                shutil.copy2(HERE / "Notice.t.sol", root / "test/flat")
            subprocess.run([FORGE, "test", "--isolate", "-vv"], cwd=root, check=True)
            artifact = json.loads((root / "out/FlatSafeOwner.sol/FlatSafeOwner.json").read_text())
            print(variant, "runtime bytes", len(bytes.fromhex(artifact["deployedBytecode"]["object"][2:])), flush=True)


if __name__ == "__main__":
    compare()
