"""Replay the header selection theorem on the shared d161 research prefix."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

args = argparse.ArgumentParser()
for option in ["repo", "sdk", "lib"]:
    args.add_argument("--" + option, type=Path, required=True)
options = args.parse_args()
repo, sdk, lib = (p.resolve(strict=True) for p in (options.repo, options.sdk, options.lib))
packet = Path(__file__).resolve().parent
parent = "research/production-cli-parity/installed-nix-version-needs/cache-bearing-original/"
with tempfile.TemporaryDirectory(prefix="section-header-replay-") as tmp:
    work = Path(tmp)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [work, lib])))
    text = subprocess.check_output(["git", "-C", repo, "show", "34cf1cd3:" + parent + "LayoutTransfer.lean"], text=True)
    for stage in ["program", "section", "symbol"]:
        text = text.replace(f"private theorem {stage}_transfer", f"theorem {stage}_transfer")
    assert hashlib.sha256(text.encode()).hexdigest() == (packet / "layout-transfer.sha256").read_text().split()[0]
    (work / "LayoutTransfer.lean").write_text(text)
    for name in ["LayoutTransfer", "HeaderSelection", "Count", "CountMember", "Controls"]:
        source = name + ".lean"
        if name != "LayoutTransfer":
            shutil.copyfile(packet / source, work / source)
        subprocess.run([sdk / "bin/lean", "-DwarningAsError=true", "-o", name + ".olean", source], cwd=work, env=env, check=True)
    subprocess.run([sdk / "bin/leanchecker", "CountMember"], cwd=work, env=env, check=True)
    for label, blob in [("cli", "82ff1c235979f17e21bdd211875d969675a51a4f"), ("lib", "ecbb44d456ae2f9b19781a6ab8aae13b29a91da3")]:
        (work / label).write_bytes(subprocess.check_output(["git", "-C", repo, "cat-file", "blob", blob]))
    result = subprocess.check_output([sdk / "bin/lean", "--run", "Controls.lean", "cli", "lib"], cwd=work, env=env)
    assert result == (packet / "controls.log").read_bytes()
