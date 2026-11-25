"""Cold-check the released proof registry on the joint command and its original proof sources."""
import argparse
import hashlib
import io
import json
import os
import re
from pathlib import Path
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
RELEASE = "4533b4dbccd45caad9a0160486193bf38e8fc1ff"
JOINT = "095114b55914252b94e67d0315699121fea144cd"
FAMILY = HERE.parent.relative_to(ROOT)
SDK = Path(os.environ.get("LEAN_SDK_BIN", Path.home() / ".cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin"))


def git(*args):
    return subprocess.check_output(["git", "-C", ROOT, *args])


def check(roles=False):
    with tempfile.TemporaryDirectory(prefix="patchelf-prior-proof-") as work:
        with tarfile.open(fileobj=io.BytesIO(git("archive", RELEASE, "editor"))) as archive:
            archive.extractall(work, filter="data")
        editor = Path(work) / "editor"
        src = Path(work) / "source"
        src.mkdir()
        for name in ("FirstRunpath.lean", "entry.patch"):
            (src / name).write_bytes(git("show", f"{JOINT}:{FAMILY}/{name}"))
        variant = {}
        if roles:
            patch = git("show", f"8c1ce8d61b0b200473bfc5ac552bec1579756a2b:{FAMILY}/roles/roles.patch")
            digest = hashlib.sha256(patch).hexdigest()
            assert digest == "6772008b46439eebbeb6aa96fe26021ab96f4ead1254606da7e9e4d09ab5e8a9"
            subprocess.run(["patch", "-s", "-p1"], cwd=src, input=patch, check=True)
            variant["roles_patch"] = digest
        (editor / "Editor/FirstRunpath.lean").write_bytes((src / "FirstRunpath.lean").read_bytes())
        subprocess.run(["patch", "-s", "-p1"], cwd=editor, input=(src / "entry.patch").read_bytes(), check=True)
        env = os.environ | {"PATH": str(SDK) + ":" + os.environ["PATH"]}
        packages = editor / "proofs/.lake/packages"
        packages.mkdir(parents=True)
        upstream = ROOT / "editor/proofs/.lake/packages/batteries"
        subprocess.run(["git", "clone", "--quiet", "--no-checkout", "--local", upstream, packages / "batteries"], check=True)
        subprocess.run(["git", "-C", packages / "batteries", "checkout", "--quiet", "4af7237d146261353907b06a01b6f3fc06cfa067"], check=True)
        subprocess.run(["git", "-C", packages / "batteries", "remote", "set-url", "origin",
                        "https://github.com/leanprover-community/batteries"], check=True)
        subprocess.run(["lake", "build", "patchelf"], cwd=editor, env=env, check=True)
        subprocess.run(["sh", "proofs/check"], cwd=editor, env=env, check=True)
        exe = editor / ".lake/build/bin/patchelf"
        runtime = [editor / (x.split("/ir/")[1].removesuffix('.c.o.export"') + ".lean")
                   for x in exe.with_suffix(".rsp").read_text().splitlines() if x.endswith('.c.o.export"')]
        product = set((editor / "Editor").rglob("*.lean")) | {editor / "Main.lean"}
        audit = editor / "proofs/Audit.lean"
        def lines(files):
            return sum(len(p.read_bytes().splitlines()) for p in files)
        cost = dict(ordinary=lines(runtime), product_proofs=lines(product.difference(runtime)),
                    proof_clients=lines(set((editor / "proofs").glob("*.lean")) - {audit}),
                    cpp=lines([editor / "Editor/output.cpp"]), lake=lines([editor / "lakefile.lean"]),
                    proof_support=lines([audit] + [editor / "proofs" / name for name in
                                                   ("check", "lakefile.toml", "lake-manifest.json")]))
        roots = re.findall(r"``([\w.]+)", audit.read_text().split("let roots := [")[1].split("]")[0])
        print(json.dumps(dict(release=RELEASE, joint=JOINT, binary=hashlib.sha256(exe.read_bytes()).hexdigest(),
                              registered=len(roots), statements=re.search(r'digest.startsWith "([a-f0-9]+) ',
                                                                          audit.read_text())[1],
                              lines=cost, total=sum(cost.values()), kernel="passed", **variant), indent=2))
        return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--roles", action="store_true", help="check the first RPATH and RUNPATH variant")
    raise SystemExit(check(parser.parse_args().roles))
