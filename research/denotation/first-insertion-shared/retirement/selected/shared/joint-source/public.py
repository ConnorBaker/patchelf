"""Check ordinary file publication on the linker originals from inner.py."""
import argparse
import json
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
inner = runpy.run_path(str(HERE / "inner.py"))
sha = inner["p"]["sha"]


def check(work, proof, originals, inner_path):
    module = "DirectPublic" if proof else "JointPublic"
    name = "DirectJointPublic" if proof else module
    with TemporaryDirectory(prefix="patchelf-public-law-") as temp:
        root = Path(temp)
        source = root / (module+".lean")
        shutil.copyfile(HERE / "JointPublic.lean", source)
        if proof:
            subprocess.run(["patch", "-s", source, HERE / "direct-public.patch"], check=True)
        env = inner["env"](work, root)
        dependency = proof or inner_path
        if dependency:
            env["LEAN_PATH"] = str(root) + ":" + str(dependency) + ":" + env["LEAN_PATH"]
        def run(*argv, **kw):
            return subprocess.run(argv, cwd=root, env=env, check=True, **kw)
        run("lean", "-DwarningAsError=true", "-o", module+".olean", source.name)
        run("leanchecker", "--fresh", module)
        (root / "Audit.lean").write_text(f"import {module}\n#print axioms {name}.qualify\n#print axioms {name}.readFailure\n")
        axioms = run("lean", "Audit.lean", capture_output=True, text=True).stdout
        assert "sorryAx" not in axioms and axioms.count("[propext, Classical.choice, Quot.sound]") == 2, axioms
        predictor = (HERE / "Predict.lean").read_text().replace("import JointSource", "import "+module)
        call = 'JointSource.fromOriginal src "$ORIGIN/private".toUTF8 none force'
        assert predictor.count(call) == predictor.count("q.out") == 1
        predictor = predictor.replace(call, name+'.qualify src "app" "$ORIGIN/private" force').replace("q.out", "q.offer.out")
        (root / "Eval.lean").write_text(predictor)
        out = root / "predictions"
        out.mkdir()
        env.update(JOINT_INPUTS=str(originals), JOINT_OUTPUTS=str(out))
        run("lean", "Eval.lean")
        return results(work, source, originals, out, root, bool(proof), env)


def results(work, source, originals, out, root, direct, env):
    frozen = json.loads((HERE / "inner.json").read_text())["cases"]
    rows = {}
    native = work / "editor/.lake/build/bin/patchelf"
    observed = {}
    for case, results in frozen.items():
        fixture, role = case.split("/")
        assert sha(originals / fixture) == results["input"]
        f = out / (fixture + "-" + role)
        value = sha(f) if f.exists() else None
        runs = []
        for sequence in ("0", "1"):
            previous = results[sequence]
            if direct:
                target = root/"app"
                shutil.copyfile(originals/fixture, target)
                proc = subprocess.run([native,*previous["argv"],"app"], cwd=root, env=env, capture_output=True)
                assert not proc.stdout and proc.returncode in (0, 1)
                actual = (proc.returncode, sha(target))
            else:
                actual = (previous["exit"], previous["file"])
            runs.append(actual)
            if value is not None:
                assert actual == (0, value), (case, sequence, value, actual)
        assert runs[0] == runs[1], (case, runs)
        observed[case] = runs[0]
        rows[case] = value
    return dict(module=source.stem, source=sha(source), bytes=source.stat().st_size,
                lines=len(source.read_bytes().splitlines()), inner=sha(HERE/"inner.json"),
                native=sha(native), observed=observed, cases=rows)



if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("work", type=Path, help="prepared historical or direct Lake workspace")
    parser.add_argument("destination", type=Path)
    parser.add_argument("--direct", type=Path, metavar="PROOF", help="directory containing direct Source.olean")
    parser.add_argument("--inner-path", type=Path, help="directory containing an alternate historical JointSource.olean")
    parser.add_argument("--originals", type=Path, help="override all 13 original files")
    args = parser.parse_args()
    report = check(args.work.resolve(), args.direct.resolve() if args.direct else None,
                   (args.originals or args.work/"originals").resolve(),
                   args.inner_path.resolve() if args.inner_path else None)
    args.destination.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
