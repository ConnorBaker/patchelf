"""Compile the repair equation and reproduce the recorded finite controls."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def digest(data):
    return hashlib.sha256(data).hexdigest()


def run(command, **kwargs):
    return subprocess.run(command, check=True, text=True, **kwargs)


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("production", type=Path, help="checkout of the receipt's exact production commit")
    parser.add_argument("sdk_bin", type=Path, help="bin directory containing Lean and Lake 4.29.1")
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    record = json.loads((here / "receipt.json").read_text())
    prod = args.production.resolve()
    sdk = args.sdk_bin.resolve()
    root = prod / "lean"
    git = ["git", "-C", str(prod)]
    head = run([*git, "rev-parse", "HEAD"], capture_output=True).stdout.strip()
    check(head == record["base"], "unexpected production commit")
    run([*git, "diff", "--quiet", "HEAD", "--", "lean"])
    check(not run([*git, "ls-files", "--others", "--exclude-standard", "lean"],
                  capture_output=True).stdout, "untracked production files under lean/")
    env = dict(os.environ, PATH=str(sdk) + os.pathsep + os.environ["PATH"])
    env.pop("LEAN_PATH", None)
    version = run([sdk / "lean", "--version"], capture_output=True).stdout
    check("version 4.29.1," in version and "f72c35b3f637" in version, "unexpected compiler")
    run([sdk / "lake", "build", "Patchelf.Elf.NeededReplacement:olean"], cwd=root, env=env)
    imports = run([sdk / "lake", "env", "printenv", "LEAN_PATH"],
                  cwd=root, env=env, capture_output=True).stdout.strip()
    for binding, saved in record["bindings"].items():
        file = root / Path(binding).with_suffix(".lean")
        check(digest(file.read_bytes()) == saved["source"], str(file))

    with tempfile.TemporaryDirectory(prefix="mapped requirement repair ") as tmp:
        work = Path(tmp)
        env["LEAN_PATH"] = str(work) + os.pathsep + imports
        lean = [sdk / "lean", "-DwarningAsError=true", "-DmaxHeartbeats=200000", "-j1"]

        def execute(args, success=True):
            result = subprocess.run([*lean, *args], cwd=work, env=env, capture_output=True, text=True)
            if success and result.returncode:
                raise RuntimeError(result.stdout + result.stderr)
            return result

        for module in ("RepairWords", "RepairWordsMain", "StageProbe"):
            source = here / (module + ".lean")
            check(digest(source.read_bytes()) == record["modules"][module]["source"], module)
            shutil.copyfile(source, work / source.name)
            execute(["-o", module + ".olean", source.name])
        shutil.copyfile(here / "Audit.lean", work / "Audit.lean")
        check(execute(["Audit.lean"]).stdout == record["axioms"], "axiom report")

        data = gzip.decompress((here / "operative.elf.gz").read_bytes())
        zero = bytearray(data)
        check(zero[0x6FCC:0x6FD4] == bytes.fromhex("ffffff6f01000000"), "source VERNEEDNUM")
        zero[0x6FD0] = 0
        for name, source in (("operative", data), ("zero", zero)):
            case = record["cases"][name]
            check(digest(source) == case["source"], name)
            (work / name).write_bytes(source)
            stage = execute(["--run", "StageProbe.lean", name, name + "-route"])
            check(stage.stdout == case["observations"], name + " stage results")
            public = (work / (name + "-route.public")).read_bytes()
            check(digest(public) == case["public"], name + " public output")
            for policy, label in (("stored", "stored"), ("fitted", "slot")):
                saved = case[policy]
                out = name + "-" + policy
                report = execute(["--run", "RepairWordsMain.lean", policy, name,
                                  "libchoice.so", "other.so", out])
                check(report.stdout == saved["certifier"], out + " source evidence")
                cand = (work / (out + ".candidate")).read_bytes()
                word = (work / out).read_bytes()
                repair = (work / (out + ".repair")).read_bytes()
                check(digest(cand) == saved["candidate"] and digest(word) == saved["word_output"]
                      and digest(repair) == saved["actual_repair"], out + " hashes")
                check(cand == (work / (name + "-route." + label)).read_bytes(), out + " candidate")
                delta = [i for i, (x, y) in enumerate(zip(cand, word)) if x != y]
                check(len(cand) == len(word) and delta == saved["candidate_to_word_changed_offsets"]
                      and repair == word and (repair == public) == (policy == "fitted"), out + " bytes")
                finished = work / (name + "-route." + label + ".out")
                if policy == "fitted":
                    check(finished.read_bytes() == public, out + " fitted finish")
                else:
                    check(not finished.exists(), out + " stored refusal")
            check((work / name).read_bytes() == source, name + " source preserved")
        reject = execute(["--run", "RepairWordsMain.lean", "stored", "zero",
                          "libchoice.so", "libchoice.so", "identity"], success=False)
        check(reject.returncode == 1 and reject.stderr == record["negative"]
              and not list(work.glob("identity*")), "identity refusal")
    print("PASS: kernel equation, four actual repairs, two fitted public outputs, two stored finish refusals and identity")


if __name__ == "__main__":
    main()
