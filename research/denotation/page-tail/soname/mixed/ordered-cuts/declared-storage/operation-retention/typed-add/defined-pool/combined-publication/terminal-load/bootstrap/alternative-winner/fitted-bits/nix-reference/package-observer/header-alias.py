"""Challenge the first hash-compatible byte through the actual path publisher on AArch64."""
import argparse
import gzip
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from overlap import ASSEMBLY, KEY, WANTED, observations

HERE = Path(__file__).resolve().parent


def replay(lean, prefix, w):
    # Rebuild the separated-prefix input with the same stripped GNU ELF layout.
    symbol = (KEY[1:] + b"-lib/path").decode()
    prefix_bytes = b"Z" + KEY[1:31]
    old = (b"/test/" + prefix_bytes + KEY + b"-lib/path").decode()
    asm = w / "input.s"
    asm.write_text(ASSEMBLY.read_text().replace("EXPORT_NAME", '"' + symbol + '"'))
    subprocess.run(["as", asm, "-o", w/"source.o"], check=True)
    original = w/"original.so"
    subprocess.run(["ld", "-s", "-shared", "--hash-style=gnu", "-soname", WANTED,
                    "-rpath", old, w/"source.o", "-o", original], check=True)
    raw = original.read_bytes()
    assert sha256(raw).hexdigest() == "06f28083d88143aebba24ee6a7080d82c45f4bae47b381ba4155c489f07cf8a5"
    assert raw[482] == 115
    src = w/"source.so"
    src.write_bytes(raw[:482] + bytes([51]) + raw[483:])
    assert KEY not in src.read_bytes()
    repo = Path(subprocess.check_output(["git", "-C", HERE, "rev-parse", "--show-toplevel"], text=True).strip())
    historical = "5d1e9f9583f034e96b4b794a5b774581cbf19d07"
    solver = "aabfd3efbefbecd5d2529c3bda267ad1974f4b70"
    binding = json.loads(gzip.decompress((HERE.parents[1]/"ordinary-source/parent-vm.json.gz").read_bytes()))
    assert binding["source"] == "15113183d0e1407909d782276815249138fb1c73"
    for module, facets in binding["facets"].items():
        for ext, digest in facets.items():
            assert sha256((prefix/(module.replace(".", "/") + ext)).read_bytes()).hexdigest() == digest, module
    env = os.environ | {"LEAN_PATH": os.pathsep.join(map(str, (w, prefix)))}
    for name in ["FileByte", "Infix", "Schedule", "Apply"]:
        rev, folder = (solver, "one-byte") if name in ["FileByte", "Infix"] else (historical, "source-schedule")
        rel = (HERE/folder/(name + ".lean")).relative_to(repo)
        (w/(name + ".lean")).write_bytes(subprocess.check_output(["git", "-C", repo, "show", f"{rev}:{rel}"]))
        subprocess.run([lean, "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"],
                       cwd=w, env=env, capture_output=True, check=True)
    driver = w/"Apply.lean"
    code = driver.read_text()
    assert sha256(code.encode()).hexdigest() == "65f83c0ea9a6710389ca2a8719ccb2b91ffd2abf7f9835a2ab2be5c74b265f79"
    hole = "choose src text key ⟨pos,h⟩ mask"
    assert code.count(hole) == 1
    stable = w/"UseTemplate.lean"
    stable.write_text(code.replace(hole, "choose src text key ⟨pos,h⟩ 255"))
    results = {}
    for pos, expected in [(58, "section headers have wrong size"), (56, "inaccessible i386 relocation memory")]:
        before, call, original_path = observations(src, pos, symbol)
        assert call == 42 and original_path != WANTED
        for label, implementation, mask in [("least", driver, 0), ("strict", driver, 255), ("protected", stable, 0)]:
            dst = w/f"output-{pos}-{label}"
            dst.write_bytes(b"previous")
            run = subprocess.run([lean, "--run", implementation, src, dst, WANTED, KEY.decode(), str(pos), str(mask)],
                                 env=env, cwd=w, capture_output=True, text=True)
            entry = {"exit": run.returncode, "stderr": run.stderr.strip(), "stdout": run.stdout.strip()}
            if label == "least":
                assert run.returncode != 0 and expected in run.stderr and dst.read_bytes() == b"previous"
            else:
                assert run.returncode == 0 and KEY not in dst.read_bytes()
                after, number, path = observations(dst, pos, symbol)
                assert (after, number, path) == (before, 42, WANTED)
                entry["output"] = sha256(dst.read_bytes()).hexdigest()
                entry["nativeReturn"] = number
                if label == "protected":
                    assert entry["output"] == results[f"{pos}-strict"]["output"]
            results[f"{pos}-{label}"] = entry
    return results


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("lean", type=Path)
    ap.add_argument("prefix", type=Path, help="Flat, verified 15113183 product library")
    args = ap.parse_args()
    with TemporaryDirectory(prefix="elf-header-enrollment-") as scratch:
        print(json.dumps(replay(args.lean.resolve(), args.prefix.resolve(), Path(scratch)), indent=2, sort_keys=True))
