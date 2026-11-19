"""Compare the two paths on the original watch and test a subsequent insertion."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess

from build import parent_key


SOURCES = {
    "original-no-spare.elf": "a471922cf522134cbaa8d9d9140889bf4194e93cf02df5d65d99e1145fbb3635",
    "source-page-boundary.elf": "1e0f4fea8cdc62c1176bc5640b03b3eb152b2e9135afca1b37e6adb9dbe56ce2",
    "partial-source.elf": "4429b8adeeefc2c0f42bfdf41a29fb4592397786b3e5650e6a219e9490f7fa4e",
    "q32-original-source.elf": "e399639aae648aea50405788884812a7c60d54ba519f68bb955b0d4c48da39d3",
}
MIDDLE = "14ed6d1ce4c33f48ed9c0afe6dfe567b3cbb21ec07835fa9b951132ac3beb24e"
ALIASES = {
    415: "8c1ab5fcfad27948ec19097b1ae7c42fe196cffdd1e3c7647b1302a99c8d948d",
    416: "073b11bbfa45dd8a7ebfb636ee25438fc88e4c1ba0e7be98e2d2f0e9b0605d51",
    417: "044c16d00d2749b4ff14c6349d384da8bf43fb451dcd1d95147cf6feb8bffd58",
    432: "7be2ac9816b38bb472374d8a7f37f3a46bc5d6e93014defd63252073e3cffbf8",
}
FIXED = "fixed=ok;oldWidth=432;width=432;watch=true;restored=true"
COMPACT = "compact=ok;oldWidth=432;width=416;watch=true;restored=true"
OK = "profile=ok;" + FIXED + ";" + COMPACT
MAP_ERROR = "virtual range has no unique file-backed LOAD mapping"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("bundle", "build", "parent-bundle", "parent-build", "mathlib", "lake", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    bundle, build, fixtures = args.bundle.resolve(), args.build.resolve(), args.parent_bundle.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    manifest = json.loads((bundle / "manifest.json").read_text())
    build_result = json.loads((build / "result.json").read_text())
    assert build_result["status"] == "pass"
    assert {"ShrinkPolicyRun", "ShrinkObserver", "ShrinkDynamicRead", "TrailingSlotClient"} <= build_result["sources"].keys()
    for n, r in build_result["sources"].items():
        v = manifest["modules"][n]
        assert sha(bundle / v["file"]) == r["source_sha256"] == v["sha256"], n
        assert sha(build / "olean" / (n + ".olean")) == r["artifact_sha256"], n
    middle = here.parent / "typed-program-rows/evidence/shrink/0-original-runpath-output.elf"
    inputs = {fixtures / name: digest for name, digest in SOURCES.items()}
    inputs[middle] = MIDDLE
    assert all(sha(p) == expected for p, expected in inputs.items())
    ordinary, expected_rows = [], {}
    for name, digest in SOURCES.items():
        for mode in ("runpath", "rpath"):
            for text in ("", "xxxxxxxx"):
                label = f"{name}:{mode}:{text!r}"
                ordinary.append("\t".join([label, str(fixtures / name), mode, text]))
                expected_rows[label] = {"input": digest, "mode": mode, "path_utf8_hex": text.encode().hex(),
                                        "request": "Some then None", "expected": OK}
    cases = out / "requests.tsv"
    cases.write_text("\n".join(ordinary) + "\n")
    expected_rows[str(middle)] = {"input": MIDDLE, "request": "None", "expected": OK}
    muts = []
    for width, digest in ALIASES.items():
        data = bytearray(middle.read_bytes())
        h = struct.unpack_from("<16sHHIQQQIHHHHHH", data)
        off = h[5] + 5 * h[9]
        assert struct.unpack_from("<IIQQQQQQ", data, off) == (0x6474e551, 6, 0, 0, 0, 0, 0, 16)
        struct.pack_into("<IIQQQQQQ", data, off, 1, 4, 64544, 130080, 130080, width, width, 65536)
        path = out / f"load-{width}.elf"
        path.write_bytes(data)
        assert sha(path) == digest
        muts.append(path)
        inputs[path] = digest
        expected = OK if width == 415 else "profile=short DYNAMIC writable owner;" + FIXED + ";compact=" + MAP_ERROR
        if width == 432:
            expected = "source boundary: " + MAP_ERROR
        expected_rows[str(path)] = {"input": digest, "added_load_width": width, "request": "None", "expected": expected}
    env = {k: os.environ[k] for k in ("PATH", "HOME", "TMPDIR", "LANG", "LC_ALL", "ELAN_HOME") if k in os.environ}
    parent = args.parent_build.resolve()
    parent_result = json.loads((parent / "result.json").read_text())
    parent_manifest = json.loads((fixtures / "manifest.json").read_text())
    pins = json.loads((here / "sources.json").read_text())
    assert parent_key(parent_manifest) == pins["parent_compilation_inputs"] and parent_result["status"] == "pass"
    assert parent_manifest["modules"].keys() == parent_result["sources"].keys()
    for n, r in parent_result["sources"].items():
        v = parent_manifest["modules"][n]
        assert sha(fixtures / v["file"]) == v["sha256"] == r["source_sha256"]
        assert sha(parent / "olean" / (n + ".olean")) == r["artifact_sha256"]
        if n in build_result["sources"]:
            assert r == build_result["sources"][n], n
    env["LEAN_PATH"] = os.pathsep.join([str(build / "olean"), str(parent / "olean")])
    cmd = [str(args.lake.resolve()), "env", "lean", "-DmaxHeartbeats=200000"]
    cwd = args.mathlib.resolve()
    assert subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=cwd, env=env, text=True).strip() == manifest["mathlib_commit"]
    version = subprocess.check_output(cmd + ["--version"], cwd=cwd, env=env, text=True)
    assert manifest["lean_commit"] in version and manifest["lean_version"] in version

    def run(module, arguments, source=None):
        if source is None:
            source = bundle / manifest["modules"][module]["file"]
        run = subprocess.run(cmd + ["--run", str(source), *map(str, arguments)],
                             cwd=cwd, env=env, capture_output=True, text=True)
        (out / (module + ".log")).write_text(run.stdout + run.stderr)
        assert run.returncode == 0 and run.stderr == "", (module, run.returncode, run.stderr)
        return run.stdout.splitlines()

    orig = fixtures / "original-no-spare.elf"
    lines = run("ShrinkPolicyRun", [cases, orig, middle, *muts])
    assert len(lines) == len(expected_rows)
    results = []
    for line in lines:
        label, value = line.split("\t")
        entry = expected_rows.pop(label)
        assert value == entry.pop("expected"), (label, value)
        results.append({**entry, "case": Path(label).name if label.startswith("/") else label, "observed": value})
    assert not expected_rows
    slot = run("TrailingSlotClient", [orig, middle])
    assert slot == ['Except.ok "fixed=ok;extent=432;live=26;compact=no joint trailing capacity"']
    ancestor_middle = out / "literal-Some.elf"
    request = out / "qualified.tsv"
    request.write_text("\t".join(["role-original", str(orig), "runpath", "xxxxxxxx", str(ancestor_middle)]) + "\n")
    source_run = run("UsefulWitnessMain", [request])
    assert len(source_run) == 1 and "literalUseful=certified;publicRun=ok" in source_run[0]
    assert sha(ancestor_middle) == "e59f6384db71a7c26102e274717a01dbae947fb0f36c9cc1dc2312301bcb3653"
    data = bytearray(ancestor_middle.read_bytes())
    h = struct.unpack_from("<16sHHIQQQIHHHHHH", data)
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, h[6] + i*h[11]) for i in range(h[12])]
    sym, = [r for r in sections if r[1] == 11]
    (dynamic_index, dyn), = [(i, r) for i, r in enumerate(sections) if r[1] == 6]
    symbol = sym[4] + sym[9]
    assert data[symbol+4] == 3 and dynamic_index == 17 and dyn[3] == 130080
    struct.pack_into("<HQ", data, symbol + 6, dynamic_index, dyn[3])
    mutant = out / "local-section-dynamic.elf"
    mutant.write_bytes(data)
    assert sha(mutant) == "b3503e6cab9569a0103cf2a653dea4487658c75fc6c189ae7138fad3cd721496"
    role = here / "role-control" / "NonePolicyMain.lean"
    assert sha(role) == "908059ff95df5f76b9fe49155075a14445b3878d365109e34a14cf2ba91a6ead"
    base = "sourceMeaning=ok;hashRoleProfile="
    fixed = ";shrink=false;effect=ok;otherFieldsSame=true;gnuSame=true;extent=432;root=130080"
    ordinary = base + "true" + fixed + "|shrink=true;effect=ok;otherFieldsSame=true;gnuSame=true;extent=416;root=130080"
    changed = base + "false" + fixed + "|shrink=true;effect=changed requested meaning or retained observation;otherFieldsSame=true;gnuSame=false;extent=416;root=130080"
    rows = []
    for label, inp, expected in [("ordinary", ancestor_middle, ordinary), ("DYNAMIC section symbol", mutant, changed)]:
        before_hash = sha(inp)
        assert run("roles-" + inp.stem, [orig, inp], role) == [expected]
        assert sha(inp) == before_hash
        rows.append({"case": label, "input_sha256": before_hash, "observed": expected})
    (out / "gnu-extent-observations.json").write_text(json.dumps({"source": sha(orig), "some": source_run,
        "mutation": {"dynsym_index": 1, "section": dynamic_index, "value": dyn[3]}, "controls": rows}, indent=2) + "\n")
    assert all(sha(p) == expected for p, expected in inputs.items()), "input changed"
    report = {"cases": results, "trailing_slot": {"original": SOURCES[orig.name], "middle": MIDDLE,
              "request": "None then Some(runpath,/example)", "observed": slot[0]}, "source_inputs_unchanged": True,
              "sdk": version.strip(), "mathlib": manifest["mathlib_commit"],
              "drivers": {m: manifest["modules"][m]["sha256"] for m in ["ShrinkPolicyRun", "TrailingSlotClient"]}}
    (out / "observations.json").write_text(json.dumps(report, indent=2) + "\n")
    print(out / "observations.json")


if __name__ == "__main__":
    main()
