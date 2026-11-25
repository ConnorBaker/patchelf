"""Run the first-path command variants on the exact upstream LLD original."""
import json
from pathlib import Path
import re
import runpy
import tempfile

HERE = Path(__file__).resolve().parent
package = runpy.run_path(str(HERE.parent / "package/check.py"))
src, moved = package["source"], package["moved"]
path, run = src["path"], src["run"]
pin = json.loads((HERE.parent / "package/aligned.json").read_text())
cases = {
    "set": ["--set-rpath", path],
    "print-set": ["--print-rpath", "--set-rpath", path],
    "add": ["--add-rpath", path],
    "print-add": ["--print-rpath", "--add-rpath", path],
    "page-4096": ["--page-size", "4096", "--set-rpath", path],
    "page-65536": ["--page-size", "65536", "--set-rpath", path],
    "force": ["--force-rpath", "--set-rpath", path],
    "keep": ["--no-clobber-old-sections", "--set-rpath", path],
}


def check(work):
    fixture = work / "fixture"
    fixture.mkdir()
    moved.build(fixture)
    original, out = fixture / "vexe", work / "out"
    baseline = json.loads((HERE.parent / "receipt.json").read_text())
    assert src["digest"](original) == baseline["original"] and run(original).stdout == b"42"
    assert not re.search(rb"\((?:RUNPATH|RPATH)\)", run("readelf", "-dW", original).stdout)
    candidate = package["build_pinned"](work, pin["source"])
    tools = {"upstream": fixture / "upstream", "release": src["ROOT"] / "editor/.lake/build/bin/patchelf",
             "candidate": candidate}
    ids = {k: src["digest"](v) for k, v in tools.items()}
    assert ids["candidate"] == pin["native"] and ids["release"] == baseline["selected"]["sha256"]
    results, outputs = {}, {}
    for key, tool in tools.items():
        trials = {}
        for name, flags in cases.items():
            out.write_bytes(b"retained destination")
            result = run(tool, *flags, "--output", out, original, check=False)
            assert result.stdout == (b"\n" if "--print-rpath" in flags else b"")
            if result.returncode:
                assert out.read_bytes() == b"retained destination" and result.returncode == 1
                trials[name] = result.stderr.decode().strip()
            else:
                assert not result.stderr
                assert run(tool, "--print-rpath", out).stdout == path.encode() + b"\n"
                tag, = re.findall(r"\((RUNPATH|RPATH)\)\s+Library (?:runpath|rpath): \[(.*?)\]",run("readelf", "-dW", out).stdout.decode())
                assert tag == ("RPATH" if name == "force" else "RUNPATH", path)
                out.chmod(0o755)
                assert run(out).stdout == b"42"
                sha = src["digest"](out)
                _, _, programs, _ = src["h"]["directory"](out.read_bytes())
                outputs[sha] = {"path_tag": tag[0], "bytes": out.stat().st_size,
                                "load_alignments": [p[7] for _, p in programs if p[0] == 1]}
                trials[name] = sha
        assert trials["set"] == trials["print-set"] == trials["add"] == trials["print-add"]
        results[key] = trials
    assert all(x in outputs for x in results["upstream"].values())
    refusal = "patchelf: no suitable startup DYNAMIC mapping"
    assert set(results["release"].values()) == {refusal}
    assert results["upstream"]["page-65536"] == results["upstream"]["set"]
    assert results["upstream"]["page-4096"] != results["upstream"]["set"]
    assert results["candidate"]["set"] == baseline["emitted"]
    assert all(results["candidate"][x] == refusal for x in ("page-4096", "page-65536", "force", "keep"))
    return {"original": src["digest"](original), "natives": ids, "upstream": src["h"]["SHA"],
            "target": path, "outputs": outputs, "results": results}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="patchelf-first-path-argv-") as temporary:
        print(json.dumps(check(Path(temporary)), indent=2))
