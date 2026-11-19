"""Compile the research leaves, run the actual direct activation, and replay source perturbations."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile


def main():
    opts = argparse.ArgumentParser(description=__doc__)
    for key in ["lake", "mathlib", "input", "out"]:
        opts.add_argument("--" + key, type=Path, required=True)
    opts.add_argument("--imports", type=Path, action="append", required=True)
    opts.add_argument("--mode", choices=["rpath", "runpath"], required=True)
    opts.add_argument("--text", required=True)
    a = opts.parse_args()
    src = Path(__file__).resolve().parent / "sources"
    a.out.mkdir(parents=True, exist_ok=True)
    d = Path(tempfile.mkdtemp(prefix="direct-slot-", dir=a.out.resolve()))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in [d, *a.imports]))
    for key in ["LD_PRELOAD", "LD_LIBRARY_PATH", "LD_AUDIT"]:
        env.pop(key, None)

    def lean(*params, error=None):
        result = subprocess.run([a.lake.resolve(), "env", "lean", "-DmaxHeartbeats=200000", *params],
                                env=env, cwd=a.mathlib.resolve(), capture_output=True, text=True)
        log = result.stdout + result.stderr
        if error is None:
            if result.returncode or "warning:" in log:
                raise RuntimeError(log)
        elif not result.returncode or error not in log:
            raise RuntimeError(log)

    order = ["DirectSlot", "DirectSlotWire", "DirectSlotSection", "DirectSlotPrefix", "DirectSlotMeaning",
             "DirectSlotEffect", "DirectSlotProjection", "DirectMain"]
    for module in order:
        lean("-R", src, "-o", d / (module + ".olean"), src / (module + ".lean"))

    def apply(input_file, output_file, error=None):
        lean("--run", src / "DirectMain.lean", input_file, output_file, a.mode, a.text, error=error)
        if error:
            assert not output_file.exists()

    original = a.input.resolve()
    before = original.read_bytes()
    assert before[:6] == b"\x7fELF\x02\x01"
    result = d / "result.elf"
    apply(original, result)
    read = lambda fmt, at: struct.unpack_from("<" + fmt, before, at)[0]
    ph = next(p for p in (read("Q", 32) + i * read("H", 54) for i in range(read("H", 56))) if read("I", p) == 2)
    sh = next(s for s in (read("Q", 40) + i * read("H", 58) for i in range(read("H", 60))) if read("I", s + 4) == 6)
    start = read("Q", ph + 8)
    assert start == read("Q", sh + 24)
    rows = [(read("Q", start + i * 16), i) for i in range(read("Q", ph + 32) // 16)]
    first = next(i for tag, i in rows if not tag)
    tag_offset = start + first * 16
    expected = bytearray(before)
    struct.pack_into("<Q", expected, tag_offset, {"rpath": 15, "runpath": 29}[a.mode])
    assert result.read_bytes() == expected
    observed = {}
    for kind in ["narrow-sht", "got-overlap"]:
        perturbed = bytearray(before)
        if kind == "narrow-sht":
            struct.pack_into("<Q", perturbed, sh + 32, (first + 1) * 16)
            error = "both DYNAMIC views need a following slot"
        else:
            got = next(i for tag, i in rows[:first] if tag == 3)
            struct.pack_into("<Q", perturbed, start + got * 16 + 8, read("Q", ph + 16) + first * 16)
            error = "candidate tag overlaps an elected source observation"
        path = d / (kind + ".elf")
        path.write_bytes(perturbed)
        apply(path, d / (kind + "-output"), error=error)
        observed[kind] = {"source": hashlib.sha256(perturbed).hexdigest(), "refusal": error}
    assert original.read_bytes() == before
    observed["activation"] = {"source": hashlib.sha256(before).hexdigest(), "target": hashlib.sha256(expected).hexdigest(),
                              "changed_tag_offset": tag_offset, "mode": a.mode, "text_utf8_hex": a.text.encode().hex()}
    (d / "result.json").write_text(json.dumps(observed, indent=2) + "\n")
    print(d)


if __name__ == "__main__":
    main()
