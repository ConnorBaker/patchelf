"""Ask the display command to read specific physical section spans and one genuine debug companion."""
import argparse
import json
from pathlib import Path
import subprocess
from replay import Elf, sha


def section_names(e):
    headers = list(e.sections())
    si = e.get(62 if e.w == 8 else 50, 2)
    _, start, size, _, _ = headers[si]
    names = e.b[start:start + size]
    return [(bytes(names[i:names.index(0, i)]).decode("ascii"), h)
            for h in headers for i in [e.get(h[4], 4)]]


def observe(exe, f):
    original = f.read_bytes()
    e = Elf(original)
    sections = section_names(e)
    mapping = dict(sections)
    spans = {}
    for name in (".dynamic", ".dynstr"):
        kind, lo, n, _, _ = mapping[name]
        spans[name] = {"kind": kind, "offset": lo, "size": n,
                       "file_backed_section_overlaps": [other for other, (t, p, m, _, _) in sections
                       if other != name and t != 8 and m > 0 and n > 0 and max(p, lo) < min(p+m, lo+n)]}
    p = subprocess.run([exe, "--print-needed", f], capture_output=True)
    assert f.read_bytes() == original
    return {"source": sha(original), "spans": spans, "exit": p.returncode,
            "stdout": p.stdout.hex(), "stderr": p.stderr.decode(errors="backslashreplace").strip()}


def main():
    p = argparse.ArgumentParser()
    for key in ("repo", "tool", "objcopy", "out"):
        p.add_argument("--" + key, required=True, type=Path)
    a = p.parse_args()
    a.out.mkdir(exist_ok=False)
    record = {"binary": sha(a.tool.read_bytes()), "objcopy": sha(a.objcopy.read_bytes()), "cases": {}}
    seeds = {"le64": "no-rpath-prebuild/no-rpath-amd64", "be64": "endianness/ppc64/main",
             "le32": "no-rpath-prebuild/no-rpath-i386", "be32": "no-rpath-prebuild/no-rpath-powerpc"}
    source = a.repo / "tests" / seeds["le64"]
    debug = a.out / "objcopy-amd64.debug"
    before = sha(source.read_bytes())
    subprocess.run([a.objcopy, "--only-keep-debug", source, debug], check=True)
    assert sha(source.read_bytes()) == before
    record["cases"]["objcopy-amd64"] = observe(a.tool, debug)
    for arch, seed in seeds.items():
        for case in ("zero", "zero-unaligned", "partial-first", "one-no-null", "one-plus-byte", "pool-zero",
                     "ignored-after-stop", "ignored-other-name", "bad-second-needed"):
            e = Elf((a.repo / "tests" / seed).read_bytes())
            headers = dict(section_names(e))
            _, off, size, _, dyn = headers[".dynamic"]
            _, _, _, _, pool = headers[".dynstr"]
            wide = e.w == 8
            if case == "pool-zero":
                e.put(pool + (32 if wide else 20), 0)
            elif case in {"ignored-after-stop", "ignored-other-name", "bad-second-needed"}:
                value = next(v for t, v, _ in e.rows(off, size) if t == 1)
                invalid = headers[".dynstr"][2] + 9
                tail = {"ignored-after-stop": [(0, 0), (1, invalid)],
                        "ignored-other-name": [(14, invalid), (0, 0)],
                        "bad-second-needed": [(1, invalid), (0, 0)]}[case]
                rows = [(1, value), *tail]
                placed = (len(e.b) + e.w - 1) // e.w * e.w
                e.b.extend(bytes(placed - len(e.b)))
                for tag, val in rows:
                    e.b.extend(tag.to_bytes(e.w, e.order) + val.to_bytes(e.w, e.order))
                e.put(dyn + (24 if wide else 16), placed)
                e.put(dyn + (32 if wide else 20), len(rows)*e.w*2)
            else:
                rows = list(e.rows(off, size))
                needed_pos = next(p for t, _, p in rows if t == 1)
                # Put the span origin at a real NEEDED row without a following physical DT_NULL.
                e.put(dyn + (24 if wide else 16), needed_pos + int(case == "zero-unaligned"))
                count = {"zero": 0, "zero-unaligned": 0, "partial-first": e.w*2-1,
                         "one-no-null": e.w*2, "one-plus-byte": e.w*2+1}[case]
                e.put(dyn + (32 if wide else 20), count)
            target = a.out / (arch + "-" + case)
            target.write_bytes(e.b)
            record["cases"][arch + "/" + case] = observe(a.tool, target)
    (a.out / "results.json").write_text(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    main()
