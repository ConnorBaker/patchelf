"""Vary the three selectable string pools separately, retaining source PT_DYNAMIC."""
import argparse
import json
from pathlib import Path
import subprocess
from replay import Elf, sha


def make(seed, case):
    e = Elf(seed)
    wide = e.w == 8
    headers = list(e.sections())
    names_index = e.get(62 if wide else 50, 2)
    _, pos, size, _, _ = headers[names_index]
    shstr = e.b[pos:pos + size]

    def section_name(h):
        start = e.get(h[4], 4)
        return bytes(shstr[start:shstr.index(0, start)])

    by_name = {section_name(h): (i, h) for i, h in enumerate(headers)}
    _, (kind, dynpos, dynsize, _, dyn) = by_name[b".dynamic"]
    assert kind == 6
    _, (kind, ppos, psize, _, pool) = by_name[b".dynstr"]
    assert kind == 3
    selected = [v for t, v, _ in e.rows(dynpos, dynsize) if t == 1]
    assert selected
    raw = e.b[ppos:ppos + psize]
    source_needed = e.semantic_needed(True)
    if case.startswith("nobits"):
        e.put(dyn + 4, 8, 4)
        if case == "nobits-unaligned":
            e.put(dyn + (24 if wide else 16), 1)
    if "link" in case or "triple" in case:
        i, (_, _, _, _, link) = by_name[b".comment"]
        e.put(link + 4, 3, 4)
        e.put(link + 8, 0)
        e.put(link + (24 if wide else 16), len(e.b))
        e.put(link + (32 if wide else 20), psize)
        e.put(link + (56 if wide else 36), 0)
        e.put(dyn + (40 if wide else 24), i, 4)
        copy = raw[:]
        copy[selected[0]] = ord("L")
        e.b.extend(copy)
    if "triple" in case:
        e.put(pool + (24 if wide else 16), len(e.b))
        copy = raw[:]
        copy[selected[0]] = ord("N")
        e.b.extend(copy)
    headers = list(e.sections())
    _, named = by_name[b".dynstr"]
    named = next(h for h in headers if h[4] == named[4])
    linked = headers[e.get(dyn + (40 if wide else 24), 4)]

    def read(h):
        _, off, size, _, _ = h
        pool = e.b[off:off + size]
        return [bytes(pool[v:pool.index(0, v)]).hex() for v in selected]

    assert e.semantic_needed(True) == source_needed
    return e.b, {"dynamic_kind": e.get(dyn + 4, 4), "named_pool": read(named),
                 "linked_pool": read(linked), "runtime": source_needed}


def main():
    p = argparse.ArgumentParser()
    for key in ("repo", "tool", "out"):
        p.add_argument("--" + key, type=Path, required=True)
    a = p.parse_args()
    a.out.mkdir(exist_ok=False)
    record = {"binary": sha(a.tool.read_bytes()), "cases": {}}
    for label, file in {"le64": "no-rpath-prebuild/no-rpath-amd64", "be64": "endianness/ppc64/main",
                        "le32": "no-rpath-prebuild/no-rpath-i386", "be32": "no-rpath-prebuild/no-rpath-powerpc"}.items():
        seed = (a.repo / "tests" / file).read_bytes()
        for case in ("original", "nobits", "nobits-unaligned", "link", "triple", "nobits-triple"):
            data, info = make(seed, case)
            target = a.out / (label + "-" + case)
            target.write_bytes(data)
            result = subprocess.run([a.tool, "--print-needed", target], capture_output=True)
            assert target.read_bytes() == data
            record["cases"][label + "/" + case] = {**info, "seed": sha(seed), "source": sha(data),
                "exit": result.returncode, "stdout": result.stdout.hex(),
                "stderr": result.stderr.decode(errors="backslashreplace").strip()}
    (a.out / "results.json").write_text(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    main()
