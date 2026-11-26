"""Compare a fitting RUNPATH write with the names used to select ELF sections."""
import argparse
import hashlib
import json
import os
import struct
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[3]
SOURCE = ROOT / ("research/design-audit/architecture-reassessment/shared-format-construction/"
                 "actual-run-bridge/owner-view-fixtures/null-row-zero/source.so")
SELECTED = "eb1cdf44005615de2a39983357e77b4baad186c2dee33a7da15154ed54c82142"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def observe(data):
    ph, sh = struct.unpack_from("<QQ", data, 32)
    pstride, pn, sstride, sn, labels = struct.unpack_from("<HHHHH", data, 54)
    programs = [struct.unpack_from("<IIQQQQQQ", data, ph + i*pstride) for i in range(pn)]
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, sh + i*sstride) for i in range(sn)]
    names = sections[labels]
    def string(table, start):
        return table[start:table.index(0, start)].decode()
    labels = data[names[4]:names[4] + names[5]]
    dynamic, = [p for p in programs if p[0] == 2]
    rows = {}
    for pos in range(dynamic[2], dynamic[2] + dynamic[5], 16):
        tag, value = struct.unpack_from("<QQ", data, pos)
        if tag == 0:
            break
        rows[tag] = (pos + 8, value)
    addr, length = rows[5][1], rows[10][1]
    load, = [p for p in programs if p[0] == 1 and p[3] <= addr and addr + length <= p[3] + p[5]]
    pos = load[2] + addr - load[3]
    word, index = rows[29]
    return ([string(labels, s[0]) for s in sections], string(data[pos:pos+length], index), word, index, pos,
            next(s[0] for s in sections if s[1] == 6), (pos,length) == (names[4],names[5]))


def call(file):
    child = subprocess.run([sys.executable, "-c", "import ctypes,sys; print(ctypes.CDLL(sys.argv[1]).answer())", file],
                           cwd=file.parent, env={"PATH": os.defpath, "LC_ALL": "C"}, capture_output=True, check=True)
    return int(child.stdout)


def run(work, editor, require_success, upstream):
    original = SOURCE.read_bytes()
    assert digest(original) == "8bd245f9a97429ed37b754ed019e5335369893df60b76612bf4ee5833b2a81f1"
    labels, _, word, _, _, shared, same_pool = observe(original)
    assert same_pool
    (work/"dep.ver").write_text("V1 { global: dep; local: *; };\n")
    for directory, value in [("versions", 31), ("new", 79), (".dynamic", 31), (".z", 79)]:
        dest = work/directory
        dest.mkdir()
        subprocess.run(["cc", "-shared", "-fPIC", "-nostdlib", "-Wl,-soname,libdep.so",
                        "-Wl,--version-script=" + str(work/"dep.ver"), "-x", "c", "-", "-o", dest/"libdep.so"],
                       input=f"int dep(void) {{ return {value}; }}".encode(), check=True)
    fingerprint = digest(editor.read_bytes())
    print(json.dumps({"editor_sha256": fingerprint, "original_sha256": digest(original), "section_names": labels}))
    for overlaps, target in [(False, "$ORIGIN/new"), (True, ".z")]:
        data = bytearray(original)
        if overlaps:
            struct.pack_into("<Q", data, word, shared)
        source, one_write, published = (work/name for name in ["source.so", "one-write.so", "published.so"])
        source.write_bytes(data)
        before, old, _, index, pool, _, _ = observe(data)
        assert before == labels and call(source) == 65
        start = pool + index
        end = data.index(0, start)
        name = target.encode()
        assert len(name) < end - start
        data[start:end] = name + b"\0" + b"X" * (end-start-len(name)-1)
        one_write.write_bytes(data)
        after, wanted, fresh_word, fresh_index, *_ = observe(data)
        changed = [(i, a, b) for i, (a,b) in enumerate(zip(before, after, strict=True)) if a != b]
        assert changed == ([(14, ".dynamic", ".z")] if overlaps else [])
        assert (wanted, fresh_word, fresh_index, call(one_write)) == (target, word, index, 113)
        published.write_bytes(b"previous publication")
        proc = subprocess.run([editor, "--set-rpath", target, "--output", published, source], capture_output=True)
        printed = work/"print-and-set.so"
        printed.write_bytes(b"previous publication")
        query = subprocess.run([editor, "--print-rpath", "--set-rpath", target,
                                "--output", printed, source], capture_output=True)
        assert proc.stdout == b"" and query.stdout == old.encode() + b"\n"
        assert query.returncode == proc.returncode and printed.read_bytes() == published.read_bytes()
        if fingerprint == SELECTED:
            assert proc.returncode == 1
        if require_success:
            assert proc.returncode == 0, proc.stderr
        final = None
        if proc.returncode:
            assert published.read_bytes() == b"previous publication"
        else:
            final_labels, final_path, _, final_index, origin, *_ = observe(published.read_bytes())
            assert final_labels == (after if upstream else before)
            assert final_path == target and call(published) == 113
            assert call(printed) == 113
            fresh = subprocess.run([editor, "--print-rpath", published], capture_output=True)
            if overlaps and upstream:
                assert fresh.returncode == 1 and b"cannot find section '.dynamic'" in fresh.stderr
            else:
                assert fresh.returncode == 0 and fresh.stdout == target.encode() + b"\n"
            final = dict(index=final_index, pool=origin, dynamic_label=final_labels[14],
                         next_print=fresh.returncode, sha256=digest(published.read_bytes()))
        print(json.dumps({"index": index, "old": old, "new": target, "word": word,
                          "source_sha256": digest(source.read_bytes()), "one_write_sha256": digest(data),
                          "changed_sections": changed, "calls": [65, 113], "command_exit": proc.returncode,
                          "printed_before": old, "publication": final, "command_stderr": proc.stderr.decode().strip()}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--editor", type=Path, default=ROOT/"theory/.lake/build/bin/patchelf-theory")
    parser.add_argument("--require-success", action="store_true")
    parser.add_argument("--upstream", action="store_true", help="check pinned upstream's in-place section-name result")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="elf-shared-labels-") as directory:
        run(Path(directory), args.editor.resolve(), args.require_success or args.upstream, args.upstream)
