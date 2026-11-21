"""Replay the finite upstream cases against the hash-pinned binary and ELF fixture."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import struct
import subprocess
import tempfile

REV = "2b4b49d36b62690860414dd127f567be4f1f3208"
FIXTURE = "tests/no-rpath-prebuild/no-rpath-amd64"
CXX = "48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261"
SOURCE = "3ed3dff4c954840aa31df3d4432c49ca29504ac8bffc9f0e47f9f9f826ce8b07"


def dynamic(file):
    data = file.read_bytes()
    assert data[:6] == b"\x7fELF\x02\x01"
    start, = struct.unpack_from("<Q", data, 40)
    stride, count = struct.unpack_from("<HH", data, 58)
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, start + i * stride) for i in range(count)]
    dyn, = [s for s in sections if s[1] == 6]
    names = sections[dyn[6]]
    pool = data[names[4]:names[4] + names[5]]
    rows = []
    for off in range(dyn[4], dyn[4] + dyn[5], 16):
        tag, idx = struct.unpack_from("<qQ", data, off)
        if tag == 0:
            break
        if tag in (1, 15, 29):
            rows.append((tag, pool[idx:pool.index(0, idx)].decode("ascii"), idx, off))
    return rows, pool


def run(repo, editor, work):
    def invoke(*args):
        return subprocess.check_output([editor, *args], cwd=work)

    def edit(source, dest, *args):
        target = work / dest
        invoke(*args, "--output", target, source)
        return target

    def names(file):
        return [(tag, name) for tag, name, _, _ in dynamic(file)[0]]

    def prints(file):
        return [invoke(opt, file).decode().splitlines() for opt in ("--print-needed", "--print-rpath")]

    main = work / "main"
    main.write_bytes(subprocess.check_output(["git", "-C", repo, "show", REV + ":" + FIXTURE]))
    assert sha256(main.read_bytes()).hexdigest() == SOURCE
    path = ("--set-rpath", "$ORIGIN/a")
    add = ("--add-needed", "libfoo.so")
    pd = edit(edit(main, "path", *path), "path-add", *add)
    dp = edit(edit(main, "add", *add), "add-path", *path)
    both = edit(main, "both", *add, *path)
    assert prints(pd) == prints(dp) == prints(both) == [["libfoo.so", "libc.so.6"], ["$ORIGIN/a"]]
    assert names(pd) == names(both) == [(1, "libfoo.so"), (29, "$ORIGIN/a"), (1, "libc.so.6")]
    assert names(dp) == [(29, "$ORIGIN/a"), (1, "libfoo.so"), (1, "libc.so.6")]

    duplicate = work / "duplicate-path"
    raw = bytearray(pd.read_bytes())
    first_row = dynamic(pd)[0][0]
    assert first_row[:2] == (1, "libfoo.so")
    struct.pack_into("<q", raw, first_row[3], 29)
    duplicate.write_bytes(raw)
    assert prints(duplicate)[1] == ["$ORIGIN/a"]
    forced = edit(duplicate, "forced-duplicate", "--force-rpath", *path)
    assert names(forced) == [(29, "libfoo.so"), (15, "$ORIGIN/a"), (1, "libc.so.6")]
    assert prints(forced)[1] == ["libfoo.so"]

    lib = work / "lib"
    lib.mkdir()
    (lib / "libc.so.6").write_bytes(main.read_bytes())
    base = edit(main, "shrink-source", "--set-rpath", str(lib))
    rename = ("--replace-needed", "libc.so.6", "libfuture.so")
    first = edit(base, "shrink-first", *rename, "--shrink-rpath")
    last = edit(edit(base, "renamed", *rename), "shrink-last", "--shrink-rpath")
    assert prints(first) == [["libfuture.so"], [str(lib)]]
    assert prints(last) == [["libfuture.so"], [""]]

    old = "$ORIGIN/libfoo.so"
    new = "$ORIGIN/libnew.so"
    src = edit(main, "alias", "--set-rpath", old)
    rows, _ = dynamic(src)
    need, = [r for r in rows if r[0] == 1]
    p, = [r for r in rows if r[0] == 29]
    data = bytearray(src.read_bytes())
    struct.pack_into("<Q", data, need[3] + 8, p[2] + len("$ORIGIN/"))
    src.write_bytes(data)
    assert prints(src) == [["libfoo.so"], [old]]
    replace = ("--replace-needed", "libfoo.so", "libother.so")
    change = ("--set-rpath", new)
    pr = edit(edit(src, "changed-path", *change), "path-rename", *replace)
    rp = edit(edit(src, "changed-name", *replace), "rename-path", *change)
    assert prints(pr) == prints(rp) == [["libother.so"], [new]]
    token = old.encode() + b"\0"
    obsolete = [token in dynamic(f)[1] for f in (pr, rp)]
    assert obsolete == [True, False], obsolete
    return dict(upstream=CXX, source=SOURCE, create_then_add=names(pd), add_then_create=names(dp),
                force_duplicate_print=prints(forced)[1], shrink_then_rename_keeps_directory=True, rename_then_shrink_keeps_directory=False,
                shared_terminator_old_path_in_linked_pool=obsolete)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("editor", type=Path)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[3])
    args = parser.parse_args()
    assert sha256(args.editor.read_bytes()).hexdigest() == CXX
    with tempfile.TemporaryDirectory(dir=Path(__file__).resolve().parent) as temporary:
        print(json.dumps(run(args.repo, args.editor.resolve(), Path(temporary)), indent=2))
