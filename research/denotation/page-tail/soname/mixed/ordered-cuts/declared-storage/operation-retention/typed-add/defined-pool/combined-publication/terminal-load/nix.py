"""Feed genuine AArch64 Nix reference fixtures to the ordinary integrated editor."""

from pathlib import Path
import gzip, hashlib, json, os, runpy, struct, subprocess as sp, sys

fixture, work, scanner = map(lambda p: Path(p).resolve(), sys.argv[1:])
lib = runpy.run_path(str(fixture / "replay.py"))
old, store, key = map(lib.get, ["old", "store", "key"])
w = work / "nix"
sha = lambda z: hashlib.sha256(z).hexdigest()
assert sha(scanner.read_bytes()) == lib["SCANNER"]
registered = sp.check_output(
    ["nix-store", "--query", "--hash", store], text=True
).strip()
expected = json.load(gzip.open(fixture / "results.json.gz"))
m = expected["cases"]
results = {}


def observation(path, va, off, width, tail, n):
    b = path.read_bytes()
    elf = lib["Elf"](b)
    pool = elf.sh[b".dynstr"][1]
    native = json.loads(
        sp.check_output(
            [
                sys.executable,
                fixture / "replay.py",
                "--observe",
                path,
                str(va),
                str(tail),
                str(n),
            ]
        )
    )
    nar = sp.check_output(["nix-store", "--dump", path])
    refs = sp.check_output([scanner, path, Path(store).name], text=True).splitlines()
    assert nar.count(key) == b.count(key) and refs == (
        [Path(store).name] if b.count(key) else []
    ), (refs, b.count(key))
    return dict(
        sha=sha(b),
        path=native["path"],
        answer=native["answer"],
        returned=native["nativeBytes"],
        spans=native["mappings"],
        postNull=native["sourcePostNull"],
        fixedPoolContains=lib["literal"] in b[off : off + width],
        activePoolContains=lib["literal"] in b[pool[4] : pool[4] + pool[5]],
        fileHashCount=b.count(key),
        narCount=nar.count(key),
        references=refs,
    )


for split in [False, True]:
    _, _, _, watch = lib["make"](w, 0, split)
    raw, off, width, va = lib["make"](w, watch, split)
    prior = "cross" if split else "one"
    model = lib["Elf"](raw)
    dynamic = model.ph[model.which(2)]
    stop = next(
        i + 16
        for i in range(0, dynamic[5] - 15, 16)
        if struct.unpack_from("<Q", raw, dynamic[2] + i)[0] == 0
    )
    tail, n = dynamic[3] + stop, dynamic[5] - stop
    _, image = lib["image"](raw, lib["TEST"], old_spelling=lib["literal"])
    rows = [(prior + "-source", raw, "/x", prior + "-rebacked")]
    if not split:
        alias, _ = lib["image"](raw, lib["TEST"], "moved", old_spelling=lib["literal"])
        rows.append(("one-alias-original", alias, "/x", "one-alias-moved"))
    else:
        separated = lib["split_file"](image, va)
        rows.extend(
            [
                ("cross-split", separated, "/x", "cross-split"),
                ("cross-split-edit", separated, "/y", None),
            ]
        )
    for name, blob, path, proposed in rows:
        src = w / (name + ".in")
        dest = w / (name + ".out")
        src.write_bytes(blob)
        dest.write_bytes(b"SENT")
        tag = name if name != "cross-split-edit" else "cross-split"
        assert sha(blob) == m[tag]["sha"], tag
        before = observation(src, va, off, width, tail, n)
        mtime = dest.stat().st_mtime_ns
        run = sp.run(
            [work / "vm-case", "--set-rpath", path, "--output", dest, src],
            env=dict(os.environ, LEAN_PATH=str(work / "lib")),
            capture_output=True,
            text=True,
        )
        result = dict(
            source=before,
            request=path,
            exit=run.returncode,
            stdout=run.stdout,
            stderr=run.stderr,
        )
        if run.returncode:
            assert dest.read_bytes() == b"SENT" and mtime == dest.stat().st_mtime_ns
            result["untouchedDestination"] = True
        else:
            out = observation(dest, va, off, width, tail, n)
            result["output"] = out
            result["identicalSuppliedWitness"] = (
                m[proposed]["sha"] == out["sha"] if proposed else None
            )
            assert (
                out["returned"] == key.hex()
                and out["path"] == path
                and out["answer"] == 47
            )
        assert src.read_bytes() == blob
        results[name] = result
(w / "results.json").write_text(
    json.dumps(
        dict(registered=registered, scanner=lib["SCANNER"], cases=results), indent=2
    )
)
