"""Reopen SHA-bound ELF files, run the installed Nix scanner, and compare the actual NAR."""
import gzip
import hashlib
import json
import os
from pathlib import Path
import sqlite3
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

q, files, frame, cli, output = map(Path, sys.argv[1:])
key = "0123456789abcdfghijklmnpqrsvwxyz"
old = key + "-oldlib"
decoy = "zzzzzzzzzzzzzzzzzzzzzzzzzzzzzzzz-decoy"
library = "llaxmad0fxwg9a2izaw7bid76lnrnqcl-nix-store-pgo-2.36.0pre"
env = {**os.environ, "NIX_REMOTE": "dummy://"}
sha = lambda data: hashlib.sha256(data).hexdigest()
cases = json.loads(gzip.decompress((q / "cases.json.gz").read_bytes()))
observations = json.loads((q / "store-observations.json").read_text())["rows"]


def scan(path, candidates):
    with TemporaryDirectory() as tmp:
        nar = Path(tmp) / "archive"
        result = subprocess.check_output([frame, path, nar, "4096", *candidates], env=env, text=True)
        found = {"raw": [], "nar": []}
        for line in result.splitlines():
            kind, name = line.split()
            found[kind].append(name)
        data = nar.read_bytes()
        assert data == subprocess.check_output([cli.with_name("nix-store"), "--store", "dummy://", "--dump", path], env=env)
        return {**found, "narBytes": len(data), "narSHA256": sha(data)}


def observe(b):
    start = struct.unpack_from("<I", b, 32)[0]
    width, count = struct.unpack_from("<HH", b, 46)
    sections = list(struct.iter_unpack("<10I", b[start:start + width * count]))
    sym, = [s for s in sections if s[1] == 2]
    pool = sections[sym[6]]
    index = struct.unpack_from("<I", b, sym[4] + 7 * sym[9])[0]
    return {"hash": b.count(key.encode()), "path": b.count(("/nix/store/" + old).encode()),
            "symbol7": b[pool[4] + index:pool[4] + pool[5]].split(b"\0", 1)[0].decode()}


rows = {}
for case in cases["runs"]:
    if case["group"] != "store":
        continue
    label, source = case["label"], case["source"]
    for i, (folder, name, digest) in enumerate([
        ("source", source, cases["source"][source]["sha"]), ("old", label, case["old"][2]),
        ("new-output", label, case["new"][2]), ("upstream", label, case["upstream"][0])
    ]):
        ident = folder + "/" + name
        path = files / ident
        b = path.read_bytes()
        assert sha(b) == digest
        measured = observe(b)
        assert measured == observations[label][i]
        if ident in rows:
            continue
        actual = scan(path, [old, decoy])
        assert actual["nar"] == actual["raw"] == ([old] if measured["hash"] else [])
        rows[ident] = {"sha256": digest, **measured, **actual}
assert len(rows) == 78
restricted = scan(files / "old/short-free-24", [decoy])
assert not restricted["nar"] and not restricted["raw"]
registered = scan(cli, [old, decoy, library])
assert registered["nar"] == registered["raw"] == [library]
with sqlite3.connect("file:/nix/var/nix/db/db.sqlite?mode=ro", uri=True) as db:
    def present(name):
        return bool(db.execute("select exists(select 1 from ValidPaths where path=?)", ("/nix/store/"+name,)).fetchone()[0])
    owner = cli.parent.parent.name
    edge = bool(db.execute("select exists(select 1 from Refs r join ValidPaths f on f.id=r.referrer join ValidPaths t on t.id=r.reference where f.path=? and t.path=?)", ("/nix/store/"+owner, "/nix/store/"+library)).fetchone()[0])
    assert present(owner) and present(library) and edge and not present(old)
    control = {"owner": owner, "target": library, "registeredEdge": edge, "syntheticRegistered": present(old), "ownerExecutable": str(cli), "exeSHA256": sha(cli.read_bytes()), **registered}
output.write_text(json.dumps({"files": rows, "excludedCandidate": restricted, "registeredControl": control}, sort_keys=True, indent=2) + "\n")
