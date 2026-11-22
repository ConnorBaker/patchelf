"""Rebind the three affected modules from the already authenticated a98d parent."""

from pathlib import Path
import os, hashlib, json, gzip, subprocess, sys

work, parent, sdk, repo, packet = map(lambda p: Path(p).resolve(), sys.argv[1:])
base = packet.parent
prior = json.loads((base / "bindings.json").read_bytes())
roster = json.load(gzip.open(base.parent / "original-resources/inputs.json.gz"))[
    "modules"
]
for n, row in prior["changed"].items():
    roster[n] = {
        "source": row["source"],
        "facets": row["facets"],
        "direct": row["imports"],
    }
candidate = "7a42dc63f01d38cd2071615a70e5900da80a5789"
order = ["Patchelf.Elf.RebackPath", "Patchelf.CLI.Flags", "Patchelf.Main"]
prefix = work / "lib"
prefix.mkdir()
src = work / "src"
src.mkdir()
env = dict(
    os.environ,
    LEAN_PATH=str(prefix),
    PATH=str(sdk) + os.pathsep + os.environ.get("PATH", ""),
)


def sha(blob):
    return hashlib.sha256(blob).hexdigest()


def git(ref, path):
    return subprocess.check_output(["git", "-C", repo, "show", ref + ":lean/" + path])


def counts(raw):
    return len(raw.splitlines()), sum(bool(s.strip()) for s in raw.splitlines())


assert (
    sha((sdk / "lean").read_bytes())
    == "e215cbe9eab0914b49761e9e486d388e2e701cf876d1079d1ba733c48edb2d7b"
)
assert json.loads((parent / "receipt.json").read_bytes()) == prior
total, nb, edges = (prior[k] for k in ["physical", "nonblank", "imports"])
for name, row in roster.items():
    f = name.replace(".", "/")
    if name.startswith("Patchelf."):
        old = git(prior["product"], f + ".lean")
        new = git(candidate, f + ".lean")
        assert sha(old) == row["source"]
        assert old == new or name in order
    assert name in order or not set(row["direct"]).intersection(order)
    for ext, digest in row["facets"].items():
        donor = parent / "lib" / (f + ext)
        assert sha(donor.read_bytes()) == digest
        if name not in order:
            dest = prefix / (f + ext)
            dest.parent.mkdir(parents=True, exist_ok=True)
            os.link(donor, dest)
changed = {}
(work / "version").write_bytes(
    subprocess.check_output(["git", "-C", repo, "show", candidate + ":version"])
)
for name in order:
    f = name.replace(".", "/")
    b = git(candidate, f + ".lean")
    dest = src / (f + ".lean")
    dest.parent.mkdir(exist_ok=True, parents=True)
    dest.write_bytes(b)
    old = git(prior["product"], f + ".lean") if name in roster else b""
    size, nonblank = counts(b)
    prev, blank = counts(old)
    total += size - prev
    nb += nonblank - blank
    out = prefix / (f + ".olean")
    out.parent.mkdir(exist_ok=True, parents=True)
    subprocess.run(
        [sdk / "lean", "-DwarningAsError=true", "-o", out, f + ".lean"],
        cwd=src,
        env=env,
        check=True,
    )
    raw = subprocess.check_output(
        [sdk / "lean", "--deps", f + ".lean"], cwd=src, env=env, text=True
    ).splitlines()
    direct = sorted(
        ".".join(Path(x).relative_to(prefix).with_suffix("").parts)
        for x in raw
        if Path(x).is_relative_to(prefix)
    )
    assert all(n in roster or n in order for n in direct)
    subprocess.run(
        [sdk / "leanchecker", name], cwd=src, env=env, check=True, capture_output=True
    )
    changed[name] = dict(
        source=sha(b),
        direct=direct,
        facets={
            k: sha((prefix / (f + k)).read_bytes())
            for k in roster["Patchelf.Main"]["facets"]
        },
    )
    edges += len(direct) - len(roster.get(name, {}).get("direct", []))
report = dict(
    product=candidate,
    base=prior["product"],
    modules=len(set(roster) | set(order)),
    physical=total,
    nonblank=nb,
    imports=edges,
    changed=changed,
)
(work / "bindings.json").write_text(json.dumps(report, indent=2) + "\n")
print(report["modules"], total, nb, edges, flush=True)
