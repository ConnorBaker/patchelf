from pathlib import Path
import sys, subprocess as sp, json, gzip, os, hashlib

d, r, sdk, repo, cli = map(lambda p: Path(p).resolve(), sys.argv[1:])
commit = "a98d3657dfa9805a0dbf4bd4bbad47e9d58373b3"
original = json.load(gzip.open(r / "original-resources/inputs.json.gz"))
m = original["modules"]
base = original["source"]
changed = {"Patchelf.Elf.InitialLoadTail", "Patchelf.CLI.Flags", "Patchelf.Main"}
u = d / "lib"
src = d / "src"
src.mkdir(exist_ok=True)
u.mkdir(exist_ok=True)
sha = lambda z: hashlib.sha256(z).hexdigest()
env = dict(
    os.environ, LEAN_PATH=str(u), PATH=str(sdk) + ":" + os.environ.get("PATH", "")
)
assert (
    sha((sdk / "lean").read_bytes())
    == json.load(gzip.open(d / "base.json.gz"))["sdk"]["lean"]
)
assert original["sdk"] == sha((sdk / "lean").read_bytes())
assert (
    sha((d / "base.json.gz").read_bytes())
    == "06064f162625b6bafadb852bf13729f04842e87ae530748f11601e78e57dc851"
)
assert (
    sha((r / "original-resources/inputs.json.gz").read_bytes())
    == "5c1d6454e1f882ceba5d13df543af78a16e0a542a8c05756c0ed0961e3cc328d"
)
out = {}
total = nonblank = edges = 0
for n, row in m.items():
    path = Path(*n.split("."))
    p = str(path) + ".lean"
    isCli = n.startswith("Cli.")
    raw = sp.check_output(
        [
            "git",
            "-C",
            cli if isCli else repo,
            "show",
            (original["Cli"] + ":" + p if isCli else base + ":lean/" + p),
        ]
    )
    assert sha(raw) == row["source"]
    next = (
        raw
        if isCli
        else sp.check_output(["git", "-C", repo, "show", commit + ":lean/" + p])
    )
    if next != raw or set(row["direct"]) & changed:
        assert n in changed
    if n in changed:
        f = src / p
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_bytes(next)
    for ext, h in row["facets"].items():
        donor = d / "old" / (str(path) + ext)
        assert sha(donor.read_bytes()) == h
        if n not in changed:
            dest = u / (str(path) + ext)
            dest.parent.mkdir(parents=True, exist_ok=True)
            if dest.exists():
                assert sha(dest.read_bytes()) == h
            else:
                os.link(donor, dest)
    total += len(next.splitlines())
    nonblank += sum(bool(x.strip()) for x in next.splitlines())
    edges += len(row["direct"])
(d / "version").write_bytes(
    sp.check_output(["git", "-C", repo, "show", commit + ":version"])
)
for n in ["Patchelf.Elf.InitialLoadTail", "Patchelf.CLI.Flags", "Patchelf.Main"]:
    p = str(Path(*n.split(".")))
    target = u / (p + ".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    sp.run(
        [sdk / "lean", "-DwarningAsError=true", "-o", target, p + ".lean"],
        env=env,
        cwd=src,
        check=True,
    )
    deps = sp.check_output(
        [sdk / "lean", "--deps", p + ".lean"], env=env, cwd=src, text=True
    ).splitlines()
    imports = sorted(
        ".".join(Path(a).relative_to(u).with_suffix("").parts)
        for a in deps
        if Path(a).is_relative_to(u)
    )
    assert imports == sorted(
        m[n]["direct"]
        + (
            ["Patchelf.Elf.ProgramReadRole"]
            if n == "Patchelf.Elf.InitialLoadTail"
            else []
        )
    )
    edges += len(imports) - len(m[n]["direct"])
    out[n] = dict(
        source=sha((src / (p + ".lean")).read_bytes()),
        imports=imports,
        facets={x: sha((u / (p + x)).read_bytes()) for x in m[n]["facets"]},
    )
result = dict(
    product=commit,
    donor=base,
    roster=sha((r / "original-resources/inputs.json.gz").read_bytes()),
    physical=total,
    nonblank=nonblank,
    modules=len(m),
    imports=edges,
    changed=out,
)
(d / "receipt.json").write_text(json.dumps(result, indent=2))
print(total, nonblank, len(m), edges, flush=True)
