"""Replay against explicit SDK bin directories. Everything built lives in a temporary directory."""
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"],
                                    cwd=HERE, text=True).strip())
COMMIT = "1621f48b80cfb7032170476f48c108aba22ed255"
BATT = "https://github.com/leanprover-community/batteries"

def run(args, cwd, env, expect=True):
    p = subprocess.run(args, cwd=cwd, env=env, capture_output=True, text=True)
    if (p.returncode == 0) != expect:
        raise RuntimeError(f"{args}: exit {p.returncode}\n{p.stdout}\n{p.stderr}")
    return p.stdout + p.stderr

def materialize(path, rev, batteries, env):
    path.mkdir()
    with subprocess.Popen(["git", "-C", ROOT, "archive", COMMIT, "editor"], stdout=subprocess.PIPE) as archive:
        with tarfile.open(fileobj=archive.stdout, mode="r|") as tar:
            tar.extractall(path, filter="data")
        assert archive.wait() == 0
    p = path / "editor/proofs/.lake/packages/batteries"
    p.parent.mkdir(parents=True)
    run(["git", "init", "-q", p], path, env)
    run(["git", "remote", "add", "origin", BATT], p, env)
    run(["git", "fetch", "--no-tags", "--depth=1", batteries, rev], p, env)
    run(["git", "checkout", "-q", "--detach", rev], p, env)

def register_types(proofs, env, path):
    src = (proofs / "Audit.lean").read_text()
    i = src.index("  for root in roots ++")
    j = src.index(" do\n", i)
    script = src[:i] + "  let all := " + src[i+len("  for root in "):j] + """
  let mut data := ""
  for name in all do
    let info ← getConstInfo name
    data := data ++ s!"{name}\\t{repr info.type}\\n"
  IO.FS.writeFile """ + f'"{path}/types" data\n'
    probe = path / "RootTypes.lean"
    probe.write_text(script)
    run(["lake", "env", "lean", probe], proofs, env)
    return (path / "types").read_text()

def cases(log, name):
    return set(re.findall(r"^case (" + name + r"[0-9]+)\b", log, re.M))

def build(work, side, sdk, batteries):
    rc = side == "437"
    rev = "87486d547af639cb39c01f0d2f8025aa47d7dde1" if rc else "4af7237d146261353907b06a01b6f3fc06cfa067"
    sdk_commit = "0b77e12952ad39077d80d8bd6b66d601f225c321" if rc else "b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a"
    env = os.environ | {"PATH": str(sdk) + os.pathsep + os.environ["PATH"]}
    assert sdk_commit in run(["lean","--version"], work, env)
    path = work / side
    materialize(path, rev, batteries, env)
    editor = path / "editor"
    proofs = editor / "proofs"
    if rc:
        run(["git","apply",HERE/"migrate.patch"], path, env)
    run(["lake","build","patchelf"], editor, env)
    run(["lake","build"], proofs, env)
    types = register_types(proofs, env, path)
    run(["git","apply",HERE/"core.patch"], path, env)
    run(["lake","env","lean","-DwarningAsError=true","Published.lean"],proofs,env)
    run(["git","apply","-R",HERE/"core.patch"], path, env)
    run(["git","apply",HERE/(side+".patch")], path, env)
    run(["lake","build"], proofs, env)
    run(["lake","env","leanchecker","--fresh","Audit"], proofs, env)
    assert types == register_types(proofs, env, path)
    published = (proofs/"Published.lean").read_text()
    source = published.split("private theorem optsCache",1)[0]
    for join in ("-jp","+jp"):
        name = path/"Goals.lean"
        name.write_text(source.replace("+jp",join).replace("  all_goals simp_all","  trace_state\n  all_goals simp_all"))
        trace = run(["lake","env","lean","-DwarningAsError=true",name],proofs,env)
        assert len(cases(trace,"vc")) == (6 if rc else 7)
    if rc:
        name = path/"Nested.lean"
        name.write_text(source.split("theorem Editor.ResolutionCache.build_same",1)[0]
                        + "theorem nested" + (HERE/"nested.in").read_text())
        trace = run(["lake","env","lean",name],proofs,env,False)
        assert len(cases(trace,"inv")) == 2 and len(cases(trace,"vc")) == 11
    return types, editor

if __name__ == "__main__":
    old, rc, batteries = sys.argv[1:]
    with tempfile.TemporaryDirectory(prefix="patchelf-cache-vc-") as tmp:
        work = Path(tmp)
        a, old_editor = build(work,"436",Path(old).resolve(),batteries)
        b, rc_editor = build(work,"437",Path(rc).resolve(),batteries)
        assert len(re.findall(r"^[\w.]+\t", a, re.M)) == 33
        assert a.split() == b.replace("`ST.Internal.Void ", "`Void ").split()
        print(run([sys.executable, HERE/"package.py", work/"package", old_editor,
                   old_editor/".lake/build/bin/patchelf",rc_editor/".lake/build/bin/patchelf"],
                  work,os.environ))
