"""Run the published 48-script Automake driver on the version-table candidate, release and C++."""
from pathlib import Path
import argparse
import base64
import hashlib
import io
import json
import os
import re
import runpy
import shutil
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
MATRIX = ROOT / "research/compact-editor/raw-provider/nix-fixup/multiple/release-matrix"
DRIVER = MATRIX / "extent-fd0e939c8/ordinary.py"
SCRIPTS = DRIVER.with_name("ordinary-scripts.txt")
OLD = MATRIX / "view-dcf73c108"
COLLECT = runpy.run_path(str(MATRIX / "assignment-e19d4a52d/collect.py"))
digest, store, load = (COLLECT[k] for k in ("digest", "store", "load"))
UPSTREAM = "2b4b49d36b62690860414dd127f567be4f1f3208"
CANDIDATE = "89dc803f9bfdcdf737b3ab227461a6f0719ac4671f384e745b6234ab91be90d5"
SELECTED = "291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa"
TYPED = "0387d0b558d7cbe801139e43447b1f805d505750f35d6a527e297d84cffe6c0d"
VERSIONS = {CANDIDATE: (SELECTED, "disjoint.patch", 4), TYPED: (CANDIDATE, "shared-aux.patch", 6)}
BASE = "https://ports.ubuntu.com/ubuntu-ports/pool/main/"
INPUTS = (("zsh.tar.xz", "z/zsh/zsh_5.9.orig.tar.xz", "source"),
          ("ncurses.deb", "n/ncurses/libncurses-dev_6.4+20240113-1ubuntu2.2_arm64.deb", "ncurses"))
FIXTURES = "originals: $(check_PROGRAMS) $(check_DATA) $(check_SCRIPTS)\n"

def run(*argv, cwd, env=None):
    subprocess.run(argv, cwd=cwd, env=env, check=True, stdout=subprocess.DEVNULL)

def prepare(w, binary, selected, baseline):
    required_previous, _, _ = VERSIONS[digest(binary)]
    assert digest(selected)==required_previous
    shutil.copy(binary, w/"candidate")
    shutil.copy(selected, w/"selected")
    stock = w/"stock"
    stock.mkdir()
    archive = subprocess.check_output(["git","-C",ROOT,"archive",UPSTREAM])
    with tarfile.open(fileobj=io.BytesIO(archive)) as stream:
        stream.extractall(stock, filter="data")
    run("./bootstrap.sh", cwd=stock)
    run("./configure", cwd=stock)
    run("make","-j8",cwd=stock)
    shutil.copy(stock/"src/patchelf", w/"reference")
    (w/"fixtures.mk").write_text(FIXTURES)
    run("make","-j8","-C","tests","-f","Makefile","-f",w/"fixtures.mk","originals",cwd=stock)
    (w/"qa").mkdir()
    run("tar","cf",w/"qa/pristine.tar","tests",cwd=stock)
    stock.rename(w/"configured")
    for name, path, key in INPUTS:
        run("curl", "-fsSL", "-o", name, BASE+path, cwd=w)
        assert digest(w/name)==baseline["zsh"][key]
    run("dpkg-deb","-x","ncurses.deb","ncurses",cwd=w)
    (w/"ncurses/usr/lib/aarch64-linux-gnu/libtinfo.so.6").symlink_to("/usr/lib/aarch64-linux-gnu/libtinfo.so.6")
    run("tar","xf","zsh.tar.xz",cwd=w)
    shell = w/"zsh-5.9"
    flags = os.environ | {"CPPFLAGS": "-I"+str(w/"ncurses/usr/include"),
                           "LDFLAGS": "-L"+str(w/"ncurses/usr/lib/aarch64-linux-gnu")}
    run("./configure","--prefix="+str(w/"zsh"),"--with-tcsetpgrp",cwd=shell,env=flags)
    run("make","-j8",cwd=shell)
    run("make","-j8","install",cwd=shell)
    for profile in ("fixed","zsh"):
        run(sys.executable,"-B",DRIVER,w,ROOT,profile,w/"candidate",w/"selected",w/"reference",cwd=w)

def costs(w, patch, delta):
    revision = "392703b1941fe471ac03553830d08214620cf00a"
    def git(*args):
        return subprocess.check_output(["git", "-C", ROOT, *args]).decode()
    names = git("ls-tree", "-r", "--name-only", revision, "editor").splitlines()
    files = {p: git("show", revision+":"+p) for p in names if p.endswith(".lean")}
    changed = "editor/Editor/Versions.lean"
    with tempfile.TemporaryDirectory(dir=w) as cmp:
        src = Path(cmp)/changed
        src.parent.mkdir(parents=True)
        src.write_text(files[changed])
        run("git","apply",patch,cwd=cmp)
        files[changed] = src.read_text()
    modules = {p.removeprefix("editor/").removeprefix("proofs/").removesuffix(".lean").replace("/", "."): p for p in files}
    def closure(root):
        seen, todo = set(), [root]
        while todo:
            module = todo.pop()
            if module in seen:
                continue
            seen.add(module)
            for line in files[modules[module]].splitlines():
                if line.startswith("import "):
                    todo.extend(m for m in line[7:].split() if m in modules)
        return sum(len(files[modules[m]].splitlines()) for m in seen)
    ordinary, checked = closure("Main"), closure("Audit")
    registry = len(files[modules["Audit"]].splitlines())
    previous = json.loads((ROOT/"research/compact-editor/resolution-note/repeat/direct-named-path.json").read_text())["cost"]
    assert ordinary-previous["main_closure"] == delta
    assert checked-registry == ordinary+previous["product_proof_modules"]+previous["clients"]
    def physical(*paths):
        return sum(len(git("show",revision+":"+path).splitlines()) for path in paths)
    support = registry + physical("editor/proofs/check","editor/proofs/lakefile.toml","editor/proofs/lake-manifest.json")
    cpp, lake = physical("editor/Editor/output.cpp"), physical("editor/lakefile.lean")
    assert (cpp,lake,support)==(120,18,125)
    return {"ordinary":ordinary, "with_proofs":checked-registry, "with_audit_module":checked,
            "C":cpp, "Lake":lake, "audit_lines":registry, "direct_proof_package_support":support,
            "total_editor_and_direct_proof_package":checked-registry+cpp+lake+support}

def collect(w, dest, baseline):
    scripts = SCRIPTS.read_text().splitlines()
    assert digest(SCRIPTS)==baseline["ordinary_list"]["sha256"] and len(scripts)==len(set(scripts))==48
    assert digest(DRIVER)==baseline["runner"]["sha256"]
    assert digest(w/"fixtures.mk")==baseline["fixture_makefile"]
    native = {role:digest(w/name) for role,name in (("candidate","candidate"),("previous","selected"),("reference","reference"))}
    required_previous, patch_name, delta = VERSIONS[native["candidate"]]
    assert native["previous"]==required_previous
    patch=HERE.parent/"version-count"/patch_name
    reports, raw, differences = {}, {}, {}
    old_raw = load(OLD/"script-logs.json.gz")
    for profile in ("fixed","zsh"):
        reports[profile],raw[profile]={},{}
        for role in native:
            stem = "ordinary-"+profile+"-"+role
            report=json.loads((w/(stem+".json")).read_text())
            logs=load(w/(stem+".raw.json.gz"))
            assert report["native"]==native[role] and report["restored_source_blobs"]==105
            assert set(report["tests"])==set(scripts) and report["make_exit"]==0
            assert report["tests"]==baseline["results"][profile]["candidate"]["tests"]
            assert hashlib.sha256(base64.b64decode(logs["make.check.stdout"])).hexdigest()==report["automake_stdout_sha256"]
            for name,verdict in report["tests"].items():
                assert re.search(rb"^:test-result: "+verdict.encode()+rb"$",base64.b64decode(logs[name+".trs"]),re.M)
                assert logs[name+".trs"] == old_raw[profile]["candidate"][name+".trs"]
            reports[profile][role],raw[profile][role]=report,logs
        differences[profile]={}
        for peer in ("previous","reference"):
            def diagnostic(role, script):
                data=base64.b64decode(raw[profile][role][script+".log"])
                return [line for line in data.splitlines() if line.startswith(b"patchelf:")]
            differences[profile][peer]=[n for n in scripts if diagnostic("candidate",n)!=diagnostic(peer,n)]
    fixtures=COLLECT["manifest"](w/"qa/pristine.tar")
    old_fixtures=load(OLD/"fixtures.json.gz")
    inputs={"upstream":UPSTREAM,"runner":digest(DRIVER),"names":digest(SCRIPTS),
            "fixtures":len(fixtures),"identical_to_prior":sum(old_fixtures.get(k)==v for k,v in fixtures.items()),
            "shell":digest(w/"zsh/bin/zsh"),"zpty":digest(next((w/"zsh/lib").rglob("zpty.so"))),
            "zsh_source":digest(w/"zsh.tar.xz"),"ncurses":digest(w/"ncurses.deb"),
            "version_patch":digest(patch)}
    dest.mkdir(parents=True,exist_ok=True)
    store(dest/"fixtures.json.gz",fixtures)
    store(dest/"logs.json.gz",raw)
    store(dest/"ordinary.json.gz",{"inputs":inputs,"native":native,"reports":reports,"costs":costs(w,patch,delta),
        "differing_patchelf_diagnostics":differences,"logs_sha256":digest(dest/"logs.json.gz"),
        "fixtures_sha256":digest(dest/"fixtures.json.gz"), "raw_trs_matching_previous":len(scripts)*6})
    print(json.dumps({"native":native,"case_count":len(scripts)*6,"inputs":inputs,"diagnostics":differences}))

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("candidate",type=Path)
    parser.add_argument("destination",type=Path)
    parser.add_argument("--previous",type=Path,default=runpy.run_path(str(HERE.parents[1]/"lld-startup/historical.py"))["BASELINE"],
                        help="Comparison Lean native, bounded disjoint build for the typed candidate")
    args=parser.parse_args()
    reference=load(OLD/"stock.json.gz")
    with tempfile.TemporaryDirectory(prefix="patchelf-version-release-") as temporary:
        w=Path(temporary)
        prepare(w,args.candidate.resolve(),args.previous.resolve(),reference)
        collect(w,args.destination.resolve(),reference)
