"""Verify the pinned proof or joint callback in a disposable compiler prefix."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import tarfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("variant", choices=["proof", "joint"])
parser.add_argument("--sdk", required=True, type=Path)
parser.add_argument("--lib", type=Path, action="append", required=True)
parser.add_argument("--src", type=Path, action="append", required=True)
methods = parser.add_mutually_exclusive_group()
methods.add_argument("--reused", action="store_true")
methods.add_argument("--full", action="store_true", help="historical complete reader certificate on the joint")
methods.add_argument("--publish", choices=["historical","cells","slim","literal","direct","repaired","elected"], help="original-source literal publication")
parser.add_argument("--inclusion", action="store_true", help="verify equivalence on old successes and the exact removed condition")
parser.add_argument("--diagnose-old-role", action="store_true", help="run the historical CLI role after corrected cleanup")
parser.add_argument("--control", type=Path)
parser.add_argument("--fixtures", type=Path)
parser.add_argument("--all-edges", action="store_true", help="resolve every inherited import again with the compiler")
args = parser.parse_args()
packet = Path(__file__).resolve().parent
full = packet.parent
fit = full.parent.parent
repo = next(r for r in packet.parents if (r/".git").exists())
parent_results = json.loads((full/"results.json").read_text())
fixed = packet.parents[3] / "unversioned-import/plain-public/fixed-cleanup"
historical = json.load(gzip.open(full / "bindings.json.gz"))
joint = json.load(gzip.open(fixed / "results/manifest.json.gz"))["joint"]
added = json.loads((packet / "bindings.json").read_text())
results = json.loads((packet / "results.json").read_text())
is_public = args.variant == "joint"
pins = historical | (joint if is_public else {}) | added
live = packet.parents[3]/"unversioned-import/cleanup-live-public"
if args.publish:
    assert is_public
    pins.update(json.load(gzip.open(live/"graph.json.gz")))
    pins.update(added)
sdk = args.sdk.resolve() / "bin"

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def relative(name, ext):
    return Path(*name.split(".")).with_suffix(ext)

def find(name, ext, roots):
    return next((p for r in roots if (p := r / relative(name, ext)).is_file()), None)

with tempfile.TemporaryDirectory(prefix="versioned-imports-") as tmp:
    out = Path(tmp)
    libs = [out, *(p.resolve() for p in args.lib)]
    source_roots = [out, packet, packet/"reuse", packet/"coordinates", packet/"publication", packet/"publication/role-source", packet/"publication/elected", full, full.parent, fit/"fitting-rights", fit/"combined-support",
                    fit/"combined-support/runtime-prefix", (repo/parent_results["lookupSource"]).parent,
                    *(p.resolve() for p in args.src)]
    env = dict(os.environ, PATH=str(sdk)+os.pathsep+os.environ["PATH"],
               LEAN_PATH=os.pathsep.join(map(str, libs)))
    def run(cmd, **kwargs):
        return subprocess.run(cmd, env=env, cwd=out, check=True, **kwargs)
    if args.reused:
        for target, prototype in [("ReusedCase","Case"),("ReusedCallback","CallbackImports"),
                                  ("ReusedControls","ImportControls")]:
            code = (packet/(prototype+".lean")).read_text()
            code = code.replace("import SourceImports","import ReusedImports").replace("OrderedImports","ReusedImports")
            (out/(target+".lean")).write_text(code)
    if args.publish in ("cells","slim","literal","direct","repaired","elected"):
        for new,old in [("SelectedPublication","VersionedPublication"),("SelectedCase","PublishCase")]:
            code=(packet/"publication"/(old+".lean")).read_text()
            (out/(new+".lean")).write_text(code.replace("JointVersion","JoinedImport").replace("VersionedPublication","SelectedPublication"))
    if args.publish in ("slim","literal","direct","repaired","elected"):
        # The candidate changes only imports and the proof field returned for the guard.
        code=(packet/"publication/JoinedImport.lean").read_text()
        (out/"JoinedLite.lean").write_text(code.replace("import VersionCheck","import GuardOnly\nimport CrossVersionSections\nimport CacheNeed")
                                          .replace("JoinedImport","JoinedLite").replace("data.check","data.accepted"))
        (out/"SlimPublication.lean").write_text((out/"SelectedPublication.lean").read_text().replace("SelectedPublication","SlimPublication").replace("JoinedImport","JoinedLite"))
        (out/"SlimCase.lean").write_text((out/"SelectedCase.lean").read_text().replace("SelectedPublication","SlimPublication"))
    if args.publish in ("repaired","elected"):
        code=(out/"SlimPublication.lean").read_text()
        (out/"RepairedPublication.lean").write_text(code.replace("SlimPublication","RepairedPublication")
            .replace("import OriginalRoles","import PresentRoles").replace("=> deriveRoles q","=> PresentRoles.derive q"))
        (out/"RepairedCase.lean").write_text((out/"SlimCase.lean").read_text().replace("SlimPublication","RepairedPublication"))
        (out/"RepairedLiteral.lean").write_text((packet/"publication/role-source/DirectLiteral.lean").read_text().replace("SlimPublication","RepairedPublication"))
    if args.publish=="elected":
        # Reconstitute only changed callers from the pinned antecedent.
        import re
        elected = packet / "publication/elected"
        for name in ("ElectedBuild","ElectedBuildRead","ElectedAdmission","ElectedPublication",
                     "ElectedCase","ElectedLiteral","ElectedInclusion","TracedBuild"):
            patch = elected/(name+".patch")
            ancestor = re.match(r"--- (\S+)", patch.read_text()).group(1)
            source = next(f for f in (out/ancestor, live/"source"/ancestor, live/"parents"/ancestor) if f.is_file())
            (out/(name+".lean")).write_bytes(source.read_bytes())
            run(["patch","--quiet",out/(name+".lean"),patch])
    extra = json.loads((packet/"publication/inherited-sources.json").read_text())
    built = set()
    def verify(name):
        if name in built:
            return
        pin = pins[name]
        for child, digest in pin["direct"].items():
            assert pins[child]["olean"] == digest, (name, child)
            verify(child)
        expected = pin["source"]
        candidates = (r / relative(name, ".lean") for r in source_roots)
        source = next((p for p in candidates if p.is_file() and sha(p)==expected), None)
        if source is None and name in ("LinkedNamesHeld","ShiftedRole"):
            local = out/(name+".lean")
            patch = full.parent/"visibility.patch" if name=="LinkedNamesHeld" else full/"shift.patch"
            for r in source_roots[1:]:
                raw = r/relative(name, ".lean")
                if not raw.is_file():
                    continue
                local.write_bytes(raw.read_bytes())
                patched = subprocess.run(["patch","--batch","--silent","--forward",str(local),
                                          "-i",str(patch)],cwd=out,capture_output=True)
                if patched.returncode==0 and sha(local)==expected:
                    source = local
                    break
        if source is None and name in extra:
            entry=extra[name]
            path=packet/entry["file"]
            if "member" in entry:
                with tarfile.open(path) as archive:
                    data=archive.extractfile(entry["member"]).read()
            else:
                data=path.read_bytes()
            archived=out/"inherited-sources"/relative(name,".lean")
            archived.parent.mkdir(parents=True,exist_ok=True)
            archived.write_bytes(data)
            assert sha(archived)==expected,name
            source=archived
        if source is None and args.publish and "blob" in pin:
            rel=relative(name,".lean")
            archived=out/"inherited-sources"/rel
            archived.parent.mkdir(parents=True,exist_ok=True)
            candidates=[live/"source"/rel,live/"parents"/rel]
            data=next((f.read_bytes() for f in candidates if f.is_file() and sha(f)==expected),None)
            if data is None:
                data=subprocess.check_output(["git","-C",repo,"cat-file","blob",pin["blob"]])
            archived.write_bytes(data)
            assert sha(archived)==expected,name
            source=archived
        assert source is not None, (name, "matching Lean source required")
        actual = find(name, ".olean", libs)
        rebuild = name in added or actual is None or sha(actual) != pin["olean"]
        if rebuild:
            assert "." not in name, (name, "missing base compiler artifact")
            local = out/(name+".lean")
            if source != local:
                local.write_bytes(source.read_bytes())
            run([sdk/"lean","-DwarningAsError=true","-o",name+".olean",local.name])
            actual = out/(name+".olean")
            source = local
        if rebuild or args.all_edges:
            edges = {}
            deps = run([sdk/"lean","--deps",source],capture_output=True,text=True)
            for file in map(Path,deps.stdout.splitlines()):
                if file.is_relative_to(sdk.parent):
                    continue
                root = max((r for r in libs if file.is_relative_to(r)),key=lambda p:len(p.parts))
                edges[".".join(file.relative_to(root).with_suffix("").parts)] = sha(file)
            assert edges == pin["direct"], name
        assert sha(actual) == pin["olean"], (name, actual)
        built.add(name)
    targets = ["Case", "ImportControls"] if is_public else ["CallbackImports", "SourceImports"]
    if args.reused:
        targets = ["ReusedCase","ReusedControls"] if is_public else ["ReusedCallback"]
    if args.publish:
        targets = (["VersionedLiteral","SlimCase"] if args.fixtures else ["VersionedLiteral"]) if args.publish=="literal" else ["SlimCase","SamePublication"] if args.publish=="slim" else ["SelectedCase" if args.publish=="cells" else "PublishCase"]
    if args.publish=="direct":
        targets = ["DirectLiteral","SlimCase"] if args.fixtures else ["DirectLiteral"]
    if args.publish=="repaired":
        targets = ["RepairedLiteral"]
        if args.inclusion:
            targets.append("RoleInclusion")
        if args.fixtures:
            targets.append("RepairedCase")
    if args.publish=="elected":
        targets = ["ElectedLiteral"]
        if args.inclusion:
            targets.extend(["ElectedKeeps","PresentRefusal","OriginalNeedRows"])
        if args.fixtures:
            targets.append("ElectedCase")
    if args.full:
        assert is_public
        targets = ["JointVersionCase","OldCheck"]
    if args.fixtures and not is_public:
        assert not args.reused
        targets.append("HistoricalCase")
    if args.diagnose_old_role:
        assert args.publish=="elected" and args.fixtures
        targets.append("RoleDiagnostic")
    for n in targets:
        verify(n)
        run([sdk/"leanchecker",n])
    if args.control:
        path = args.control.resolve()
        assert sha(path)==results["controlSha256"]
        control = "ReusedControls" if args.reused else "ImportControls"
        verify(control)
        read = run([sdk/"lean","--run",control+".lean",path],capture_output=True,text=True)
        assert read.stdout.splitlines()==results["controls"]
        if is_public and not args.reused and not args.full and not args.publish:
            verify("CoordinateOrder")
            run([sdk/"leanchecker","CoordinateFrame"])
            read = run([sdk/"lean","--run","CoordinateOrder.lean",path],capture_output=True,text=True)
            assert read.stdout.strip()==results["coordinateOrder"]
    if args.fixtures:
        fixtures = args.fixtures.resolve()
        for k in ("cli","lib"):
            src, req = fixtures/(k+"-cached"), fixtures/k/"request"
            assert sha(src)==results["inputs"][k]["source"] and sha(req)==results["inputs"][k]["request"]
            for mode in (("plain",) if args.reused else ("plain","forced")):
                if args.publish:
                    driver = "ElectedCase.lean" if args.publish=="elected" else "RepairedCase.lean" if args.publish=="repaired" else "SlimCase.lean" if args.publish in ("slim","literal","direct") else "SelectedCase.lean" if args.publish=="cells" else "PublishCase.lean"
                    actual = out/(k+"-"+mode+"-prediction")
                    cmd = [sdk/"lean","--run",driver,src,req,actual,mode]
                    if args.publish in ("historical","cells","slim","literal","direct"):
                        result = subprocess.run(cmd, env=env, cwd=out, capture_output=True, text=True)
                        assert result.returncode != 0 and not actual.exists(), (k,mode,result)
                        continue
                    run(cmd)
                    assert sha(actual)==results["publication"][k+"-"+mode]["expected"],(k,mode)
                    actual.unlink()
                    continue
                driver = ("JointVersionCase.lean" if args.full else "ReusedCase.lean" if args.reused else
                          "Case.lean" if is_public else "HistoricalCase.lean")
                read=run([sdk/"lean","--run",driver,src,req,mode],capture_output=True,text=True)
                assert read.stdout.strip()==results["complete" if args.full else "reused" if args.reused else "joint" if is_public else "historical"][k+"-"+mode]
        if args.full or args.reused:
            empty = next(fixtures.glob("unversioned-*/cached-consumer.so"))
            assert sha(empty)==results["emptySha256"]
            request = out/"dot"; request.write_bytes(b".")
            for mode in ("plain","forced"):
                read=run([sdk/"lean","--run",driver,empty,request,mode],capture_output=True,text=True)
                assert read.stdout.strip()==results["reuseEmpty"][mode]
    if args.diagnose_old_role:
        src,request = fixtures/"cli-cached",fixtures/"cli"/"request"
        read=run([sdk/"lean","--run","RoleDiagnostic.lean",src,request,"plain"],capture_output=True,text=True)
        expected=json.loads((packet/"publication/elected/comparison.json").read_text())["diagnostic"]
        assert read.stderr.splitlines()+read.stdout.splitlines()==expected
    print("Verified",len(built),"distinct project modules")
