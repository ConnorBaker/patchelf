"""Rebuild the original ADD file action and its record-backed election on Lean 4.29.1."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import struct
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
d = HERE.parent / "direct-field-meaning"
r = next(p.parent for p in HERE.parents if p.name == "research")
sys.dont_write_bytecode = True
old = runpy.run_path(str(d / "replay.py"))
file = runpy.run_path(str(old["FILE"] / "replay.py"))
fresh = runpy.run_path(str(old["FRESH"] / "replay.py"))


def gz(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def make(w):
    """Restore the exact 216-module baseline directly, without building a retired predecessor."""
    w.mkdir()
    origin = d.parents[1] / "original-roles"
    prior = runpy.run_path(str(origin / "replay.py"))
    core = gz(d.parent / "bindings.json.gz")["roster"]
    graph = core | gz(old["FRESH"] / "named.json.gz")["modules"] | gz(old["FILE"] / "verified.json.gz")["graph"]
    vendor = r / "research/production-cli-parity/foreign-official-mips-pages/same-spelling-mode/normal-public/vendor"

    def from_git(name):
        return sp.check_output(["git", "-C", r, "show", old["PIN"] + ":" + name])

    (w.parent / "version").write_bytes(from_git("version"))
    names = old["roots"](graph, "Patchelf.Main", "FileResult")
    for n in names:
        if n not in core:
            continue
        rel = n.replace(".", "/") + ".lean"
        dest = w / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        if n.startswith("Patchelf."):
            dest.write_bytes(from_git("lean/" + rel))
        else:
            dest.write_bytes(gzip.decompress((vendor / (n+".lean.gz")).read_bytes()))
    fresh["historical"](w)
    sources = runpy.run_path(str(prior["SHARED"] / "replay.py"))["lower"]()
    for n in prior["BASE"]:
        (w / (n+".lean")).write_bytes(sources[n])
    for n in ["IndexWindows","Original","Source","StoredSource"]:
        shutil.copyfile(origin / (n+".lean"), w / (n+".lean"))
    sp.run(["patch","-sp1","-i",origin/"named/changes.patch"], cwd=w, check=True)
    shutil.copyfile(old["FRESH"] / "FreshAdd.lean", w / "FreshAdd.lean")
    runpy.run_path(str(file["WIRE"]))["materialize"](w)
    sp.run(["patch","-sp1","-i",file["TYPED"]/"projected.patch"], cwd=w, check=True)
    shutil.copyfile(file["TYPED"]/"NamedValidation.lean", w/"NamedValidation.lean")
    for n in file["OLD"]:
        (w / (n+".lean")).write_text(file["generated"](n))
    for n in file["NEW"]:
        shutil.copyfile(old["FILE"] / (n+".lean"), w / (n+".lean"))
    sp.run(["patch","-sp1","-i",d/"shared.patch"], cwd=w, check=True)
    graph.update(gz(d/"verified.json.gz")["changed"])
    for n in names:
        assert sha((w / (n.replace(".","/")+".lean")).read_bytes()) == graph[n]["source"], n
    return {n:graph[n] for n in names}


def build(w, graph, sdk, verify=True, paths=None):
    pending = set(graph)
    env = os.environ | {"LEAN_PATH":os.pathsep.join(map(str,paths or [w])), "PATH":str(sdk)+":"+os.environ["PATH"]}
    def compile_one(n):
        stem = n.replace(".", "/")
        result = sp.run([sdk/"lean","-DwarningAsError=true","-o",stem+".olean",stem+".lean"],
                        cwd=w, env=env, text=True, capture_output=True)
        if result.returncode:
            raise RuntimeError((n,result.stdout,result.stderr))
        if verify:
            assert sha((w/(stem+".olean")).read_bytes()) == graph[n]["facets"][".olean"], n
    while pending:
        layer = sorted(n for n in pending if not set(graph[n]["direct"]) & pending)
        assert layer
        with ThreadPoolExecutor(5) as pool:
            list(pool.map(compile_one,layer))
        pending.difference_update(layer)


def run(sdk, baseline, work, *, parent_patch=None, parent_binding=None, extend=None):
    """Use the exact existing parent when provided. Otherwise build each of its units once."""
    if baseline is None:
        baseline = work/'parent'
        records = make(baseline)
        if parent_patch is not None:
            sp.run(["patch","-sp1","-i",parent_patch],cwd=baseline,check=True)
            records.update(gz(parent_binding))
        build(baseline, records, sdk)
    else:
        g = gz(d.parent/'bindings.json.gz')['roster'] | gz(old['FRESH']/'named.json.gz')['modules'] | gz(old['FILE']/'verified.json.gz')['graph'] | gz(d/'verified.json.gz')['changed']
        records = {n:g[n] for n in old['roots'](g,'Patchelf.Main','FileResult')}
        if parent_binding is not None:
            records.update(gz(parent_binding))
    for n,row in records.items():
        f = (baseline/n.replace('.','/')).with_suffix('.lean')
        assert sha(f.read_bytes())==row['source'], n
        for ext,h in row['facets'].items():
            assert sha(f.with_suffix(ext).read_bytes())==h,(n,ext)
    upper=work/'upper'
    upper.mkdir()
    changed={m for m in records if 'RowPair' in old['roots'](records,m)}
    for n in changed: shutil.copyfile(baseline/(n+'.lean'),upper/(n+'.lean'))
    for n in ['RecordScan','RecordRows','Conflict']: shutil.copyfile(HERE/(n+'.lean'),upper/(n+'.lean'))
    sp.run(['patch','-sp1','-i',HERE/'reader.patch'],cwd=upper,check=True)
    if extend is not None:
        extend(upper)
    paths=[upper,baseline]
    env=os.environ | {'LEAN_PATH':os.pathsep.join(map(str,paths)),'PATH':str(sdk)+':'+os.environ['PATH']}
    for k in ['LD_LIBRARY_PATH','LD_PRELOAD','PATCHELF_DEBUG','LD_AUDIT']:env.pop(k,None)
    def cmd(args,check=True):return sp.run(args,cwd=upper,env=env,text=True,capture_output=True,check=check)
    research={}
    for f in upper.glob('*.lean'):
        ns=re.findall(r'^(?:public )?import (?:all )?([\w.]+)',f.read_text(),re.M)
        research[f.stem]={'direct':sorted(set(ns)),'source':sha(f.read_bytes()),'physical':len(f.read_bytes().splitlines())}
    build(upper,research,sdk,False,paths)
    effective=records|research
    def actual(n):
        loc=upper if n in research else baseline
        f=(loc/n.replace('.','/')).with_suffix('.lean')
        ds=cmd([sdk/'lean','--deps',f]).stdout.splitlines()
        direct=sorted({'.'.join(Path(i).relative_to(t).with_suffix('').parts) for i in ds for t in paths if Path(i).is_relative_to(t)})
        assert direct==sorted(set(effective[n]['direct'])),(n,direct,effective[n]['direct'])
        if n in research:research[n]['facets']={ext:sha(f.with_suffix(ext).read_bytes()) for ext in ('.olean','.olean.private','.olean.server','.ir') if f.with_suffix(ext).is_file()}
    with ThreadPoolExecutor(4) as ex:list(ex.map(actual,effective))
    cmd([sdk/'leanchecker','--fresh','FileResult'])
    b=work/'fixtures'
    fresh['fixtures'](b)
    raw=(b/'common').read_bytes()
    cross=runpy.run_path(str(d/'split_rows.py'))['build']
    for cut in [32,96,184,192,200,208]:
        for flags in [0,2,6]:
            blob=cross(raw,cut);struct.pack_into('<I',blob,64+4*56+4,flags);(b/f'cut{cut}-{flags}').write_bytes(blob)
    retag=bytearray(raw);struct.pack_into('<Q',retag,65248,15);(b/'retag').write_bytes(retag)
    cases={}
    probes=['common','partial','retag','alias0','alias1','missing','full','aligned','separate','cut32-6','cut96-6']+[f'cut{k}-{flags}' for k in (184,192,200,208) for flags in (0,2,6)]
    for n in probes:
        src=b/n
        out=b/(n+'.public');out.write_bytes(b'sentinel');h=sha(src.read_bytes())
        qual=cmd([sdk/'lean','--run',d/'Admission.lean',src]).stdout.splitlines()
        offered=Path(str(src)+'.offered')
        cmd([sdk/'lean','--run',old['FILE']/'FileCase.lean',src])
        cli=cmd([sdk/'lean','--run',d.parents[1]/'original-roles/Run.lean','--add-rpath','x','--output',out,src],False)
        if offered.exists():assert cli.returncode==0 and out.read_bytes()==offered.read_bytes()
        assert sha(src.read_bytes())==h and (cli.returncode==0)!=(out.read_bytes()==b'sentinel')
        cases[n]=dict(source=h,sourceStages=qual,certified=sha(offered.read_bytes()) if offered.exists() else None,normal=[cli.returncode,cli.stdout.strip(),cli.stderr.strip()],destination=sha(out.read_bytes()))
    conflict=cmd([sdk/'lean','--run',upper/'Conflict.lean',b/'cut96-6']).stdout.strip()
    assert '("stop tag", false, false)' in conflict and '("stop value", true, true)' in conflict
    names=old['roots'](effective,'Patchelf.Main','FileResult')
    return {'sdk':sha((sdk/'lean').read_bytes()),'parent':sha((d/'verified.json.gz').read_bytes()),'modules':research,
            'cost':[len(names),sum(effective[n]['physical'] for n in names),sum(len(set(effective[n]['direct'])) for n in names)],'cases':cases,'conflict':conflict}

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('sdk',type=Path);a.add_argument('--parent',type=Path)
    opts=a.parse_args()
    with tempfile.TemporaryDirectory(prefix='record-backed-add-') as t:
        result=run(opts.sdk.resolve(),opts.parent.resolve() if opts.parent else None,Path(t))
        assert result==gz(HERE/'verified.json.gz')
        print(result['cost'])
