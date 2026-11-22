"""Rebind the true 8d616f014 ADD source/file law and test its direct field acquisition."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess as sp
import sys
import tempfile

sys.dont_write_bytecode=True
P=Path(__file__).resolve().parent
SIB=P.parent/'field-assignments'
FILE=P.parent/'file-result'
FRESH=P.parents[1]/'fresh-roles'
PIN='8d616f014b1e0b209657e70499a433afed94cf9a'
FLAGS=['-DwarningAsError=true','-DmaxHeartbeats=200000']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def ledger(p):return json.loads(gzip.decompress(p.read_bytes()))
def roots(graph,*names):
    seen=set();order=[]
    def visit(n):
        if n in seen:return
        seen.add(n)
        for c in graph[n]['direct']:visit(c)
        order.append(n)
    for name in names:visit(name)
    return order

def run(sdk,parents,work,retain=False):
    old=work/'old';new=work/'new';lab=work/'lab';b=work/'fixtures'
    for d in (old,new,lab):d.mkdir()
    orig=ledger(P.parent/'bindings.json.gz')['roster']|ledger(FRESH/'named.json.gz')['modules']|ledger(FILE/'verified.json.gz')['graph']
    allnames=roots(orig,'Patchelf.Main','FileResult')
    reference=json.loads((SIB/'verified.json').read_bytes())
    for n in allnames:
        rel=Path(n.replace('.','/')+'.lean')
        f=next(h/rel for h in parents if (h/rel).is_file())
        dst=old/rel;dst.parent.mkdir(exist_ok=True,parents=True)
        for ext in ['.lean','.olean','.ir','.olean.server','.olean.private']:
            src=f.with_suffix(ext)
            if not src.is_file(): continue
            if ext=='.lean': assert sha(src)==orig[n]['source'],n
            elif ext in orig[n]['facets']:assert sha(src)==orig[n]['facets'][ext],(n,ext)
            shutil.copyfile(src,dst.with_suffix(ext))
    (work/'version').write_bytes(sp.check_output(['git','show',PIN+':version'],cwd=P))
    def execute(where,paths,args):
        env=os.environ|{'LEAN_PATH':os.pathsep.join(map(str,paths)),'PATH':str(sdk)+':'+os.environ['PATH']}
        for k in ['LD_PRELOAD','LD_LIBRARY_PATH','LD_AUDIT','PATCHELF_DEBUG']:env.pop(k,None)
        return sp.run(args,cwd=where,env=env,capture_output=True,text=True)
    def check(where,paths,args):
        r=execute(where,paths,args)
        if r.returncode:raise RuntimeError((args,r.stdout,r.stderr))
        return r.stdout
    def compile(where,paths,file):
        check(where,paths,[sdk/'lean',*FLAGS,'-o',file.with_suffix('.olean'),file])
    # Two old module ledgers bind only their source and public .olean. The imported
    # implementation facets are reconstructed from those exact sources before use.
    checkDir=work/'implementation';checkDir.mkdir()
    for m in ['IndexByte','OSPathFrame']:
        f=Path(m+'.lean');shutil.copyfile(old/f,checkDir/f);compile(checkDir,[checkDir,old],f)
        for ext in ['.olean','.ir','.olean.private','.olean.server']:
            field=old/f.with_suffix(ext);bound=checkDir/f.with_suffix(ext)
            if field.is_file():assert field.read_bytes()==bound.read_bytes()
            else:shutil.copyfile(bound,field)
    def record(where,path,n):
        f=(where/n.replace('.','/')).with_suffix('.lean');deps=check(where,path,[sdk/'lean','--deps',f]).splitlines()
        return {'source':sha(f),'physical':len(f.read_bytes().splitlines()),'facets':{e:sha(f.with_suffix(e)) for e in ['.olean','.ir','.olean.private','.olean.server'] if f.with_suffix(e).is_file()},
                'direct':sorted({'.'.join(Path(i).relative_to(k).with_suffix('').parts) for i in deps for k in path if Path(i).is_relative_to(k)})}
    # All affected normal and research imports are recompiled. Preserve the actual
    # publication proof by changing the acquisition in its witness and its type together.
    patchdir=work/'patched';patchdir.mkdir()
    changes={}
    for n in ['Patchelf.Elf.MappedPathSet','Patchelf.CLI.Flags','StoredSource']:
        rel=Path(n.replace('.','/')+'.lean');dest=patchdir/rel
        dest.parent.mkdir(exist_ok=True,parents=True);shutil.copyfile(old/rel,dest);changes[n]=dest
    sp.run(['patch','--silent','-p1','-i',P/'shared.patch'],cwd=patchdir,check=True)
    changes={n:path.read_text() for n,path in changes.items()}
    modified={n for n in allnames if any(m in changes for m in roots(orig,n))}
    for n in set(allnames)-modified:
        f=(old/n.replace('.','/')).with_suffix('.lean');dest=new/f.relative_to(old);dest.parent.mkdir(exist_ok=True,parents=True)
        for e in ['.lean','.ir','.olean','.olean.private','.olean.server']:
            if f.with_suffix(e).exists():os.link(f.with_suffix(e),dest.with_suffix(e))
    observed={}
    for n in allnames:
        if n not in modified:continue
        f=(new/n.replace('.','/')).with_suffix('.lean');f.parent.mkdir(exist_ok=True,parents=True)
        f.write_text(changes.get(n,(old/f.relative_to(new)).read_text()))
        compile(new,[new],f.relative_to(new))
        observed[n]=record(new,[new],n)
        assert observed[n]['direct']==orig[n]['direct'],n
    check(new,[new],[sdk/'leanchecker','--fresh','FileResult'])
    shutil.copyfile(P/'Audit.lean',new/'Audit.lean')
    assert check(new,[new],[sdk/'lean',*FLAGS,'Audit.lean']).strip()=='standard axioms: 180'
    for n in ['Admission','ProductCase']:
        shutil.copyfile(P/(n+'.lean'),new/(n+'.lean'));compile(new,[new],Path(n+'.lean'))
    # The separate standalone arithmetic comparison imports exactly these old modules.
    for n in ['Reduced','Model','Join','ActualCaller']:
        f=lab/(n+'.lean');shutil.copyfile(SIB/f.name,f);compile(lab,[lab,old],Path(f.name))
        assert sha(f.with_suffix('.olean'))==reference['modules'][n]['facets']['.olean'],n
    gen=runpy.run_path(str(P/'standalone.py'))['build']
    gen(old,lab)
    for n in ['Direct','Compare','Intersections','Footprint']:
        if n!='Direct':shutil.copyfile(P/(n+'.lean'),lab/(n+'.lean'))
        compile(lab,[lab,old],Path(n+'.lean'))
    check(lab,[lab,old],[sdk/'leanchecker','Footprint'])
    runpy.run_path(str(FRESH/'replay.py'))['fixtures'](b)
    retag=bytearray((b/'common').read_bytes());struct.pack_into('<Q',retag,65248,15);(b/'retag').write_bytes(retag)
    cross=runpy.run_path(str(P/'split_rows.py'))['build']
    for n,cut in [('two-pages',32),('split-after-path',96)]:(b/n).write_bytes(cross((b/'common').read_bytes(),cut))
    cases={}
    for n in ['common','partial','two-pages','split-after-path','retag','alias0','alias1']:
        f=b/n;out=b/(n+'.out');out.write_bytes(b'sentinel')
        a=execute(new,[new],[sdk/'lean','--run','ProductCase.lean',f,out])
        src=check(new,[new],[sdk/'lean','--run','Admission.lean',f])
        other=check(lab,[lab,old],[sdk/'lean','--run','Compare.lean',f,out])
        assert out.read_bytes()==Path(str(out)+'.old').read_bytes()==Path(str(out)+'.direct').read_bytes(),n
        cases[n]={'source':sha(f),'public':sha(out),'exit':a.returncode,'stderr':a.stderr.strip(),'actual':a.stdout.splitlines(),
                  'sourceLaw':src.splitlines(),'standaloneAndPrior':other.splitlines()}
    extra=check(lab,[lab,old],[sdk/'lean','--run','Intersections.lean',b/'common']).splitlines()
    # Repeat the explicit alias and terminator assignments through the genuine revised prepare.
    (new/'ActualIntersections.lean').write_text((P/'Intersections.lean').read_text().replace('import Direct','import Patchelf.CLI.Flags').replace(' StoredNeeded DirectField',' StoredNeeded').replace('prepareDirect b s 29','prepare b s 29 (keepInPlace:=true)'))
    assert check(new,[new],[sdk/'lean','--run','ActualIntersections.lean',b/'common']).splitlines()==extra
    reject=work/'rejected';reject.mkdir();gen(old,reject,P/'Contiguous.txt');compile(reject,[reject,lab,old],Path('Direct.lean'))
    shutil.copyfile(P/'Compare.lean',reject/'Compare.lean');compile(reject,[reject,lab,old],Path('Compare.lean'))
    rejected={n:check(reject,[reject,lab,old],[sdk/'lean','--run','Compare.lean',b/n,b/(n+'.rejected')]).splitlines() for n in ['two-pages','split-after-path']}
    effective=orig|observed
    def cost(g,ns):return [len(ns),sum(g[m]['physical'] for m in ns),sum(len(g[m]['direct']) for m in ns)]
    return {'baseline':PIN,'changed':observed,'main':cost(effective,roots(effective,'Patchelf.Main')),'fileAction':cost(effective,allnames),
            'priorAction':cost(orig,allnames),'intersections':extra,'cases':cases,'contiguous':rejected}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('sdk',type=Path);ap.add_argument('--parents',help='verified FileResult paths separated with colon');ap.add_argument('--product',type=Path)
    a=ap.parse_args()
    with tempfile.TemporaryDirectory(prefix='direct-add-source-') as tmp:
        t=Path(tmp);sdk=a.sdk.resolve()
        if a.parents:parents=[Path(x).resolve() for x in a.parents.split(os.pathsep)]
        else:
            parent=t/'parent';parent.mkdir();product=a.product.resolve()
            assert runpy.run_path(str(FILE/'replay.py'))['run'](sdk,product,parent,None)==ledger(FILE/'verified.json.gz')
            parents=[parent/'upper',parent/'fresh',product]
        w=t/'trial';w.mkdir();res=run(sdk,parents,w)
        assert res==ledger(P/'verified.json.gz')
        print(res['main'],res['fileAction'])
