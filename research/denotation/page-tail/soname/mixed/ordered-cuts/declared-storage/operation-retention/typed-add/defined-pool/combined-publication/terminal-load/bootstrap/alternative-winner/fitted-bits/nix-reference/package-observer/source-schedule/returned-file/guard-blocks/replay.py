"""Compare the two Unit checks on an authenticated ordinary 15113183+source-schedule VM."""
import argparse,gzip,hashlib,json,os,runpy,shutil,subprocess as sp,sys,tempfile
from pathlib import Path
from comparison import generate

P=Path(__file__).resolve().parent
prior=runpy.run_path(str(P.parent/'replay.py'))
Q=P.parents[1]
sha=prior['sha']
def replay(w,sdk,old,ledger):
    oldsrc=w/'original';new=w/'new';oldsrc.mkdir();new.mkdir()
    env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'])
    def run(cmd,cwd,paths,ok=True,extra=None):
        res=sp.run(cmd,cwd=cwd,env=env|{'LEAN_PATH':os.pathsep.join(map(str,paths))}|(extra or {}),capture_output=True,text=True)
        if ok and res.returncode:raise RuntimeError((cmd,res.stdout,res.stderr))
        return res
    def patch(target,delta):
        sp.run(['patch','--silent','-p1','-i',delta],cwd=target,check=True)
    def compile(target,names,paths):
        records={}
        for n in names:
            rel=n.replace('.','/');f=target/(rel+'.lean')
            res=run([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',rel+'.olean',rel+'.lean'],target,paths)
            deps=run([sdk/'lean','--deps',rel+'.lean'],target,paths).stdout.splitlines()
            direct=sorted({'.'.join(Path(d).relative_to(root).with_suffix('').parts) for root in paths for d in deps if Path(d).is_relative_to(root)})
            records[n]={'source':sha(f),'physical':len(f.read_bytes().splitlines()),'direct':direct,'facets':{x.name[len(Path(rel).name):]:sha(x) for x in f.parent.glob(f.stem+'.*') if x.suffix in ('.olean','.ir','.server','.private')}}
        return records
    nominal=prior['product'];parent=prior['bootstrap']
    assert sha(sdk/'lean')==nominal['sdk']
    known=json.load(gzip.open(Q.parents[2]/'ordinary-source/parent-vm.json.gz'))['facets']
    for n,ext in known.items():
        row=nominal['recompiled'].get(n)
        for suffix,h in (row['facets'] if row else ext).items():
            rel=n.replace('.','/')+suffix;donor=(old/rel).resolve()
            assert sha(donor)==h,(n,suffix)
            for tier in [oldsrc,new]:
                if tier==new and n in ['Patchelf.CLI.Flags','Patchelf.Main']:continue
                dest=tier/rel;dest.parent.mkdir(parents=True,exist_ok=True)
                try:os.link(donor,dest)
                except OSError:shutil.copyfile(donor,dest)
    git=lambda name:sp.check_output(['git','-C',Q,'show',nominal['product']+':'+name])
    (w/'version').write_bytes(git('version'))
    for n in ['Patchelf.CLI.Flags','Patchelf.Main']:
        rel=n.replace('.','/')+'.lean'
        path=oldsrc/rel;path.parent.mkdir(parents=True,exist_ok=True);path.write_bytes(git('lean/'+rel))
    patch(oldsrc,Q/'flags.patch')
    for n in ['Patchelf.CLI.Flags','Patchelf.Main']:
        rel=n.replace('.','/')+'.lean';assert sha(oldsrc/rel)==nominal['recompiled'][n]['source']
        path=new/rel;path.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(oldsrc/rel,path)
    patch(new,P/'flags.patch')
    flags='Patchelf/CLI/Flags.lean';generate(new,(oldsrc/flags).read_text(),(new/flags).read_text())
    shutil.copyfile(new/'Historical.lean',oldsrc/'Historical.lean')
    shutil.copyfile(P/'ActualPrior.lean',oldsrc/'ActualPrior.lean')
    recovered=compile(oldsrc,['Historical','ActualPrior'],[oldsrc,old])
    run([sdk/'leanchecker','ActualPrior'],oldsrc,[oldsrc,old])
    assert recovered==json.loads((P/'original.json').read_text())
    for target in [new,oldsrc]:
        for n in ['FileByte','Infix','Schedule','Original','Apply','Transaction','Run']:
            origin=Q.parent/'one-byte' if n in ['FileByte','Infix'] else Q
            shutil.copyfile(origin/(n+'.lean'),target/(n+'.lean'))
    oldNames=['FileByte','Infix','Schedule','Original','Apply','Transaction','Run']
    prev=compile(oldsrc,oldNames,[oldsrc,old])
    for n,row in prev.items():assert row['facets']==nominal['recompiled'][n]['facets']
    data=json.load(gzip.open(Q.parents[2]/'ordinary-source/validator-source.json.gz'))
    (new/'NoteMemoryView.lean').write_text(data['NoteMemoryView']);shutil.copyfile(prior['reader'].HEADER,new/'HeaderByte.lean')
    for n in ['Read','Joined','FreeCell']:shutil.copyfile(Q/(n+'.lean'),new/(n+'.lean'))
    sp.run(['patch','--silent','-o',new/'AcquireWindow.lean',Q/'AcquireWindow.lean',P.parent/'reify.patch'],check=True)
    for n in ['Applied','Delivery','Returned','Tail','TailResources','Try','Boundary','Audit']:
        shutil.copyfile(P.parent/(n+'.lean'),new/(n+'.lean'))
    obj=prior['history'].read_text().split('theorem objectValues_eq')[0].replace('import SectionSupport','import Patchelf.Elf.StoredNeeded').replace('namespace VersionSupport','namespace VersionSupport\nabbrev physical (src : ByteArray) (ws : Words) (s : Span) := Licensed src ws [s]')
    (new/'Payload.lean').write_text(obj+'end VersionSupport\n')
    patch(new,P/'shorter.patch');shutil.copyfile(P/'Complete.lean',new/'Complete.lean')
    names=['Patchelf.CLI.Flags','Patchelf.Main',*oldNames,'NoteMemoryView','HeaderByte','Read','Joined','FreeCell','AcquireWindow','Payload','Tail','TailResources','Returned','Delivery','Applied','Try','Historical','Cps','Complete','Public']
    upper=[new,old];details=compile(new,names,upper)
    for root in ['Public','Applied']:
        run([sdk/'leanchecker','--fresh',root],new,upper)
    run([sdk/'leanchecker','Patchelf.Main','Run','Transaction'],new,upper)
    audit=run([sdk/'lean','-DwarningAsError=true','Audit.lean'],new,upper).stdout.strip()
    path=new/'Audit.lean';body=path.read_text().replace('import Applied','import Public').replace('[`Applied,`TailResources,`Tail,`Payload,`Returned,`Delivery,`AcquireWindow]','[`Historical,`Cps,`Complete,`Public]')
    path.write_text(body)
    audits=run([sdk/'lean','-DwarningAsError=true','Audit.lean'],new,upper).stdout.strip()
    files=prior['cases'](w)
    output=w/'dest';results={}
    for mode,file,m in [('default','separated',191),('fallback','separated',191),('veto','separated',191),('fallback','overlap',191),('unused','separated',0),('fallback','overlap',127)]:
        case=f'{mode}-{file}-{m}';pairs=[]
        for tier in [[oldsrc,old],upper]:
            output.write_bytes(b'original sentinel')
            r=run([sdk/'lean','--run',tier[0]/'Run.lean',mode,files[file],output,'$ORIGIN/new',prior['overlap'].KEY.decode(),'482',str(m)],tier[0],tier,ok=False)
            pairs.append([r.returncode,r.stdout,r.stderr,sha(output)])
        assert pairs[0]==pairs[1],case
        results[case]=pairs[0]
    boundary=run([sdk/'lean','-DwarningAsError=true','Boundary.lean'],new,upper,extra={'PATCH_RETURNED_SOURCE':str(files['separated'])}).stdout.strip()
    assert boundary==ledger['boundary']
    graph=parent|nominal['recompiled']|prior['proof']['new']|ledger['details']|details
    def cost(todo):
        seen=set()
        while todo:
            seen.update(todo);todo={d for n in todo for d in graph[n]['direct']}-seen
        return [len(seen),sum(graph[n]['physical'] for n in seen),sum(len(graph[n]['direct']) for n in seen)]
    return dict(modules=details,paired=results,boundary=boundary,audit=[audit,audits],matched=cost({'Patchelf.Main','Run','Transaction','Original','Try'}),comparison=cost({'Patchelf.Main','Run','Transaction','Original','Try','Public'}),endpoint=cost({'Applied'}))

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('sdk',type=Path);a.add_argument('product',type=Path);a.add_argument('--base',action='store_true');a.add_argument('--record',type=Path);x=a.parse_args()
    with tempfile.TemporaryDirectory(prefix='patchelf-guard-blocks-') as d:
        sdk=x.sdk.resolve();product=x.product.resolve();w=Path(d)
        os.environ['PATH']=str(sdk)+':'+os.environ['PATH']
        if x.base:
            base=w/'base';base.mkdir()
            product,_,meta=prior['parent']['graph'](base,product,sdk/'lean')
            assert meta==prior['product']
        report=replay(w,sdk,product,json.load(gzip.open(P.parent/'verified.json.gz')))
        if x.record:x.record.write_bytes(gzip.compress((json.dumps(report,sort_keys=True,indent=2)+'\n').encode(),mtime=0))
        else:assert report==json.load(gzip.open(P/'verified.json.gz'))
        print(report['matched'],report['comparison'],report['audit'],len(report['paired']))
