"""Replay raw and typed normal SET on the authenticated 4ccd product without a native build."""
import argparse, gzip, hashlib, json, os, re, shutil, subprocess as sp, sys, tempfile
from pathlib import Path
import package, prior, chmod
HERE=Path(__file__).resolve().parent
SCHEDULE=HERE.parent
FITTED=SCHEDULE.parents[2]
BOOT=next(p for p in HERE.parents if p.name=='bootstrap')
KEY='sdfjjsa4m5m5pddbg7qqd7zymszfpnm3'
TEXT='$ORIGIN/new'
LIBZ=Path('/nix/store/902qbyjwb8saym3b589njx7nsqifaajc-patchelf-stored-libz-package/libz.so.1')
sha=lambda b:hashlib.sha256(b).hexdigest()
def clone(a,b):
    b.parent.mkdir(parents=True,exist_ok=True)
    try:os.link(a.resolve(),b)
    except OSError:shutil.copyfile(a,b)
def run(cmd,here,env=None):
    r=sp.run(cmd,cwd=here,env=env,capture_output=True,text=True)
    if r.returncode:raise RuntimeError(str(cmd)+'\n'+r.stdout+r.stderr)
    return r
def build(base,w,sdk):
    receipt=json.loads((SCHEDULE/'verified.json').read_text())['build']
    ledger=json.loads(gzip.decompress((FITTED/'ordinary-source/parent-vm.json.gz').read_bytes()))
    graph=json.loads(gzip.decompress((BOOT/'bindings.json.gz').read_bytes()))
    assert sha(sdk.read_bytes())==graph['sdk']
    parent=receipt['recompiled']
    changed=['Patchelf.CLI.Flags','Patchelf.Main']
    for name,fs in ledger['facets'].items():
        rel=name.replace('.','/')
        fs=parent[name]['facets'] if name in changed else fs
        for ext,digest in fs.items():assert sha((base/(rel+ext)).read_bytes())==digest,(name,ext)
    sources={}
    for n in changed:
        rel=n.replace('.','/')+'.lean'
        sources[n]=sp.check_output(['git','-C',HERE,'show',graph['source']+':lean/'+rel])
    all_rows=graph['modules']|parent
    costs={}
    dirs={}
    for kind in ['baseline','raw','typed']:
        root=w/kind;root.mkdir()
        for n,fs in ledger['facets'].items():
            rel=n.replace('.','/')
            if n in changed:
                source=root/(rel+'.lean');source.parent.mkdir(parents=True,exist_ok=True);source.write_bytes(sources[n])
                if kind!='baseline':continue
                fs=parent[n]['facets']
            for ext in fs:clone(base/(rel+ext),root/(rel+ext))
        run(['patch','-s','-p1','-i',SCHEDULE/'flags.patch'],root)
        old=(root/'Patchelf/CLI/Flags.lean').read_text()
        assert sha(old.encode())==parent[changed[0]]['source']
        if kind!='baseline':run(['patch','-s','-p1','-i',HERE/(kind+'.patch')],root)
        (w/'version').write_bytes(sp.check_output(['git','-C',HERE,'show',graph['source']+':version']))
        env=os.environ|{'LEAN_PATH':str(root),'PATH':str(sdk.parent)+':'+os.environ['PATH']}
        for k in ('LD_LIBRARY_PATH','LD_PRELOAD'):env.pop(k,None)
        common=['FileByte','Infix','Schedule','Apply','Original','Transaction']
        adds={'baseline':['Run','Occurs','Actual'],'raw':['Run','Occurs','Actual'],
              'typed':['WindowPolicy','EnrolledRun','TypedRun','Choice','Prior','Alias']}[kind]
        rows=dict(all_rows)
        for n in (changed if kind!='baseline' else [])+common+adds:
            rel=n.replace('.','/')
            f=root/(rel+'.lean')
            if n not in changed:
                if n=='Prior':prior.make(f,old,(root/"Patchelf/CLI/Flags.lean").read_text())
                else:
                    origin=SCHEDULE.parent/'one-byte' if n in ['FileByte','Infix'] else HERE if (HERE/(n+'.lean')).exists() else SCHEDULE
                    shutil.copyfile(origin/(n+'.lean'),f)
            run([sdk,'-DwarningAsError=true','-DmaxHeartbeats=200000','-o',rel+'.olean',rel+'.lean'],root,env)
            deps=run([sdk,'--deps',rel+'.lean'],root,env).stdout.splitlines()
            direct=sorted({str(Path(i).relative_to(root).with_suffix('')).replace('/','.') for i in deps if Path(i).is_relative_to(root)})
            if n in changed:assert direct==parent[n]['direct']
            t=f.read_text()
            rows[n]={'physical':len(t.splitlines()),'nonblank':sum(bool(i.strip()) for i in t.splitlines()),'source':sha(t.encode()),'direct':direct,
                     'facets':{i.name[len(Path(rel).name):]:sha(i.read_bytes()) for i in f.parent.glob(Path(rel).name+'.*') if i.suffix!='.lean'}}
        tops=adds+['Original','Transaction','Patchelf.Main']
        for n in tops:run([sdk.with_name('leanchecker'),n],root,env)
        if kind=='typed':
            audit=['Patchelf.CLI.'+n for n in ('StoredAlternative','storedOffer','originalStoredRows','admittedStored?','selectStored','ordinaryFlagInput','flagFile','runFlags')]
            audit+=['Patchelf.CLI.originalWithoutRegistration']
            audit+=['StoredSelection.'+n for n in ('offered','declined','afterRead','unregistered','scheduled')]
            (root/'Audit.lean').write_text('import Choice\nimport Prior\n'+''.join('#print axioms '+n+'\n' for n in audit))
            txt=run([sdk,'-DwarningAsError=true','Audit.lean'],root,env).stdout
            assert all(n in txt for n in audit)
            assert {a.strip() for g in re.findall(r'depends on axioms: \[(.*?)\]',txt,re.S) for a in g.split(',')}<={'Classical.choice','Quot.sound','propext'}
        for n in adds:
            own={'Actual':['main'],'Occurs':['selectedRows','alt'],'EnrolledRun':['main'],'TypedRun':['main'],
                 'Run':['main'],'WindowPolicy':['windowChoice'],'Alias':['optionAt','main']}
            if n not in own:continue
            (root/'Audit.lean').write_text('import '+n+'\n'+''.join('#print axioms '+k+'\n' for k in own[n]))
            report=run([sdk,'-DwarningAsError=true','Audit.lean'],root,env).stdout
            axioms={a.strip() for g in re.findall(r'depends on axioms: \[(.*?)\]',report,re.S) for a in g.split(',')}
            assert all(k in report for k in own[n]) and axioms<={'propext','Classical.choice','Quot.sound'}
        def cost(roots):
            ns=set(roots)
            while True:
                ds={d for n in ns for d in rows[n]['direct']}
                if not ds-ns:break
                ns.update(ds)
            return [len(ns),sum(rows[n]['physical'] for n in ns),sum(rows[n]['nonblank'] for n in ns),sum(len(rows[n]['direct']) for n in ns)]
        sets={'Main':['Patchelf.Main'], 'whole':tops,
              'maintained':[n for n in tops if n not in ['Choice','Prior','Alias']],
              'laws':[n for n in tops if n not in ['Prior','Alias']]}
        costs[kind]={'roots':{k:cost(v) for k,v in sets.items()},
                     'bindings':{n:rows[n] for n in changed+common+adds},
                     'profileComparisonOnly': 'Prior and Alias recover literal old publisher and exercise refusal' if kind=='typed' else None}
        dirs[kind]=(root,env)
    return dirs,costs

def main():
    p=argparse.ArgumentParser();p.add_argument('base',type=Path);p.add_argument('lean',type=Path);p.add_argument('upstream',type=Path)
    p.add_argument('--record',type=Path);a=p.parse_args();sdk=a.lean.resolve();up=a.upstream.resolve()
    assert sha(up.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
    with tempfile.TemporaryDirectory(prefix='patchelf-stored-entry-') as tmp:
        w=Path(tmp);tiers,builds=build(a.base.resolve(),w,sdk)
        f=package.make(FITTED,w/'pkg');f.chmod(0o755)
        old=w/'pkg/upstream';sp.run([up,'--no-clobber-old-sections','--set-rpath','sampled','--output',old,f],check=True);old.chmod(0o755)
        _,cleanenv=tiers['typed']
        def observe(file):
            return json.loads(run([sys.executable,HERE/'package.py',file],f.parent,cleanenv).stdout)
        controls={'src':observe(f),'upstream':observe(old)}
        assert controls['src']['provider']==35 and controls['upstream']['provider']==99
        def invoke(kind,script,args,dest):
            root,env=tiers[kind];r=sp.run([sdk,'--run',root/(script+'.lean'),*map(str,args)],cwd=root,env=env,capture_output=True,text=True)
            return [r.returncode,r.stdout,r.stderr.replace(str(w),'<work>'),sha(dest.read_bytes()) if dest.is_file() else None]
        for kind in tiers:
            for policy in ('rows','default','decline','veto') if kind=='typed' else ('offer','default','fail','damage','veto'):
                for modifier in ('bare','modifier'):
                    out=w/'pkg/out';out.write_bytes(b'SENTINEL');out.chmod(0o755)
                    args=[policy,modifier,f,out];script='Actual'
                    if kind=='typed':args+=['sampled','','0','0'];script='TypedRun'
                    row=invoke(kind,script,args,out)
                    if not row[0]:
                        row.append(observe(out));assert row[-1]['provider']==99 and row[-1]['linux']==0
                        assert row[-1]['object']==controls['src']['object']
                        assert run([up,'--print-rpath',out],w).stdout.strip()=='sampled'
                    controls['-'.join((kind,policy,modifier))]=row
        import runpy
        g=runpy.run_path(str(SCHEDULE.parent/'overlap.py'))
        for label,head in [('separated',b'Z'+KEY[1:31].encode()),('overlap',KEY[:31].encode())]:
            src=w/(label+'.so'); asm=w/'sym.s';sym=KEY[1:]+'-lib/path'
            asm.write_text(g['ASSEMBLY'].read_text().replace('EXPORT_NAME','"'+sym+'"'))
            run(['as',asm,'-o',w/'sym.o'],w);run(['ld','-s','-shared','--hash-style=gnu','-soname',TEXT,'-rpath','/test/'+head.decode()+KEY+'-lib/path',w/'sym.o','-o',src],w)
            for kind in tiers:
                for mask in (127,191,255):
                    out=w/'pkg/out';out.write_bytes(b'SENTINEL')
                    script='EnrolledRun' if kind=='typed' else 'Run'
                    controls[f'{kind}-{label}-{mask}']=invoke(kind,script,['fallback',src,out,TEXT,KEY,482,mask],out)
        if not LIBZ.is_file():raise FileNotFoundError('installed-package origin: '+str(LIBZ))
        for kind in tiers:
            out=w/'pkg/out';out.write_bytes(b'SENTINEL');script='EnrolledRun' if kind=='typed' else 'Run'
            controls[kind+'-installed-libz']=invoke(kind,script,['fallback',LIBZ,out,TEXT,KEY,330925,191],out)
        root,env=tiers['typed']
        controls['typed-original-footprint']=run([sdk,'--run',root/'Alias.lean',f],root,env).stdout.splitlines()
        controls['typed-chmod']=chmod.exercise(w,f,root,env,sdk)
        dest=w/'pkg/blocked';dest.mkdir()
        controls['typed-write-failure']=invoke('typed','TypedRun',['rows','modifier',f,dest,'sampled','','0','0'],dest)
        result={'builds':builds,'controls':controls}
        if a.record:a.record.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
        else:assert result==json.loads((HERE/'results.json').read_text())
if __name__=='__main__':main()
