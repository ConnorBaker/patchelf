"""Exercise the finite swapped-source cover and compare the actual registered interpretations."""
import argparse,hashlib,json,os,shutil,struct,subprocess
from pathlib import Path
from cover import cover
p=argparse.ArgumentParser()
for k in ('worlds','out','lake','mathlib','imports','low-imports','reader','prior'):
    p.add_argument('--'+k,type=Path,required=True)
args=p.parse_args(); here=Path(__file__).resolve().parent; out=args.out.resolve();out.mkdir(parents=True,exist_ok=False)
sha=lambda b:hashlib.sha256(b).hexdigest()
def lean(impl,imports,*argv):
    env={k:os.environ[k] for k in ('HOME','LANG','LC_ALL','TMPDIR','PATH') if k in os.environ}
    env['LEAN_PATH']=str(imports.resolve())
    r=subprocess.run([args.lake.resolve(),'env','lean','-DwarningAsError=true','--run',impl.resolve(),*argv],env=env,cwd=args.mathlib,text=True,capture_output=True,check=True)
    return r.stdout
def native(path,lib,dependency):
    env={'PATH':'/usr/bin:/bin','LANG':'C'}
    if dependency:env['LD_LIBRARY_PATH']=str(lib.resolve())
    return [subprocess.run([path],env=env|({'LD_BIND_NOW':'1'} if now else {}),capture_output=True,timeout=10).returncode for now in (False,True)]
def runs(data,other):
    assert len(data)==len(other);result=[]
    for i,(a,b) in enumerate(zip(data,other)):
        if a==b:continue
        if result and result[-1][0]+result[-1][1]==i: result[-1][1]+=1
        else:result.append([i,1])
    return result
def live_pool(views,pool):
    declared=views['declared']['ok']
    strings={bytes(x) for x in declared if x is not None}
    strings.update(bytes(text) for tag,text in views['paths']['ok'][1] if tag==1)
    need,defs=views['gnu']['ok'];assert defs is None
    for family in need:
        for file,(_,aux) in family:
            strings.add(bytes(file))
            strings.update(bytes(name) for name,_ in aux)
    parts=set(pool[:-1].split(b'\0'));assert parts-{b''}==strings
    assert pool[0]==pool[-1]==0 and all(pool.count(s+b'\0')==1 for s in strings)
    occupied={0}
    for s in strings:
        a=pool.index(s+b'\0');occupied.update(range(a,a+len(s)+1))
    assert occupied==set(range(len(pool)))
    return sorted(s.decode() for s in strings)
cases={}
for mode in ('now','lazy'):
    w=(args.worlds/mode).resolve();case=out/mode;case.mkdir();lib=case/'lib';lib.mkdir()
    provider=lib/'libboth.so';shutil.copyfile(w/'libboth.so',provider)
    source=case/'source';shutil.copyfile(w/(mode+'-swap'),source);source.chmod(0o755)
    src=source.read_bytes();target,layout=cover(src);middle=case/'middle';middle.write_bytes(target);middle.chmod(0o755)
    final=case/'removed';lean(here/'Remove.lean',args.imports,middle,final);final.chmod(0o755)
    output=final.read_bytes()
    unsafe=w/(mode+'-swap-lean.middle')
    physical=bytearray(target)
    dyn=layout['dynamic']; live,=[i for i in range(dyn[0],dyn[0]+dyn[2],16)
                                   if struct.unpack_from('<Q',physical,i)[0]==23]
    assert struct.unpack_from('<Q',physical,live+8)==(0x818,)
    struct.pack_into('<Q',physical,live+8,0x560)
    rebound=case/'section-jmprel';rebound.write_bytes(physical);rebound.chmod(0o755)
    files=[source,middle,final,unsafe,rebound]
    rows=[json.loads(r)['reads'] for r in lean(args.reader,args.imports,*files).splitlines()]
    assert len(rows)==5 and all('ok' in v for row in rows for v in row.values())
    for row in rows[1:3]:
        assert all(row[k]==rows[0][k] for k in rows[0] if k!='paths')
        assert row['paths']['ok'][1]==rows[0]['paths']['ok'][1]
    assert rows[0]['paths']==rows[2]['paths'] and rows[1]['paths']['ok'][0]==[[29,list(b'$ORIGIN/lib')]]
    assert rows[3]['geometry']!=rows[0]['geometry'] and rows[-1]['demand']!=rows[0]['demand']
    forced=[native(f,lib,True) for f in files];isolated=[native(f,lib,False) for f in files[:3]]
    assert forced==[[22,22],[22,22],[22,22],[11,11],[11,11]]
    assert isolated==[[127,127],[22,22],[127,127]]
    ptr,sz=layout['jmprel'],dict(((row[0],row[1][0]) for row in rows[0]['geometry']['ok']))[layout['jmprel']]
    assert ptr==0x818 and src[ptr:ptr+sz]==target[ptr:ptr+sz]==output[ptr:ptr+sz]
    assert src[0x560:0x560+sz]==target[0x560:0x560+sz]==output[0x560:0x560+sz]
    assert src[ptr:ptr+sz]!=src[0x560:0x560+sz]
    refusal=lean(here/'LowReady.lean',args.low_imports,source).strip()
    assert refusal=='refused no compatible vacant runtime string span'
    d=layout['dynamic'];unit,diff=16,runs(target,output)
    assert all(d[0]<=a and a+n<=d[0]+d[2] for a,n in diff)
    assert source.read_bytes()==src and provider.read_bytes()==(w/'libboth.so').read_bytes()
    def old_refusal(path):
        env={k:os.environ[k] for k in ('HOME','LANG','LC_ALL','TMPDIR','PATH') if k in os.environ}
        env['LEAN_PATH']=str(args.imports.resolve())
        res=subprocess.run([args.lake.resolve(),'env','lean','--run',args.prior.resolve(),path,'$ORIGIN/lib',case/'failed-middle',case/'failed-end'],env=env,cwd=args.mathlib,text=True,capture_output=True)
        assert res.returncode!=0 and not (case/'failed-middle').exists() and not (case/'failed-end').exists()
        return res.stderr.strip()
    prior=old_refusal(source); kind='PHT observer' if mode=='lazy' else 'stale source GOT0'
    assert kind in prior
    if mode=='now':
        probe=case/'first-got';b=bytearray(src);assert struct.unpack_from('<Q',b,0xff88)==(0,)
        struct.pack_into('<Q',b,0xff88,0x1fdc8);probe.write_bytes(b)
        probe_result=old_refusal(probe); assert 'PHT observer' in probe_result
    else:probe_result=None
    assert all(rows[4][k]==rows[1][k] for k in ('paths','gnu','declared'))
    assert all(rows[4][k]!=rows[1][k] for k in ('geometry','demand'))
    cases[mode]=dict(prior=prior,firstGotAblation=probe_result,
      onlyJmprelSelectorBytes=runs(target,physical),onlyJmprelChangedObservers=[k for k in rows[1] if rows[1][k]!=rows[4][k]],hashes=[sha(f.read_bytes()) for f in files],provider=sha(provider.read_bytes()),
      sourcePoolNames=live_pool(rows[0],src[0x3a0:0x3a0+183]),planner=refusal,layout=layout,
      sourceToMiddleByteRuns=runs(src,target),middleToFinalByteRuns=diff,
      dynamicJmprel=sha(src[ptr:ptr+sz]),sectionJmprel=sha(src[0x560:0x560+sz]),
      withProvider=forced,runpathOnly=isolated,registered=[{k:sha(json.dumps(v,sort_keys=True).encode()) for k,v in r.items()} for r in rows])
print(json.dumps(cases,indent=2))
