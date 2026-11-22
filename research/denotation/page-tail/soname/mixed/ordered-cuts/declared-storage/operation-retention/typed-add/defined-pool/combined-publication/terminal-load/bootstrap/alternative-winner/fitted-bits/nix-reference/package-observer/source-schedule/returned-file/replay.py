"""Replay the returned-file law against the unchanged ordinary publisher."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse, gzip, hashlib, json, os, runpy, shutil, subprocess as sp, sys, tempfile

P=Path(__file__).resolve().parent
Q=P.parent
sys.path.insert(0,str(Q));sys.path.insert(0,str(Q.parent))
import overlap
import reader
parent=runpy.run_path(str(Q/'replay.py'))
product=json.loads((Q/'verified.json').read_text())['build']
proof=json.loads((Q/'reader.json').read_text())
bootstrap=json.load(gzip.open(next(d for d in P.parents if d.name=='bootstrap')/'bindings.json.gz'))['modules']
history=next(d for d in P.parents if d.name=='research')/'production-cli-parity/dual-path-provider/package-contract/all-runpaths/stored-index/shared-realization/fitting/ordinary/coverage/pool-one-write/loaded-image/native-split-zero/public-fit/supported/normalized-blocks/ObjectPayloadSupport.lean'
NAMES=['Payload','Tail','TailResources','Returned','Delivery','AcquireWindow','Applied','Try']
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()

def cases(w):
    sources={}
    for label, prefix in [('separated',b'Z'+overlap.KEY[1:31]),('overlap',overlap.KEY[:31])]:
        src=w/(label+'.so');asm=w/'input.s'
        symbol=(overlap.KEY[1:]+b'-lib/path').decode()
        old=(b'/test/'+prefix+overlap.KEY+b'-lib/path').decode()
        asm.write_text(overlap.ASSEMBLY.read_text().replace('EXPORT_NAME','"'+symbol+'"'))
        sp.run(['as',asm,'-o',w/'input.o'],check=True)
        sp.run(['ld','-s','-shared','--hash-style=gnu','-soname',overlap.WANTED,'-rpath',old,w/'input.o','-o',src],check=True)
        assert sha(src)==proof['controls'][label+'191']['source']
        sources[label]=src
    b=bytearray(sources['separated'].read_bytes());b[482]=51
    sources['header']=w/'header.so';sources['header'].write_bytes(b)
    return sources

def check(w,sdk,tiers):
    upper=w/'new';upper.mkdir();files=cases(w)
    rows=bootstrap|product['recompiled']|proof['new']
    assert sha(sdk/'lean')==product['sdk']
    base=json.load(gzip.open(Q.parents[2]/'ordinary-source/parent-vm.json.gz'))['facets']
    for n,r in rows.items():
        ext=(base[n] if n in bootstrap and n not in product['recompiled'] else r.get('facets',{'.olean':r.get('olean')}))
        for suffix,h in ext.items():
            path=next(d/(n.replace('.','/')+suffix) for d in tiers if (d/(n.replace('.','/')+suffix)).is_file())
            assert sha(path)==h,(n,suffix)
    for n in ['Applied','Delivery','Returned','Tail','TailResources','Try','Boundary','Audit']:
        shutil.copyfile(P/(n+'.lean'),upper/(n+'.lean'))
    assert sha(history)=='dffc73d3cb156190bb2639f9ff76575861153278cd2904236fc891cb2a12da4e'
    source=history.read_text().split('theorem objectValues_eq')[0].replace('import SectionSupport','import Patchelf.Elf.StoredNeeded').replace(
        'namespace VersionSupport','namespace VersionSupport\nabbrev physical (src : ByteArray) (ws : Words) (s : Span) := Licensed src ws [s]')
    (upper/'Payload.lean').write_text(source+'end VersionSupport\n')
    sp.run(['patch','--silent','-o',upper/'AcquireWindow.lean',Q/'AcquireWindow.lean',P/'reify.patch'],check=True)
    paths=[upper,*tiers];env=dict(os.environ,PATH=str(sdk)+':'+os.environ['PATH'],LEAN_PATH=os.pathsep.join(map(str,paths)))
    def run(*cmd,extra=None,good=True):
        p=sp.run(cmd,cwd=upper,env=env|(extra or {}),text=True,capture_output=True)
        if good and p.returncode:raise RuntimeError((cmd,p.stdout,p.stderr))
        return p
    def cost(graph,names):
        latest=set(names);seen=set()
        while latest:
            seen.update(latest);latest={d for n in latest for d in graph[n]['direct']}-seen
        return [len(seen),sum(graph[n]['physical'] for n in seen),sum(len(graph[n]['direct']) for n in seen)]
    maintained=['Patchelf.Main','Run','Transaction','Original','AcquireWindow']
    before=cost(rows,maintained)
    details={}
    for n in NAMES:
        f=n+'.lean';run(sdk/'lean','-DwarningAsError=true','-o',n+'.olean',f)
        deps=run(sdk/'lean','--deps',f).stdout.splitlines()
        direct=sorted({'.'.join(Path(q).relative_to(t).with_suffix('').parts) for t in paths for q in deps if Path(q).is_relative_to(t)})
        details[n]=dict(source=sha(upper/f),olean=sha(upper/(n+'.olean')),physical=len((upper/f).read_text().splitlines()),direct=direct)
    kd=run(sdk/'leanchecker','--fresh','Applied');audit=run(sdk/'lean','-DwarningAsError=true','Audit.lean').stdout.strip()
    outcomes={}
    for name, row in proof['controls'].items():
        if row['witness'] is not None:continue
        src=next(f for k,f in files.items() if name.startswith(k)) if not name.startswith(('rowNeighbor','otherRow')) else files['header']
        dest=w/(name+'.out');dest.write_bytes(b'sentinel')
        envCase={'PATCH_RETURNED_INPUT':str(src),'PATCH_RETURNED_OUT':str(dest),'PATCH_RETURNED_VA':str(row['va']),'PATCH_RETURNED_MASK':str(row['mask'])}
        observed=run(sdk/'lean','-DwarningAsError=true','Try.lean',extra=envCase,good=False)
        clean=observed.stdout.strip().replace(str(upper)+'/','')
        if row['qualifier'].startswith('licensed'):
            assert observed.returncode==0 and sha(dest)==row['publishedSHA'] and 'file=true warning=true' in clean,(name,clean)
        else:assert observed.returncode!=0 and dest.read_bytes()==b'sentinel',(name,clean)
        outcomes[name]={'exit':observed.returncode,'output':sha(dest),'trace':clean,'stderr':observed.stderr.strip()}
    boundary=run(sdk/'lean','-DwarningAsError=true','Boundary.lean',extra={'PATCH_RETURNED_SOURCE':str(files['separated'])}).stdout.strip()
    assert 'byte=0 source=Except.ok true ordinary=Except.ok (true, true)' in boundary and 'initial LOAD tail overlaps an owned output' in boundary
    rows.update(details)
    return dict(details=details,audit=audit,boundary=boundary,controls=outcomes,parent=before,
                endpoint=cost(rows,['Applied']),matched=cost(rows,maintained+['Try']))

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('sdk',type=Path);ap.add_argument('tiers',type=Path,nargs='+')
    ap.add_argument('--base',action='store_true',help='reconstruct the two changed normal modules and reader on an authenticated 15113183 prefix')
    ap.add_argument('--record',type=Path);a=ap.parse_args();sdk=a.sdk.resolve();tiers=[p.resolve() for p in a.tiers]
    with tempfile.TemporaryDirectory(prefix='patchelf-returned-offer-') as temp:
        w=Path(temp)
        if a.base:
            assert len(tiers)==1
            st=w/'product';st.mkdir()
            src,env,metadata=parent['graph'](st,tiers[0],sdk/'lean');assert metadata==product
            tier=w/'reader';tier.mkdir()
            data=json.load(gzip.open(Q.parents[2]/'ordinary-source/validator-source.json.gz'))
            (tier/'NoteMemoryView.lean').write_text(data['NoteMemoryView'])
            shutil.copyfile(reader.HEADER,tier/'HeaderByte.lean')
            for n in reader.NAMES[2:]:shutil.copyfile(Q/(n+'.lean'),tier/(n+'.lean'))
            tiers=[tier,src,*tiers]
            for n in reader.NAMES:
                sp.run([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],cwd=tier,
                       env=dict(env,LEAN_PATH=os.pathsep.join(map(str,tiers))),check=True)
        r=check(w,sdk,tiers);data=json.dumps(r,sort_keys=True,indent=2)+'\n'
        if a.record:a.record.write_bytes(gzip.compress(data.encode(),mtime=0))
        else:assert json.loads(gzip.decompress((P/'verified.json.gz').read_bytes()))==r
        print(r['audit'],r['parent'],r['endpoint'],r['matched'],len(r['controls']))
