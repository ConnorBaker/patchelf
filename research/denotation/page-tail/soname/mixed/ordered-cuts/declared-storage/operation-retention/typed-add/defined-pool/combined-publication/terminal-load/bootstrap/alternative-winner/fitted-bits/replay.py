"""Rebuild only the research modules against the frozen 151131 VM and run the ELF, native and upstream comparisons."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import argparse,gzip,hashlib,json,os,shutil,struct,subprocess,tempfile
from inputs import HERE,sources,make

def sha(b):return hashlib.sha256(b).hexdigest()
def load(p):return json.loads(gzip.decompress(p.read_bytes()))
def replay(sdk,flat,upstream):
    repo=Path(subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
    parent=load(HERE.parents[1]/'bindings.json.gz')
    assert sha((sdk/'lean').read_bytes())==parent['sdk']
    for n,m in parent['modules'].items():
        rel=n.replace('.','/')
        git,revision,path=(repo/'lean/.lake/packages/Cli',parent['Cli'],rel) if n.startswith('Cli.') else (repo,parent['source'],'lean/'+rel)
        assert sha(subprocess.check_output(['git','-C',git,'show',revision+':'+path+'.lean']))==m['source']
        for ext,h in m['facets'].items():assert sha((flat/(rel+ext)).read_bytes())==h
    assert sha(upstream.read_bytes())=='48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
    with tempfile.TemporaryDirectory(prefix='patchelf-masked-fit-') as temp:
        w=Path(temp);env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(w)+':'+str(flat)}
        def invoke(argv,check=True):
            p=subprocess.run(argv,cwd=w,env=env,capture_output=True,timeout=120)
            if check and p.returncode:raise ValueError((argv,p.returncode,p.stdout[-1200:],p.stderr[-1200:]))
            return p
        sources(repo,w);make(w)
        for p in HERE.glob('*.lean'):shutil.copyfile(p,w/p.name)
        shutil.copyfile(HERE.parent/'Counter.lean',w/'Counter.lean')
        specs='Entry Bits Fitted Source ReadSlot WholeEq'.split()
        graph={}
        for n in specs+['Check','Every','From','Whole']:
            text=(w/(n+'.lean')).read_bytes()
            deps=invoke([sdk/'lean','--deps',n+'.lean']).stdout.decode().splitlines()
            direct=sorted('.'.join(q.relative_to(prefix).with_suffix('').parts) for q in map(Path,deps) for prefix in [w,flat] if q.is_relative_to(prefix))
            argv=[sdk/'lean','--root=.','-DwarningAsError=true','-DmaxHeartbeats=200000']
            if n in specs:argv+=['-o',n+'.olean']
            invoke([*argv,n+'.lean'])
            graph[n]={'physical':len(text.splitlines()),'source':sha(text),'direct':direct}
            if n in specs:graph[n]['olean']=sha((w/(n+'.olean')).read_bytes())
        invoke([sdk/'leanchecker','WholeEq','Source','Bits'])
        axs=invoke([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','Audit.lean']).stdout.decode().strip()
        args=[sdk/'lean','--root=.','-DwarningAsError=true','-DmaxHeartbeats=200000','--run']
        def run(script,*params,check=True):return invoke([*args,script+'.lean',*map(str,params)],check)
        def command(mode,profile,output):
            run('Counter',mode,profile,'watched','x',output)
        command('ordinary','plain','ordinary-plain');command('later','exit','later-exit')
        assert sha((w/'ordinary-plain').read_bytes())=='41e97b9cceb0f733656a3a814cbcd6cffcd7a6e8d9d8f4e2a0f5b8952bf7b44c'
        for n in ['soname','object','terminator']:
            b=bytearray((w/'ordinary-plain').read_bytes())
            for i,(x,y) in enumerate(zip((w/'watched').read_bytes(),(w/(n+'-src')).read_bytes())):
                if x!=y:b[i]=y
            (w/(n+'-base')).write_bytes(b)
        def observed(path):
            b=path.read_bytes()
            ans={'size':len(b),'sha256':sha(b)}
            if b!=b'sentinel':
                ans['nativeExit']=invoke([path],False).returncode
                rows=invoke(['readelf','-Wd',path]).stdout.decode().splitlines()
                ans['dynamicNames']=[l.split('(',1)[1].split(')',1)[0]+' '+l.split('[',1)[1].split(']',1)[0] for l in rows if any(k in l for k in ['(RUNPATH)','(RPATH)','(SONAME)'])]
                ans['eightXLines']=sum(b'XXXXXXXX' in l for l in invoke(['strings',path]).stdout.splitlines())
                ans['oldFull']=b'/original/long' in b;ans['oldTen']=b'/original/' in b
                ans['atOldSlot']=b[341:356].hex()
            return ans
        direct=[('watched','ordinary-plain','preferred',0,0),('watched','ordinary-plain','mask',8,8),('watched','ordinary-plain','mask',8,255),('watched','ordinary-plain','mask',255,8),('watched','ordinary-plain','mask',255,255),('watched','ordinary-plain','mask',0,8),('watched','later-exit','direct',0,255),('watched','later-exit','direct',0,8)]
        direct.extend((n+'-src',n+'-base','mask',mask,mask) for n in ['soname','object','terminator'] for mask in [8,255])
        cases=[('Check',*a) for a in direct]
        cases += [('Whole',src,opt) for src in ['watched','ten-src','first-src','object-src','soname-src','terminator-src'] for opt in ['extra','default']]
        cases += [('From',src,m) for src in ['watched','ten-src','object-src','soname-src','terminator-src'] for m in [0,8,255]]
        def exercise(row):
            script,*params=row;n='.'.join(map(str,row));dest=w/('dest-'+n);dest.write_bytes(b'sentinel');dest.chmod(0o755)
            p=run(script,*params,dest.name,check=False)
            return n,dict(source=sha((w/params[0]).read_bytes()),exit=p.returncode,stdout=p.stdout.decode(),stderr=p.stderr.decode(),dest=observed(dest))
        with ThreadPoolExecutor(max_workers=3) as e:out=dict(e.map(exercise,cases))
        every=run('Every','watched').stdout.decode().strip()
        reference={}
        for n in ['watched','ten-src','object-src','soname-src','terminator-src']:
            path=w/('up-'+n);invoke([upstream,'--set-rpath','x','--output',path,n]);reference[n]=observed(path)
        return dict(product=parent['source'],graph=graph,axioms=axs,every=every,controls=out,upstream=reference)
def main():
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('sdk',type=Path);a.add_argument('flat',type=Path);a.add_argument('upstream',type=Path);a.add_argument('--record',action='store_true');x=a.parse_args()
    result=replay(x.sdk.resolve(),x.flat.resolve(),x.upstream.resolve())
    if x.record:(HERE/'results.json.gz').write_bytes(gzip.compress(json.dumps(result,indent=2,sort_keys=True).encode(),mtime=0))
    else:assert result==load(HERE/'results.json.gz')
    print(result['axioms'],result['every'],len(result['controls']))
if __name__=='__main__': main()
