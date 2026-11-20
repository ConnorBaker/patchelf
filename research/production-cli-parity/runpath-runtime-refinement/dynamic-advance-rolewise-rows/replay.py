"""Usage: python3 replay.py GIT_ROOT LEAN MATCHED_PARENT_IMPORTS"""
import ctypes, gzip, hashlib, json, os, pathlib, platform, subprocess, sys, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
repo,lean,imports=(Path(a).resolve() for a in sys.argv[1:])
pin='cac75cb5c48be66f862cd7b8a2fd8b378b08e26c'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory() as tmp:
    w=Path(tmp); (w/'src/Patchelf/Elf').mkdir(parents=True)
    m=Path('Patchelf/Elf/PathDynamicAdvance.lean')
    module=w/'src'/m; lib=w/'lib'
    module.write_bytes(subprocess.check_output(['git','-C',repo,'show',pin+':lean/'+str(m)]))
    assert sha(module)=='e9b22a17273ec56b35c25a408274a62b3861640834cfd8996c8fa0d1f9d4a482'
    for sub in ['','Patchelf','Patchelf/Elf']:
        (lib/sub).mkdir(exist_ok=True)
        for p in (imports/sub).iterdir():
            n=p.relative_to(imports); s=str(n)
            if s in ['Patchelf','Patchelf/Elf'] or s.startswith('Patchelf/Elf/PathDynamicAdvance.'):continue
            (lib/n).symlink_to(p)
    env=dict(os.environ,LEAN_PATH=str(lib))
    subprocess.run([lean,'-DwarningAsError=true','-DmaxHeartbeats=200000','-o',lib/m.with_suffix('.olean'),m],cwd=w/'src',env=env,check=True)
    (w/'base.so').write_bytes(gzip.decompress((here.parent/'dynamic-advance-name-counter/base.so.gz').read_bytes()))
    subprocess.run([sys.executable,here/'make.py',w/'base.so',w],check=True)
    subprocess.run([sys.executable,here/'addflag.py',w],check=True)
    def run(*args):
        return subprocess.check_output([lean,'--run',here/'Observe.lean',*args],env=env,text=True).strip()
    results=[]
    for prefix in ['', 'flags-']:
        c=w/(prefix+'control.so'); s=w/(prefix+'counter.so'); ct=w/(prefix+'control-out.so'); t=w/(prefix+'counter-out.so')
        assert run('set',c,ct)=='ok'
        assert run('set',s,t)=='refused independent DYNAMIC meanings differ' and not t.exists()
        assert len(set(p.stat().st_size for p in [c,s,ct]))==1
        source=s.read_bytes(); before=c.read_bytes(); out=ct.read_bytes()
        changes=[i for i,(a,b) in enumerate(zip(before,out)) if a!=b]
        assert all(source[i]==before[i] for i in changes)
        held=bytearray(source)
        for i in changes: held[i]=out[i]
        t.write_bytes(held)
        report=run('check',s,t)
        assert 'sameSourceStrings=true ownRows=true ownMeaning=true' in report
        assert 'Except.error "independent DYNAMIC meanings differ"' in report
        native=None
        if platform.machine()=='aarch64' and sys.platform=='linux':
            for f in [s,t]:
                subprocess.run([sys.executable,'-c','import ctypes,sys; h=ctypes.CDLL(sys.argv[1]); fn=h.stub; fn.restype=None; fn()',f],check=True)
            native='dlopen, dlsym and stub() returned in separate processes'
        results.append(dict(case=prefix+'counter',source=sha(s),held=sha(t),changed=changes,reacquired=report,native=native))
    print(json.dumps(results,indent=2))
