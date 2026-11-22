"""Check the same-module change and both registered readings on the normal typed product."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, runpy, shutil, subprocess as sp, tempfile
HERE=Path(__file__).resolve().parent
P=HERE.parent
GRAPH=json.loads(gzip.decompress((P/'selection/bindings.json.gz').read_bytes()))['modules']
SDK_SHA=json.loads(gzip.decompress((P.parent/'role-election/reader-factoring/bindings.json.gz').read_bytes()))['sdk']
def check(sdk,lib,work):
    sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    assert sha(sdk/'lean')==SDK_SHA
    seen=set()
    def visit(n):
        if n in seen:return
        seen.add(n);r=GRAPH[n];f=n.replace('.','/')
        for ext,h in r['facets'].items():assert sha(lib/(f+ext))==h,(n,ext)
        for k in r['direct']:visit(k)
    visit('Apply')
    upper=work/'proof';upper.mkdir()
    env=os.environ|{'PATH':str(sdk)+':'+os.environ['PATH'],'LEAN_PATH':str(upper)+':'+str(lib)}
    def call(*args,good=True):
        r=sp.run(args,cwd=upper,env=env,capture_output=True,text=True)
        if good and r.returncode:raise RuntimeError((args,r.stdout,r.stderr))
        return r
    old=P/'WindowPolicy.lean';shutil.copyfile(old,upper/old.name)
    call('patch','-s','-p1','-i',HERE/'policy.patch')
    fixed=(upper/old.name).read_text()
    (upper/'Integrated.lean').write_text(fixed.replace('def windowChoice','def integratedChoice'))
    shutil.copyfile(old,upper/old.name)
    for n in ['Supplement','Equal','Exercise']:shutil.copyfile(HERE/(n+'.lean'),upper/(n+'.lean'))
    for n in ['WindowPolicy','Supplement','Integrated','Equal','Exercise']:
        call(sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000','-o',n+'.olean',n+'.lean')
    call(sdk/'leanchecker','--fresh','Equal')
    app=work/'package';src=runpy.run_path(str(P/'package.py'))['make'](P.parent.parents[2],app)
    original=src.read_bytes()
    assert sha(src)=='59970b29a50c9ec71263f52982192389855b3e58edaf4c67ed98873d584f19ea'
    expected=original[:448]+b'\x08'+original[449:]
    equal=app/'unchanged';equal.write_bytes(expected)
    key='sdfjjsa4m5m5pddbg7qqd7zymszfpnm3';assert len(key.encode())==32 and key.encode() not in original
    present=app/'present';present.write_bytes(original+key.encode())
    rows={}
    for name,source,va,mask,op in [
        ('changed-not-visible',src,0x4001c0,0,'no-clobber'),('changed-visible',src,0x4001c0,22,'no-clobber'),
        ('outside',src,0x400170,255,'no-clobber'),('neighbor',src,0x4001c1,0,'no-clobber'),
        ('prior-equal-byte',src,0x400140,255,'no-clobber'),('repeat',equal,0x4001c0,255,'no-clobber'),
        ('present-key',present,0x4001c0,0,'no-clobber'),('new-origin',src,0x4001c0,0,'other'),
        ('below-first',src,7,0,'probe')]:
        rows[name]={}
        for mode in ['old','new','checked']:
            out=app/'out';out.write_bytes(b'original destination')
            result=call(sdk/'lean','-DwarningAsError=true','--run','Exercise.lean',mode,source,out,op,'sampled',key,str(va),str(mask),good=False)
            data=out.read_bytes();rows[name][mode]=dict(exit=result.returncode,stdout=result.stdout.strip(),stderr=result.stderr.strip(),
                kind='sentinel' if data==b'original destination' else 'original' if data==source.read_bytes() else 'rows' if data==expected else 'other',
                size=len(data),sha=sha(out))
    return dict(rows=rows,source=hashlib.sha256(fixed.encode()).hexdigest(),counts={
        'baseModules':len(seen),'baseLines':sum(GRAPH[n]['physical'] for n in seen),'oldPolicy':len(old.read_bytes().splitlines()),
        'newPolicy':len(fixed.splitlines()),'oldNonblank':sum(bool(x.strip()) for x in old.read_text().splitlines()),
        'newNonblank':sum(bool(x.strip()) for x in fixed.splitlines())},
        facets={n:sha(upper/(n+'.olean')) for n in ['WindowPolicy','Supplement','Integrated','Equal','Exercise']})
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('sdk',type=Path);p.add_argument('final',type=Path);a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='package-window-identity-') as d:
        result=check(a.sdk.resolve(),a.final.resolve(),Path(d))
        assert result==json.loads((HERE/'verified.json').read_text());print(result['counts'])
