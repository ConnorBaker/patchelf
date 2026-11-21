"""Trace the exact normal AArch64 native; own scratch is always removed."""
import argparse,gzip,hashlib,json,os,subprocess,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
NATIVE='24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768'
SOURCE='7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519'
RESULT='dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def inspect(e):
    assert len(e)==28
    enters=[x for x in e if x['event']=='enter']
    def one(name,event='return'):
        xs=[x for x in e if x['name']==name and x['event']==event];assert len(xs)==1,(name,xs);return xs[0]
    assert not {'ordinaryBody','flagPathResult','storedFallback','shortenedFallback'}.intersection(x['name'] for x in enters)
    first=one('fittedWriter')['result'];assert first['tag']==1 and first['runResultTag']==0
    selected=first['bytes'];assert selected['sha256']==RESULT
    checks=[x['result'] for x in e if x['name']=='check' and x['event']=='return']
    assert [x['tag'] for x in checks]==[0,0,1]
    assert one('finish','enter')['byteArgs']['4']['pointer']==selected['pointer']
    for name in ['finish','chooseSet','storedMode','occurrenceCheck','restore','preferred']:
        r=one(name)['result'];assert r['bytes']==selected,(name,r)
    for name in ['publishPathOrNeeded','publishFlagFile']:
        assert one(name,'enter')['byteArgs']['4']==selected
        assert one(name)['result']['tag']==0
    assert one('flagFile')['result']['tag']==0
    assert one('storedMode','enter')['byteArgs']['0']['sha256']==SOURCE
    return 'fitted first candidate wins through storedMode/preferred/publication'
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--native',type=Path,required=True);p.add_argument('--bash',type=Path,required=True);p.add_argument('--report',type=Path);a=p.parse_args();assert sha(a.bash)==SOURCE
    with tempfile.TemporaryDirectory(prefix='ordinary-ingress-') as tmp:
        d=Path(tmp);native=d/'native'
        if a.native.suffix=='.zst':
            with native.open('wb') as f:subprocess.run(['zstd','-dc',str(a.native)],stdout=f,check=True)
        else:native.write_bytes(a.native.read_bytes())
        assert sha(native)==NATIVE;native.chmod(0o700)
        script=d/'trace.gdb';events=d/'events.json'
        script.write_text('set pagination off\nset confirm off\nset debuginfod enabled off\nset disable-randomization off\npython\nTRACE_OUTPUT='+repr(str(events))+'\nend\nsource '+str(HERE/'trace.py')+'\nrun\n')
        out=d/'out';cmd=['gdb','-q','-batch','-x',str(script),'--args',str(native),'--force-rpath','--set-rpath','$ORIGIN/../lib','--output',str(out),str(a.bash.resolve())]
        env=dict(os.environ);env.pop('PATCHELF_DEBUG',None);env.pop('LD_PRELOAD',None)
        r=subprocess.run(cmd,capture_output=True,text=True,env=env);assert r.returncode==0,(r.stdout,r.stderr)
        assert out.is_file() and sha(out)==RESULT and sha(a.bash)==SOURCE
        e=json.loads(events.read_text());print(inspect(e))
        if a.report:a.report.write_text(json.dumps({'events':e,'gdb_output':r.stdout+r.stderr,'output_sha256':sha(out)},indent=2)+'\n')
