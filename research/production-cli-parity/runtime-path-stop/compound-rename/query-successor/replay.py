"""Focused ordinary command and actual query-observer replay; no native build."""
import argparse, hashlib, json, os, struct, subprocess, sys
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for k in ['editor','pair-fixtures','designation','callable-fixtures','real-lib','collisions','separated','sdk','lib','cli-lib','output']:
    p.add_argument('--'+k,type=Path,required=True)
a=p.parse_args(); here=Path(__file__).resolve().parent; work=a.output.resolve(); work.mkdir()
def sha(f): return hashlib.sha256(f.read_bytes()).hexdigest()
def run(args,**kw): return subprocess.run([str(x) for x in args],capture_output=True,text=True,**kw)
base=[sys.executable,here.parent/'semantic-successor/replay.py']
for k in ['editor','pair-fixtures','designation','callable-fixtures','real-lib']:base+=['--'+k,getattr(a,k.replace('-','_'))]
r=run(base+['--output',work/'ordinary']); assert r.returncode==0,(r.stdout,r.stderr)
env=dict(os.environ,LEAN_PATH=f'{a.lib.resolve()}:{a.cli_lib.resolve()}')
lean=a.sdk.resolve()/'bin/lean'
r=run([lean,'-DwarningAsError=true',here/'QueryCheck.lean','-o',work/'QueryCheck.olean'],env=env); assert r.returncode==0,(r.stdout,r.stderr)
queries=[]
for shape in ['whole','suffix']:
    for style in ['gnu','both']:
        src=a.callable_fixtures/(shape+'-'+style+'-split.so')
        for ending,accept in [('.so',False),('-separated.so',True)]:
            dst=a.separated/(shape+'-'+style+ending)
            r=run([lean,'--run',here/'QueryCheck.lean',src,dst],env=env)
            assert (r.returncode==0)==accept,(dst,r.stdout,r.stderr)
            queries.append(dict(input=sha(src),target=sha(dst),accepted=accept,text=r.stdout))
lookup='''import ctypes,json,sys
z=ctypes.CDLL(sys.argv[1]);r={}
for n in sys.argv[2:]:
 try:r[n]=getattr(z,n)()
 except AttributeError:r[n]=None
print(json.dumps(r))
'''
def hits(f):
    r=run([sys.executable,'-c',lookup,f,'path','pbSh','pati']);assert r.returncode==0,(r.stdout,r.stderr)
    return json.loads(r.stdout)
common=[]; mp=work/'rename.map';mp.write_text('pbSh pati\n')
for style in ['gnu','both']:
    src=a.collisions/(style+'.so'); out=work/(style+'.so'); before=sha(src)
    r=run([a.editor,'--remove-rpath','--rename-dynamic-symbols',mp,'--output',out,src])
    assert r.returncode==0,(r.stdout,r.stderr)
    assert before==sha(src) and hits(out)=={'path':42,'pbSh':None,'pati':None}
    # Independently instantiate the target linked symbol/pool interpretation in
    # the runtime DYNAMIC declarations, leaving its emitted hash unchanged.
    b=bytearray(out.read_bytes()); ph=struct.unpack_from('<Q',b,32)[0];pn=struct.unpack_from('<H',b,56)[0]
    sh=struct.unpack_from('<Q',b,40)[0];sn=struct.unpack_from('<H',b,60)[0]
    ss=[struct.unpack_from('<IIQQQQIIQQ',b,sh+64*i) for i in range(sn)]
    sym=next(s for s in ss if s[1]==11);pool=ss[sym[6]]
    dp=next(struct.unpack_from('<IIQQQQQQ',b,ph+56*i) for i in range(pn) if struct.unpack_from('<I',b,ph+56*i)[0]==2)
    for pos in range(dp[2],dp[2]+dp[5],16):
        tag=struct.unpack_from('<Q',b,pos)[0]
        if not tag:break
        if tag in [5,6]:struct.pack_into('<Q',b,pos+8,pool[3] if tag==5 else sym[3])
    linked=work/(style+'-linked.so');linked.write_bytes(b)
    assert hits(linked)=={'path':None,'pbSh':None,'pati':42}
    common.append(dict(source=before,emitted=sha(out),linked_interpretation=sha(linked)))
(work/'results.json').write_text(json.dumps(dict(ordinary=11,query_pairs=queries,common=common),indent=2)+'\n')
print('11 ordinary cases, 8 query comparisons, 2 productive dual-view common GNU cases passed')
