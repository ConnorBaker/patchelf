"""Compare stationary MIPS admission, physical string references and real lookup."""
import argparse, concurrent.futures, gzip, hashlib, json, shutil, struct, subprocess, tempfile
from pathlib import Path

p=argparse.ArgumentParser()
for k in ('repo','baseline','candidate','upstream','qemu','sysroot','reader','out'):
    p.add_argument('--'+k, type=Path, required=True)
a=p.parse_args()
def original(name):
    key='471decca:research/production-cli-parity/foreign-official-mips-pages/version-filename-origin/'+name+'.gz'
    return gzip.decompress(subprocess.check_output(['git','-C',a.repo,'show',key]))
def sha(b): return hashlib.sha256(b).hexdigest()
def tables(b):
    sh=struct.unpack_from('<I',b,32)[0]; width,n=struct.unpack_from('<HH',b,46)
    secs=[struct.unpack_from('<10I',b,sh+i*width) for i in range(n)]
    dyn=next(s for s in secs if s[1]==6); pool=secs[dyn[6]]
    rows=list(struct.iter_unpack('<II',b[dyn[4]:dyn[4]+dyn[5]]))
    stop=next(i for i,r in enumerate(rows) if r[0]==0)
    return dyn[4],rows,stop,b[pool[4]:pool[4]+pool[5]],pool[4]
def run(argv):
    c=subprocess.run(list(map(str,argv)),capture_output=True)
    return dict(status=c.returncode,stdout=c.stdout.decode(),stderr=c.stderr.decode())
def cstring(pool,i): return pool[i:].split(b'\0')[0].decode()
source=original('source');base,rows,stop,pool,poolOff=tables(source)
pathIndex=next(v for k,v in rows[:stop] if k==15)
assert (pathIndex,stop,base,poolOff)==(205,28,540,1072)
request='$ORIGIN/libs'; sentinel=b'preserve destination'
cases=[
    ('unoccupied',False,0,0,False),('plain',True,0,0,False),
    ('unknown-zero',True,0x34561234,0,False),('unknown-index',True,0x6000ffff,pathIndex,False),
    ('known-independent',True,1,rows[0][1],False),
    ('needed-alias',True,1,pathIndex,False),('soname-suffix',True,14,pathIndex+1,False),
    ('rpath-alias',True,15,pathIndex,False),('runpath-alias',True,29,pathIndex,False),
    ('active-unknown',True,0x6000ffff,pathIndex,True),
    ('free-unknown',False,0x6000ffff,pathIndex,False),('free-needed-alias',False,1,pathIndex,False)]
def test(w,case):
    name,occupied,k,index,active=case; d=w/name; d.mkdir()
    s=bytearray(source); s[0x7d8]=int(occupied)
    if k: struct.pack_into('<II',s,base+8*(stop if active else stop+1),k,index)
    sp=d/'source'; sp.write_bytes(s);sp.chmod(0o755)
    _,rs,n,oldpool,_=tables(s)
    result={'case':name,'source':sha(s),'originalIndex':pathIndex,'originalPath':cstring(oldpool,pathIndex),'residual':rs[n+1:]}
    result['beforeGuest']=run([a.qemu,'-L',a.sysroot,'-E','LD_LIBRARY_PATH='+str(w/'libs'),sp])
    assert result['beforeGuest']['status']==46
    for label,exe in [('baseline',a.baseline),('upstream',a.upstream),('candidate',a.candidate)]:
        here=d/label;here.mkdir();(here/'libs').symlink_to(w/'libs',target_is_directory=True)
        out=here/'program';out.write_bytes(sentinel);out.chmod(0o755)
        rec=result[label]=run([exe,'--force-rpath','--set-rpath',request,'--output',out,sp])
        assert sp.read_bytes()==s
        if rec['status']:
            assert out.read_bytes()==sentinel
            rec['sentinel']=True;continue
        b=out.read_bytes();_,rr,nn,newpool,_=tables(b); selected=next(v for t,v in rr[:nn] if t==15)
        rec.update(output=sha(b),size=len(b),requested=cstring(newpool,selected),oldIndexNow=cstring(newpool,pathIndex),
                   residualUnchanged=rr[nn+1:]==rs[n+1:],
                   residualNames=[(t,cstring(newpool,v)) for t,v in rr[nn+1:] if t in (1,14,15,29)],
                   originalResidualNames=[(t,cstring(oldpool,v)) for t,v in rs[n+1:] if t in (1,14,15,29)])
        if len(b)==len(s):
            changed=[i for i in range(len(s)) if s[i]!=b[i]]
            rec['onlyPathSlot']=bool(changed) and all(poolOff+pathIndex<=i<poolOff+pathIndex+12 for i in changed)
        assert rec['requested']==request
        rec['guest']=run([a.qemu,'-L',a.sysroot,out]);assert rec['guest']['status']==46,(name,label,rec['guest'])
        if label=='candidate':
            rec['reader']=run([a.reader,sp,out]);assert rec['reader']['status']==0
    return result

with tempfile.TemporaryDirectory() as temp:
    w=Path(temp);(w/'libs').mkdir()
    for name in ['libfoo','libbar']:(w/'libs'/(name+'.so')).write_bytes(original(name))
    with concurrent.futures.ThreadPoolExecutor(3) as ex:
        records=list(ex.map(lambda c:test(w,c),cases))
a.out.write_text(json.dumps(records,indent=2)+'\n')
for r in records:
    n=r['case']; old=r['baseline']; cpp=r['upstream']; new=r['candidate']
    if n in ('unknown-zero','unknown-index'):
        assert old['status'] and new['status']==cpp['status']==0 and new['onlyPathSlot'] and cpp['onlyPathSlot'] and new['output']==cpp['output']
    elif n in ('needed-alias','soname-suffix','rpath-alias','runpath-alias'):
        assert old['status'] and new['status']==cpp['status']==0 and cpp['oldIndexNow']=='/nonexistent' and cpp['residualUnchanged'] and new['residualNames']==cpp['residualNames']==new['originalResidualNames']
    elif n=='free-needed-alias':
        assert old['status']==new['status']==cpp['status']==0 and new['oldIndexNow']==cpp['oldIndexNow']=='/nonexistent' and new['output']!=old['output']
    elif n=='free-unknown':
        assert old['status']==cpp['status']==new['status']==0 and old['output']!=new['output'] and new['onlyPathSlot']
    elif n=='active-unknown':
        assert old['status'] and new['status']
    else: assert old['status']==new['status'] and old.get('output')==new.get('output')
    if new['status']==0: assert new['residualUnchanged'] and new['residualNames']==new['originalResidualNames']
a.out.write_text(json.dumps(records,indent=2)+'\n')
