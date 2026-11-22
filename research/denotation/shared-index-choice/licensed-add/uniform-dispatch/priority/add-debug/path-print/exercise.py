"""Exercise complete SET/ADD argv, real output ordering and original-to-bare byte equality."""
from pathlib import Path
import argparse,gzip,hashlib,json,os,runpy,shutil,struct,subprocess,sys,tempfile
HERE=Path(__file__).resolve().parent
REPO=next(p for p in HERE.parents if (p/'.git').exists())
def sha(bs):return hashlib.sha256(bs).hexdigest()
def reader(bs):
    ph=struct.unpack_from('<Q',bs,32)[0];n=struct.unpack_from('<H',bs,56)[0]
    return [{'id':i,'extra':off+size-len(bs)} for i in range(n)
            for tag,off,size in [(struct.unpack_from('<I',bs,ph+56*i)[0],struct.unpack_from('<Q',bs,ph+56*i+8)[0],struct.unpack_from('<Q',bs,ph+56*i+32)[0])]
            if tag and size and off+size>len(bs)]
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('cases',type=Path);p.add_argument('receipt',type=Path);p.add_argument('command',nargs='+');a=p.parse_args()
    env=os.environ.copy()
    for k in ['PATCHELF_DEBUG','LD_AUDIT','LD_PRELOAD','LD_LIBRARY_PATH']:env.pop(k,None)
    with tempfile.TemporaryDirectory(prefix='path-print-cases-') as tmp:
        t=Path(tmp);g=t/'gnu';g.mkdir()
        gen=runpy.run_path(str(REPO/'research/denotation/shared-index-choice/reached/replay.py'))
        sources={(kind,entry,hide):f for kind,entry,hide,f in gen['sources'](g)}
        sets={n:a.cases/('tail'+str(n)) for n in [-1,0,1,15,16]}
        def snap(b):return b.decode(errors='backslashreplace').replace(tmp,'$TMP')
        def invoke(opts,src,dst,debug=None):
            original=src.read_bytes()
            dst.write_bytes(b'sentinel');dst.chmod(0o640);st=dst.stat()
            q=subprocess.run([*a.command,*opts,'--output',dst,src],capture_output=True,env=env if debug is None else env|{'PATCHELF_DEBUG':debug})
            data=dst.read_bytes();assert src.read_bytes()==original
            row=dict(status=q.returncode,stdout=snap(q.stdout).replace(str(a.cases),'$CASES'),stderr=snap(q.stderr).replace(str(a.cases),'$CASES'),input=sha(original),output=sha(data))
            if q.returncode:
                row['sentinel']=data==b'sentinel' and dst.stat().st_mtime_ns==st.st_mtime_ns and dst.stat().st_mode==st.st_mode
            else:
                row['program_overruns']=reader(data)
                if src.parent==g:
                    z=subprocess.run([sys.executable,'-IS','-c','import sys,ctypes as c;l=c.CDLL(sys.argv[1]);print(l.value(),c.c_ubyte.in_dll(l,"watch").value)',dst],capture_output=True,env=env)
                    row['guest']=[z.returncode,snap(z.stdout).strip(),snap(z.stderr)]
                else:
                    z=subprocess.run([sys.executable,'-IS','-c','import sys,ctypes as c;l=c.CDLL(sys.argv[1]);print(l.answer())',dst],capture_output=True,env=env)
                    row['guest']=[z.returncode,snap(z.stdout).strip(),snap(z.stderr)]
            return row
        pr='--print-rpath';sel=['--set-rpath','/x'];add=['--add-rpath','x']
        records={}
        for n,src in sets.items():
            for lab,opts in [('bare',sel),('before',[pr,*sel]),('after',[*sel,pr]),('twice',[pr,*sel,pr])]:
                records[f'tail{n}.{lab}']=invoke(opts,src,t/'out')
        for k in ['client.so','path']:
            src=sources[k,0,False]
            for lab,opts,e in [('bare',add,None),('before',[pr,*add],None),('after',[*add,pr],None),('debug',['--debug',pr,*add],None),('env',[pr,*add],''),('force',['--force-rpath',pr,*add],None)]:
                records[k+'.'+lab]=invoke(opts,src,g/'edited',e)
        for seq in [(0,1),(-1,1),(0,-1,16)]:
            paths=[]; originals=[]
            for i,n in enumerate(seq):
                f=t/f'input{i}';b=sets[n].read_bytes();b=b if i==0 else b.replace(b'/old\x00',b'/two\x00');f.write_bytes(b);f.chmod(0o755);paths.append(f);originals.append(sha(b))
            c=subprocess.run([*a.command,pr,*sel,*paths],capture_output=True,env=env)
            records['inplace.'+','.join(map(str,seq))]=dict(status=c.returncode,stdout=snap(c.stdout),stderr=snap(c.stderr),final=[sha(f.read_bytes()) for f in paths],original=originals)
        a.receipt.write_text(json.dumps(records,indent=2)+'\n')
if __name__=='__main__':main()
