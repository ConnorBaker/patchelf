from pathlib import Path
import ast,hashlib,os,runpy,subprocess,sys,struct
stage,root=map(Path,sys.argv[1:]); graph=next((root/'research').rglob('two-requests/resident/independent.py'))
gnu=runpy.run_path(str(graph)); fit=runpy.run_path(str(root/'research/compact-editor/shared-path-inventory/fitting-private/check.py'))
work=stage/'test';work.mkdir(exist_ok=True)
def probe(src,mode,a,b=''):
    report=work/'result'; job=work/'job'
    job.write_text('\n'.join(map(str,[src,report,mode,a,b])))
    out=report.with_suffix('.elf')
    def one(ed):
        report.unlink(missing_ok=True);out.unlink(missing_ok=True)
        subprocess.run([ed/'proofs/.lake/build/bin/probe','--version'],check=True,stdout=subprocess.DEVNULL,env=dict(os.environ,PATCHELF_POOL_PROBE=str(job)))
        return (report.read_text(),out.read_bytes() if out.exists() else None)
    x=one(stage/'old/editor');y=one(stage/'editor');assert x==y,(src,mode,a)
    return x
def cmd(ed,*args):
    return subprocess.run([ed/'.lake/build/bin/patchelf',*args],capture_output=True)
def native(flags,src):
    dest=work/'out.so'; before=b'old destination'; outputs=[]
    for ed in [stage/'old/editor',stage/'editor']:
        dest.write_bytes(before)
        p=cmd(ed,*flags,'--output',dest,src)
        outputs.append((p.returncode,p.stdout,p.stderr,dest.read_bytes()))
    assert outputs[0]==outputs[1]
    return outputs[0]
count=0
for pool in [b'',b'\0',b'ab\0',b'ab',b'\xffx\0\0q']:
    f=work/'pool';f.write_bytes(pool)
    for i in [*range(len(pool)+2),2**64,2**128+1]:
        n=pool.find(b'\0',i) if i<len(pool) else -1
        expected='error invalid string-table reference' if n<0 else str(list(pool[i:n]))
        assert probe(f,'lookup',str(i))==(expected,None)
        count+=1
print(f'{count} raw inputs matched, including offsets larger than the native word.',flush=True)
for label,src in gnu['prepare'](work):
    assert gnu['probe'](src).stdout=='31 107\n'
    requested,old='otherABI.so','source-data.so'
    _,names,pool,_=gnu['inspect'](src)
    assert names==(b'$ORIGIN/otherABI.so',b'source-data.so',b'source-data.so')
    suffix=pool.index(b'$ORIGIN/otherABI.so\0')+len(b'$ORIGIN/')
    yes,emitted=probe(src,'resident',old,requested)
    assert yes.startswith('some ') and emitted and probe(src,'resident',old,'nonresident.so')[0]=='none'
    fields=ast.literal_eval(yes[5:])
    assert [len(word) for _,word in fields]==[4,8]
    assert all(int.from_bytes(word,'little')==suffix for _,word in fields)
    rc,stdout,err,out=native(['--print-needed','--replace-needed',old,requested],src)
    assert (rc,stdout,err)==(0,b'source-data.so\n',b'') and out==emitted and gnu['probe'](work/'out.so').stdout=='79 107\n'
    print(label,yes,hashlib.sha256(emitted).hexdigest(),flush=True)
    if label=='bfd':
        b=bytearray(src.read_bytes()); _,sec=fit['sections'](b);dyn=sec['.dynamic'];pool=sec['.dynstr'];i=next(i for i in range(dyn[4],dyn[4]+dyn[5],16) if struct.unpack_from('<Q',b,i)[0]==1)
        for t in ['past','unterminated']:
            c=b.copy();off=pool[5] if t=='past' else pool[5]-1
            if t=='unterminated': c[pool[4]+off]=255
            struct.pack_into('<Q',c,i+8,off); bad=work/(t+'.so');bad.write_bytes(c)
            rc,stdout,err,out=native(['--print-needed','--replace-needed',old,requested],bad)
            assert rc!=0 and out==b'old destination' and probe(bad,'resident',old,requested)[0]=='none'
            print(t,rc,stdout,err,flush=True)
fit['providers'](work)
for name,delta in [('equal',0),('live',8)]:
    src=work/(name+'.so');fit['build'](work,src,0,False,True); _,va,*_=fit['facts'](src.read_bytes());fit['build'](work,src,va+delta,False,True)
    result,out=probe(src,'path',fit['NEW'])
    rc,_,_,written=native(['--set-rpath',fit['NEW']],src)
    if name=='equal':
        assert (rc,result,written)==(0,'ok',out) and fit['guest'](work/'out.so')==(29,36)
    else: assert result.startswith('error') and out is None and rc==0 and fit['guest'](work/'out.so')==(29,111)
    print(name,result,fit['guest'](src),rc,flush=True)
