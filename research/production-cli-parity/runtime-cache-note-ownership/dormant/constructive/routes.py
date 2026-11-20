"""Read both actual outputs for every cache-invalidating path/NEEDED route."""
import argparse, hashlib, json, os, shutil, struct, subprocess, tempfile
from pathlib import Path
p=argparse.ArgumentParser()
for k in ('cli','oracle','input','removed','double','double-removed','app','loader','libc-dir','path','oldpath'):p.add_argument('--'+k,required=True,type=Path)
a=p.parse_args(); H=lambda b:hashlib.sha256(b).hexdigest()
def groups(b):
    phoff=struct.unpack_from('<Q',b,32)[0];w,n=struct.unpack_from('<HH',b,54)
    ph=[struct.unpack_from('<IIQQQQQQ',b,phoff+i*w) for i in range(n)]
    result=[]
    for i,p in enumerate(ph):
        if p[0]!=4 or p[6]<12:continue
        offsets={r[2]+p[3]-r[3] for r in ph if r[0]==1 and r[3]<=p[3] and p[3]+p[6]<=r[3]+r[5]};assert len(offsets)==1
        start=next(iter(offsets));pos=start;end=pos+p[6];align=max(4,p[7]);rows=[]
        while pos+12<=end:
            ns,ds,t=struct.unpack_from('<III',b,pos);d=pos+(12+ns+align-1)//align*align
            if pos+12+ns>end or d+ds>end:break
            rows.append((t,b[pos+12:pos+12+ns].hex(),b[d:d+ds].hex()))
            pos=min(end,pos+(d+ds-pos+align-1)//align*align)
        result.append(dict(index=i,mapped=start,rows=rows))
    return result
def vendor(data):return [x for s in groups(data) for x in s['rows'] if x[0]==0x67123456]
def read(opt,f):return subprocess.check_output([a.oracle,opt,f]).splitlines()
def op(tool,args,src,dst):
    dst.write_bytes(b'sentinel');r=subprocess.run([tool,*args,'--output',dst,src],capture_output=True)
    data=dst.read_bytes()
    if r.returncode:assert data==b'sentinel'
    return {'r':r.returncode,'diagnostic':r.stderr.decode('ascii','backslashreplace').strip()},data
dstpath=os.fsencode(a.path); old=os.fsencode(a.oldpath)
routes=[('add-rpath',[b'.']),('remove-rpath',[]),('shrink-rpath',[]),
        ('remove-needed',[b'libmark.so']),('add-needed',[old+b'/libmark.so']),('replace-needed',[b'libalias.so',b'libmark.so'])]
cases=[]
for name,args in routes:
    for leg in [False,True]:
        opts=[('' if leg else '--')+name]+args
        if name=='shrink-rpath':opts+=[('--allowed-prefixes' if leg else '--allowed-rpath-prefixes'),'/not-in-this-store']
        cases.append((('legacy-' if leg else 'flag-')+name,opts))
for label,opts in [('force',['--force-rpath','--set-rpath',dstpath]),('dirty-add-debug',['--set-rpath',dstpath,'--add-debug-tag']),
                   ('dirty-no-default',['--set-rpath',dstpath,'--no-default-lib']),('dirty-rebuild',['--set-rpath',dstpath,'--build-resolution-cache']),
                   ('dirty-remove-needed',['--set-rpath',dstpath,'--remove-needed','libmark.so']),
                   ('compound',['--set-rpath',dstpath,'--replace-needed','libalias.so','libmark.so'])]:cases.append((label,opts))
results={}
with tempfile.TemporaryDirectory() as temp:
    d=Path(temp);shutil.copy2(a.app,d/'app')
    for family,src,removed in [('single',a.input,a.removed),('double',a.double,a.double_removed)]:
        before=src.read_bytes();watch=vendor(before);assert len(watch)==(1 if family=='single' else 2)
        relevant=cases if family=='single' else [('set',['--set-rpath',dstpath]),('set+debug',['--set-rpath',dstpath,'--add-debug-tag']),('compound',cases[-1][1])]
        for name,args in relevant:
            target=d/'librequest.so'; r,b=op(a.cli,args,src,target);seq,split=op(a.cli,args,removed,d/'split')
            key=family+'/'+name
            if seq['r']==0:seq['retains_vendor']=vendor(split)==watch
            row={'direct':r,'split':seq};results[key]=row
            if r['r']==0:
                row.update(output=H(b),same_as_split=seq['r']==0 and b==split,runpath=[x.hex() for x in read('--print-rpath',target)],
                           needed=[x.hex() for x in read('--print-needed',target)],groups=groups(b))
                assert vendor(b)==watch,(key,vendor(b),watch)
                proc=subprocess.run([a.loader,'--inhibit-cache','--library-path',a.libc_dir,d/'app'],capture_output=True,env={'LC_ALL':'C','LD_DEBUG':'libs'})
                row['native']=[proc.returncode,proc.stdout.decode('ascii','backslashreplace').splitlines()]
            else:
                assert 'cache' in r['diagnostic'] or 'patchelf' in r['diagnostic'] or r['diagnostic'],(key,row)
            assert src.read_bytes()==before
print(json.dumps({'binary':H(a.cli.read_bytes()),'single':H(a.input.read_bytes()),'double':H(a.double.read_bytes()),'source_two_groups':groups(a.double.read_bytes()),'cases':results},indent=2))
