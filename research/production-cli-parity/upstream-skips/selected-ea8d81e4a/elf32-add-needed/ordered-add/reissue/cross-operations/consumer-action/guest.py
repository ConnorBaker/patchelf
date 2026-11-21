import hashlib,json,os,subprocess,sys
from pathlib import Path
root=Path(sys.argv[1]).resolve()
kit=Path(sys.argv[2]).resolve()
qemu=kit/'usr/bin/qemu-i386-static'
libs=kit/'cross-i386/prefix/usr/i686-linux-gnu/lib'
programs=['before','short','before.old','short.old','before.out','short.out']
rows=[]
for p in programs:
 for eager in [False,True]:
  for present in [True,False]:
   libdir=root/('data' if present else 'without-foo')
   libdir.mkdir(exist_ok=True)
   if not present: (libdir/'libbar.so').write_bytes((root/'data/libbar.so').read_bytes())
   cmd=[str(qemu),str(libs/'ld-linux.so.2'),'--inhibit-cache','--library-path',f'{libdir}:{libs}',str(root/p)]
   env={'LC_ALL':'C','PATH':os.defpath}
   if eager:env['LD_BIND_NOW']='1'
   r=subprocess.run(cmd,env=env,timeout=8,capture_output=True,text=True)
   rows.append(dict(file=p,sha=hashlib.sha256((root/p).read_bytes()).hexdigest(),eager=eager,foo_present=present,rc=r.returncode,stdout=r.stdout))
   assert r.returncode==(127 if not present and p in ['before','short'] else 0),(p,eager,present,r)
   if r.returncode==0:
    allnames=' libbar.so libfoo.so libc.so.6'; removed=' libbar.so libc.so.6'
    assert r.stdout==('_DYNAMIC'+(removed if p in ['before.old','before.out','short.out'] else allnames)+'\nPT_DYNAMIC'+(removed if p.endswith(('.out','.old')) else allnames)+'\n'),(p,r.stdout)
print(json.dumps(rows,indent=2))
