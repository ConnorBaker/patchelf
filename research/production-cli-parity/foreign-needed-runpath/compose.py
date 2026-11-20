"""Reopen both ELF roles and run a guest on each published compound or sequential edit."""
import argparse,hashlib,json,re,subprocess
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
for n in ['selected','comparison','cpp','packages','guest_tools','s390_client','arm_client','out']:p.add_argument('--'+n.replace('_','-'),type=Path,required=True)
a=p.parse_args();a.out.mkdir()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(*args):
 q=subprocess.run(args,capture_output=True,timeout=45);return [q.returncode,q.stdout.decode(errors='replace'),q.stderr.decode(errors='replace')]
results={}
path=['--set-rpath','$ORIGIN/providers']; needed=['--add-needed','libnix-probe.so']; soname=['--set-soname','libz.so.1']
recipes={'path':[path],'needed':[needed],'one-path-needed':[path+needed],'one-needed-path':[needed+path],'two-path-needed':[path,needed],'two-needed-path':[needed,path],'identity-soname':[soname+path+needed]}
for arch,triple,ld,client in [('armhf','arm-linux-gnueabihf','ld-linux-armhf.so.3',a.arm_client),('s390x','s390x-linux-gnu','ld64.so.1',a.s390_client)]:
 src=a.packages/arch/'usr/lib'/triple/'libz.so.1.3.1';g=a.guest_tools/arch/'usr/lib'/triple;qemu=a.guest_tools/'usr/bin'/('qemu-'+('arm' if arch=='armhf' else 's390x')+'-static')
 for label,tool in [('selected',a.selected),('comparison',a.comparison),('cpp',a.cpp)]:
  for name,ops in recipes.items():
   tag=arch+'-'+label+'-'+name;d=a.out/tag;d.mkdir();providers=d/'providers';providers.mkdir();alias=providers/'libnix-probe.so';alias.symlink_to(g/'libm.so.6');dest=d/'libz.so.1'
   inp=src; qq=[]
   for i,op in enumerate(ops):
    f=d/'middle.so' if i+1<len(ops) else dest;f.write_bytes(b'unchanged');v=run(tool,*op,'--output',f,inp);qq.append(v)
    if v[0]:break
    inp=f
   r=dict(source=sha(src),editor=sha(tool),requests=ops,commands=qq,destination_untouched=dest.is_file() and dest.read_bytes()==b'unchanged')
   if qq[-1][0]==0:
    info=run('readelf','-Wd',dest)[1]
    base=[qemu,g/ld,'--inhibit-cache','--library-path',str(d)+':'+str(g)]
    cli=[client,dest,'libz.so.1'] if arch=='armhf' else [client]
    r.update(sha256=sha(dest),rpaths=re.findall(r'\((RUNPATH|RPATH)\).*?\[(.*?)\]',info),needed=re.findall(r'\(NEEDED\).*?\[(.*?)\]',info),sonames=re.findall(r'\(SONAME\).*?\[(.*?)\]',info),guest=run(*base,*cli))
    if arch=='s390x':r['loaded_paths']=run(*base,'--list',*cli)
    alias.unlink()
    r['without_new_provider']=run(*base,*cli)
    alias.symlink_to(g/'libm.so.6')
   results[tag]=r
(a.out/'report.json').write_text(json.dumps(results,indent=2)+'\n')
