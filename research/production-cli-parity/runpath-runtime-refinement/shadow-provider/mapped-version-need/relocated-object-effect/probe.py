import argparse,json,subprocess,hashlib,struct,os,shutil
from pathlib import Path
p=argparse.ArgumentParser()
for a in ['tools','qemu','sysroot','editor','out','lean','imports']:p.add_argument('--'+a,type=Path,required=True)
a=p.parse_args();a.out.mkdir();o=a.out.resolve(); records=[]
os.environ['LD_LIBRARY_PATH']=str(a.tools.parent/'lib/aarch64-linux-gnu')
os.environ['LEAN_PATH']=str(a.imports.resolve())
def run(args):
 r=subprocess.run([str(x) for x in args],capture_output=True);records.append({'argv':[str(x) for x in args],'exit':r.returncode,'stdout':r.stdout.hex(),'stderr':r.stderr.decode(errors='replace')});return r
for d,n,pad in [('old',11,0),('new',22,256)]:
 (o/d).mkdir();s=o/d/'provider.s';s.write_text(f'.data\n.space {pad}\n.globl value\n.type value,@object\n.size value,4\nvalue: .long {n}\n.section .note.GNU-stack,"",@progbits\n')
 assert run([a.tools/'i686-linux-gnu-as','--32',s,'-o',o/d/'provider.o']).returncode==0
 assert run([a.tools/'i686-linux-gnu-ld','-m','elf_i386','-shared','--hash-style=both','-soname','libchoice.so','-o',o/d/'libchoice.so',o/d/'provider.o']).returncode==0
(o/'main.s').write_text('''.data
.globl slot
.type slot,@object
.size slot,4
slot: .long value
.text
.globl _start
_start:
  call 1f
1:pop %ecx
  add $(slot-1b),%ecx
  push %ecx
  mov $4,%eax
  mov $1,%ebx
  mov $4,%edx
  int $0x80
  pop %ecx
  mov (%ecx),%ecx
  mov $4,%eax
  mov $1,%ebx
  mov $4,%edx
  int $0x80
  xor %ebx,%ebx
  mov $1,%eax
  int $0x80
.section .note.GNU-stack,"",@progbits
''')
assert run([a.tools/'i686-linux-gnu-as','--32',o/'main.s','-o',o/'main.o']).returncode==0
assert run([a.tools/'i686-linux-gnu-ld','-m','elf_i386','-pie','-E','--hash-style=both','-dynamic-linker','/lib/ld-linux.so.2','-e','_start','-rpath','$ORIGIN/old','-L'+str(o/'old'),'--no-as-needed','-lchoice','-o',o/'before',o/'main.o']).returncode==0
edit=run([a.editor,'--set-rpath','$ORIGIN/new','--output',o/'after',o/'before']);assert edit.returncode==0
shutil.copyfile(o/'new/libchoice.so',o/'old/other.so')
assert run([a.editor,'--replace-needed','libchoice.so','other.so','--output',o/'needed',o/'before']).returncode==0
assert run([a.editor,'--set-rpath','$ORIGIN/old','--output',o/'same-provider',o/'before']).returncode==0
for n in ['before','after','needed','same-provider']:
 for eager in [False,True]:
  cmd=[a.qemu,'-L',a.sysroot]+(['-E','LD_BIND_NOW=1'] if eager else [])+[o/n]
  r=run(cmd);assert r.returncode==0 and len(r.stdout)==8,(n,r)
  print(n,eager,struct.unpack('<II',r.stdout))
 run([a.tools/'i686-linux-gnu-readelf','-dWrWs',o/n])
 run([a.qemu,'-L',a.sysroot,a.sysroot/'lib/ld-linux.so.2','--list',o/n])
 if n!='before':
  r=run([a.lean,'--run',Path(__file__).with_name('Observe.lean'),o/'before',o/n])
  assert r.returncode==0 and b'retained=Except.ok ()' in r.stdout
(o/'commands.json').write_text(json.dumps(records,indent=2)+'\n')
(o/'hashes.json').write_text(json.dumps({str(f.relative_to(o)):hashlib.sha256(f.read_bytes()).hexdigest() for f in o.rglob('*') if f.is_file()},indent=2)+'\n')
