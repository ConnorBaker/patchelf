from pathlib import Path
import struct,sys,shutil,os
d=Path(__file__).resolve().parent;c=d/'cases';s=(c/'6ffffefc.linked').read_bytes()
def rows(name,writes):
 b=bytearray(s)
 for pos,x in writes: b[pos:pos+len(x)]=x
 (c/name).write_bytes(b)
row=lambda a,b:struct.pack('<II',a,b)
slot=lambda j:0x3f54+j*8
for n,j in [('suffix',11),('unreadable',250),('unrelated',31)]:
 rows(n,[(slot(14),row(0x6ffffefc,j))])
rows('duplicate',[(slot(15),row(0x6ffffefc,8))])
rows('blocked',[(slot(15),row(0x6ffffefa,31))])
rows('equal-overlap',[(slot(15),row(0x6ffffefa,35)),(4096+35,b'so\0')])
rows('other-machine',[(18,struct.pack('<H',40))])
rows('i386-freebsd',[(7,bytes([9]))])
for abi in ('old',):
 target=d/(abi+'-outs');target.mkdir(exist_ok=True)
 runs=[]
 def add(label,file,pair,extra):
  dst=target/label;dst.write_bytes(b'SENTINEL');dst.chmod(0o640)
  runs.append([label,*extra,'--replace-needed',*pair,'--output',str(dst),str(c/file)])
 files=['6ffffefc.linked','6ffffefc.mapped','6ffffefc.both','7ffffffd.linked','7ffffffd.mapped','7ffffffd.both',
        'one','suffix','duplicate','blocked','equal-overlap','unreadable','unrelated','other-machine','i386-freebsd']
 for file in files:
  for form,extra in [('solo',[]),('set',['--set-rpath','$ORIGIN/a'])]:
   add(file+'-'+form,file,('libchoice.so','foo.so'),extra)
 for file in files[:6]:
  add(file+'-stored',file,('libchoice.so','VER_2'),['--set-rpath','$ORIGIN/a'])
 for targetname in ['libchoice.so','bogus']:
  add('noop-'+targetname,'6ffffefc.linked',('libchoice.so','libchoice.so') if targetname!='bogus' else ('absent','foo.so'),[])
 for flag,req in [('changed',['--set-rpath','$ORIGIN/c']),('forced',['--force-rpath','--set-rpath','$ORIGIN/a']),('debug',['--debug','--set-rpath','$ORIGIN/a'])]:
  add(flag,'6ffffefc.linked',('libchoice.so','foo.so'),req)
 for file in ['ppc','amd64']:
  add(file,file,('libc.so.6','foo.so'),[])
 (d/(abi+'.tsv')).write_text(''.join('\t'.join(r)+'\n' for r in runs))
