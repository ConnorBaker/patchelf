import struct, pathlib as P,os,subprocess as S
import sys
inputs,expected,work,source,lean=map(P.Path,sys.argv[1:])
d=work; d.mkdir(exist_ok=True)
for i in range(3):
 b=(expected/f'{i}.elf').read_bytes()
 off=struct.unpack_from('<Q',b,40)[0];ents,num,si=struct.unpack_from('<HHH',b,58)
 sh=[struct.unpack_from('<IIQQQQIIQQ',b,off+ents*j) for j in range(num)]
 strings=b[sh[si][4]:sh[si][4]+sh[si][5]]
 secs={strings[a[0]:].split(b'\0',1)[0].decode():a for a in sh}
 syms=secs['.dynsym'];ds=sh[syms[6]];dyn=b[ds[4]:ds[4]+ds[5]]
 ord=next(j for j in range(syms[5]//syms[9]) if dyn[struct.unpack_from('<I',b,syms[4]+j*syms[9])[0]:].split(b'\0',1)[0]==b'__libc_start_main')
 positions={'version':(secs['.gnu.version'][4]+2*ord,(3 if b[secs['.gnu.version'][4]+2*ord]==2 else 2)),'object':(secs['.note.ABI-tag'][4]+24,None),'reloc':(secs['.rela.plt'][4]+16,None),'gap':(3612 if i!=2 else 2868,None)}
 tab=secs['.symtab'];st=sh[tab[6]]; names=b[st[4]:st[4]+st[5]]
 for row in range(tab[5]//tab[9]):
  nm,info,other,index,va,size=struct.unpack_from('<IBBHQQ',b,tab[4]+tab[9]*row)
  if names[nm:].split(b'\0',1)[0]==b'_IO_stdin_used':
   assert info%16==1 and size==4
   owner=sh[index]; file=owner[4]+va-owner[3]
   assert owner[3]<=va and va+size+1<=owner[3]+owner[5]
   positions['stdin']=(file,None); positions['after-stdin']=(file+size,None); break
 else: raise RuntimeError('missing static object')
 pp=[]
 for name,(n,byte) in positions.items():
  m=bytearray(b);m[n]=byte if byte is not None else m[n]^1
  assert m[n]!=b[n],(i,name,n,b[n])
  f=d/f'{i}-{name}.elf';f.write_bytes(m);pp.append(f)
 cmd=[lean,'--run','Adverse.lean',inputs/f'input-{i}.elf',expected/f'{i}.elf',*pp]
 output=S.check_output(cmd,cwd=source,text=True)
 expected_rows=['(true, true, true, true, true)','(false, true, true, true, false)',
                '(true, false, true, false, false)','(true, true, false, true, false)',
                '(true, true, true, true, true)','(true, false, true, true, false)',
                '(true, true, true, true, true)']
 actual=['('+x.split('(',1)[1].split(')',1)[0]+')' for x in output.split('Except.ok ')[1:]]
 assert len(actual)==len(expected_rows),(output,expected_rows)
 for line,want in zip(actual,expected_rows):assert line==want,(line,want)
 print(output,flush=True)
