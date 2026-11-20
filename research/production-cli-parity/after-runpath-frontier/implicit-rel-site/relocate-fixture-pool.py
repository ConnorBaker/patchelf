from pathlib import Path
import hashlib, struct, subprocess, sys
source, output, tool, qemu, sysroot = map(Path, sys.argv[1:])
b = bytearray(source.read_bytes())
assert hashlib.sha256(b).hexdigest() == '500d50e4498151a4a746fd76cfb7f5d3e7ccaf2b88982604628c25e8478247ad'
u = lambda offset: struct.unpack_from('<I', b, offset)[0]
phoff, shoff = u(28), u(32)
ph = [phoff + 32*i for i in range(struct.unpack_from('<H', b, 44)[0])]
load, = [i for i in ph if u(i)==1 and u(i+8)==0]
dyn, = [i for i in ph if u(i)==2]
tags = {}
for pos in range(u(dyn+4), u(dyn+4)+u(dyn+16), 8):
    if not u(pos): break
    tags[u(pos)] = pos+4
pool = u(tags[5])
sz = u(tags[10])
name = u(tags[29])
sh = [shoff+40*i for i in range(struct.unpack_from('<H', b, 48)[0])]
owner, = [i for i in sh if u(i+4)==3 and u(i+12)==pool and u(i+16)==pool]
assert b[pool:pool+sz] == b'\0xx/aaa\0' and name==1 and sz==8
dest = u(load+16)
assert u(load+20)==dest and b[dest:dest+8]==bytes(8)
assert all(u(i+4)==8 or u(i+20)==0 or u(i+16)+u(i+20)<=dest or dest+8<=u(i+16) for i in sh)
for addr, val in [(tags[5],dest),(owner+12,dest),(owner+16,dest),(load+16,dest+8),(load+20,dest+8)]:
    struct.pack_into('<I',b,addr,val)
b[dest:dest+8]=b'\0xx/bbb\0'
with output.open('xb') as f: f.write(b)
output.chmod(0o755)
for f in [source,output]:
    print(hashlib.sha256(f.read_bytes()).hexdigest(), subprocess.check_output([tool,'--print-rpath',f]).strip(), subprocess.run([qemu,'-L',sysroot,f]).returncode)
