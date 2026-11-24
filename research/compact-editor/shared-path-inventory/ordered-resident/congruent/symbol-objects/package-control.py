from pathlib import Path
import re
import struct
import subprocess
import sys

root=Path(sys.argv[1]).resolve()
master=root/'original.so'
asm=(root/'objects.s').read_text()
for stem,source in [
    ('retarget', re.sub(r'(?m)^(\.set seen_soname, ).+$',lambda m:m[1]+re.search(r'(?m)^\.set seen_needed, (.+)$',asm)[1],asm)),
    ('zero1', re.sub(r'(?m)^(\.set seen_soname, ).+$', r'\g<1>.-24',asm)),
    ('zero2', re.sub(r'(?m)^(\.set seen_soname, ).+$', r'\g<1>.-8',asm)),
    ('resize', asm.replace('.size seen_soname,2','.size seen_soname,1'))]:
    (root/(stem+'.s')).write_text(source)
    subprocess.run(['cc','-c',stem+'.s','-o',stem+'.o'],cwd=root,check=True)
    subprocess.run(['cc','-shared','-nostdlib','client.o',stem+'.o','-L.','-lold',
        '-Wl,-soname,client.so,-rpath,$ORIGIN:long-original-directory,-Tsections.ld','-o',stem+'.so'],cwd=root,check=True)
    # Original active PT_DYNAMIC bytes still exist at the same physical position.
    b=master.read_bytes();new=(root/(stem+'.so')).read_bytes()
    ph=struct.unpack_from('<Q',b,32)[0];stride,n=struct.unpack_from('<HH',b,54)
    d=next(s for i in range(n) if (s:=struct.unpack_from('<IIQQQQQQ',b,ph+i*stride))[0]==2)
    assert new[d[2]:d[2]+d[5]]==b[d[2]:d[2]+d[5]]
# Packaging tools may move or remove the ordinary static table independently of the runtime export.
(root/'note.txt').write_text('package metadata\n')
(root/'comment.bin').write_bytes(bytes(512))
for argv in [['objcopy','--update-section','.comment=comment.bin','original.so','comment.so'],
             ['objcopy','--add-section','.project_note=note.txt','--set-section-flags','.project_note=readonly','original.so','metadata.so'],
             ['strip','--strip-debug','-o','stripped-debug.so','original.so'],
             ['strip','--strip-all','-o','stripped.so','original.so']]:
    subprocess.run(argv,cwd=root,check=True)
# Compute two st_value writes from the original selected records of the donor and recipient.
# No part of the independently relinked target is used to compute this schedule.
b=master.read_bytes()
sh=struct.unpack_from('<Q',b,40)[0];stride,n=struct.unpack_from('<HH',b,58)
sections=[struct.unpack_from('<IIQQQQIIQQ',b,sh+i*stride) for i in range(n)]
writes=[]
for sec in sections:
    if sec[1] not in (2,11):continue
    pool=sections[sec[6]]
    names=b[pool[4]:pool[4]+pool[5]]
    rows={}
    for i in range(sec[4],sec[4]+sec[5],sec[9]):
        idx=struct.unpack_from('<I',b,i)[0]
        rows[names[idx:names.index(0,idx)]]=i
    old,new=(rows[name]+8 for name in (b'seen_soname',b'seen_needed'))
    writes.append((old,b[new:new+8]))
manifest=[]
for i,(begin,data) in enumerate(writes):
    manifest.append(f'{begin} {i}\n')
    (root.parent/'journal'/f'alias-{i}.bin').write_bytes(data)
(root.parent/'journal/alias').write_text(''.join(manifest))
probe=Path(sys.argv[2]).resolve()
for name in ('original','detached','detached-replace','retarget','active','zero1','zero2','comment','metadata','stripped-debug','stripped'):
    print(subprocess.check_output([sys.executable,str(probe),root/(name+'.so')],text=True).strip())
