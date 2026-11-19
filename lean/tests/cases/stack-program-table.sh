#!/bin/sh
# Run the patched host executable and compare its actual auxiliary-vector
# table with the file. PT_NULL and PT_GNU_STACK are both absent in the source.
set -eu
: "${PATCHELF_BIN:=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)/.lake/build/bin/patchelf}"
PATCHELF_ROOT=$(CDPATH= cd -- "$(dirname "$0")/../../.." && pwd)
export PATCHELF_BIN PATCHELF_ROOT
[ "$(uname -s)" = Linux ] || exit 77
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
cat > main.c <<'SRC'
#define _GNU_SOURCE
#include <elf.h>
#include <inttypes.h>
#include <link.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/auxv.h>
static int main_image(struct dl_phdr_info *o, size_t size, void *arg) {
    if (o->dlpi_name && *o->dlpi_name) return 0;
    const ElfW(Phdr) *t = (void *)getauxval(AT_PHDR);
    size_t count = getauxval(AT_PHNUM), len = count * sizeof(*t);
    if (t != o->dlpi_phdr || count != o->dlpi_phnum || !count) return -1;
    ElfW(Ehdr) hdr;
    FILE *exe = fopen("/proc/self/exe","rb");
    if (!exe || fread(&hdr,sizeof hdr,1,exe) != 1 || fseek(exe,hdr.e_phoff,SEEK_SET)) return -1;
    void *buf = malloc(len);
    if (!buf || fread(buf,len,1,exe) != 1 || memcmp(t,buf,len)) return -1;
    fclose(exe);
    free(buf);
    unsigned flags = 0, stack = 0;
    for (size_t i=0;i<count;++i) {
        if (t[i].p_type==PT_GNU_STACK) stack=t[i].p_flags;
        if (t[i].p_type==PT_LOAD && t[i].p_offset<=hdr.e_phoff &&
            hdr.e_phoff+len<=t[i].p_offset+t[i].p_filesz &&
            o->dlpi_addr+t[i].p_vaddr+hdr.e_phoff-t[i].p_offset==(uintptr_t)t)
            flags=t[i].p_flags;
    }
    FILE *maps=fopen("/proc/self/maps","r");
    char line[4096], perm[8]; int got=0, stack_exec=-1;
    while (maps && fgets(line,sizeof line,maps)) {
        uintptr_t a,b;
        if (sscanf(line,"%"SCNxPTR"-%"SCNxPTR" %7s",&a,&b,perm)!=3) continue;
        if (strstr(line,"[stack]")) stack_exec=perm[2]=='x';
        if ((uintptr_t)t<a || (uintptr_t)t+len>b) continue;
        got=(perm[0]=='r'?4:0)|(perm[1]=='w'?2:0)|(perm[2]=='x'?1:0);
    }
    if (!flags || flags != got || (stack && stack_exec!=(stack & PF_X))) return -1;
    printf("%u %u %zu\n",stack,flags,count);
    return 1;
}
int main(void) { return dl_iterate_phdr(main_image,NULL)==1 ? 0 : 1; }
SRC
"${CC:-cc}" -fPIE -pie main.c -o original
python3 - <<'PY'
from pathlib import Path
import os
import struct
import subprocess

tool=os.environ['PATCHELF_BIN']
oracle=os.environ.get('PATCHELF_C_BIN')
def run(*args): return subprocess.check_output(list(map(str,args)))
def parse(b):
    order='>' if b[5]==2 else '<'
    wide=b[4]==2
    h=struct.unpack_from(order+('HHIQQQIHHHHHH' if wide else 'HHIIIIIHHHHHH'),b,16)
    po,so,ps,pn,ss,sn=h[4],h[5],h[8],h[9],h[10],h[11]
    pformat=order+('II6Q' if wide else '8I')
    ph=[struct.unpack_from(pformat,b,po+i*ps) for i in range(pn)]
    if not wide: ph=[(t,flags,off,va,pa,fs,ms,al) for t,off,va,pa,fs,ms,flags,al in ph]
    return order,po,ps,ph,b[so:so+ss*sn]

def no_stack(inp):
    b=bytearray(inp)
    order,po,ps,ph,_=parse(b)
    assert all(p[0]!=0 for p in ph)
    i,= [i for i,p in enumerate(ph) if p[0]==0x6474e551]
    struct.pack_into(order+'I',b,po+i*ps,0x6ffffff0) # empty, unassigned OS segment
    return b

if Path('original').read_bytes()[4] != 2: raise SystemExit(77)
s=Path('source')
s.write_bytes(no_stack(Path('original').read_bytes()) + b'\0application-trailer!\xff')
s.chmod(0o755)
init=run('./source').split()
assert init[0]==b'0'
src=s.read_bytes()
order,oldoff,stride,old,sh=parse(src)
for enable,action in [(True,'--set-execstack'),(False,'--clear-execstack')]:
    for mode,extra in [('stable',['--no-sort']),('default',[])]:
        target=Path('edited-'+str(enable)+mode)
        run(tool,*extra,action,'--output',target,s)
        b=target.read_bytes()
        _,off,ps,ph,sht=parse(b)
        assert len(ph)>len(old) and off!=oldoff
        assert b.endswith(b'\0application-trailer!\xff')
        assert [p[0] for p in ph[:len(old)]]==[p[0] for p in old] and sht==sh
        for a,z in zip(old,ph):
            if a[0] not in (1,6): assert a==z
            if a[0]==1: assert a[:5]==z[:5] and a[-1]==z[-1] and z[5]>=a[5]
        assert run('./'+str(target)).split()==[b'7' if enable else b'6',init[1],str(len(ph)).encode()]
        assert run(tool,'--print-execstack',target)==(b'execstack: X\n' if enable else b'execstack: -\n')
    if oracle and Path(oracle).is_file():
        for mode,extra in [('stable',['--no-sort']),('default',[])]:
            dest=Path('native-'+mode)
            run(oracle,*extra,action,'--output',dest,s)
            _,_,_,ph,_=parse(dest.read_bytes())
            assert any(p[0]==0x6474e551 and p[1]==(7 if enable else 6) for p in ph)
        # Native default comparator runs on rewrite; the ordinal observer
        # can distinguish it from --no-sort on this source.
        default=[p[0] for p in parse(Path('native-default').read_bytes())[3]]
        stable=[p[0] for p in parse(Path('native-stable').read_bytes())[3]]
        assert sorted(default)==sorted(stable) and default!=stable, (default,stable)
assert s.read_bytes()==src

# The public selector and Linux's stack policy can differ on duplicate rows.
# Replace the EH_FRAME header with an earlier stack record, and keep the last
# stack non-executable. Setting the first leaves the actual stack unchanged.
dupe=bytearray(src)
eh=next(i for i,p in enumerate(old) if p[0]==0x6474e550)
last=next(i for i,p in enumerate(old) if p[0]==0x6ffffff0)
assert eh<last
for i in (eh,last):
    struct.pack_into(order+'II6Q',dupe,oldoff+i*stride,0x6474e551,6,0,0,0,0,0,1)
Path('dupe').write_bytes(dupe);Path('dupe').chmod(0o755)
assert run('./dupe').split()[0]==b'6'
run(tool,'--set-execstack','--output','dupe.lean','dupe')
assert run(tool,'--print-execstack','dupe.lean')==b'execstack: X\n'
assert run('./dupe.lean').split()[0]==b'6'
if oracle and Path(oracle).is_file():
    run(oracle,'--set-execstack','--output','dupe.c','dupe')
    assert run(oracle,'--print-execstack','dupe.c')==b'execstack: X\n'
    assert run('./dupe.c').split()[0]==b'6'
    # At the pinned upstream revision, nullhdr starts at size_t(-1) and is
    # assigned only when !nullhdr. Its spare-slot branch is unreachable.
    spare=bytearray(src)
    struct.pack_into(order+'II6Q',spare,oldoff+last*stride,0,0,0,0,0,0,0,0)
    Path('spare').write_bytes(spare);Path('spare').chmod(0o755)
    run(tool,'--clear-execstack','--output','spare.lean','spare')
    run(oracle,'--clear-execstack','--output','spare.c','spare')
    assert len(parse(Path('spare.lean').read_bytes())[3])==len(old)
    assert len(parse(Path('spare.c').read_bytes())[3])>len(old)

# Seal the first zero word after every file-backed LOAD to distinguish the
# compact and fresh-LOAD families. It must be unclaimed by every other record.
secbase,=struct.unpack_from(order+'Q',src,40)
seclen,nsec=struct.unpack_from(order+'HH',src,58)
secrows=[
    struct.unpack_from(order+'IIQQQQIIQQ',src,secbase+seclen*i) for i in range(nsec)]
occupied=[(p[2],p[2]+p[5]) for p in old if p[5]]+[(k[4],k[4]+k[5]) for k in secrows if k[1] not in (0,8)]
occupied += [(0,64),(oldoff,oldoff+len(old)*stride),(secbase,secbase+nsec*seclen)]
sealed=bytearray(src); marks=[]
for row in old:
    if row[0]==1:
        at=(row[2]+row[5]+7)//8*8
        if at<len(src) and all(not(lo<=at<hi) for lo,hi in occupied):
            sealed[at]=125; marks.append(at)
assert marks, 'fixture needs a compact candidate to distinguish the append family'
Path('sealed').write_bytes(sealed);Path('sealed').chmod(0o755)
assert run('./sealed').split()==init
run(tool,'--set-execstack','--output','appended','sealed')
out=Path('appended').read_bytes()
_,new_off,_,rows,_=parse(out)
assert len(rows)==len(old)+2 and rows[-1][0]==1 and rows[-1][1]==int(init[1])
assert all(out[i]==125 for i in marks) and out.endswith(b'\0application-trailer!\xff')
assert run('./appended').split()==[b'7',init[1],str(len(rows)).encode()]
# Every old prefix byte survives except e_phoff and e_phnum.
expected=bytearray(sealed[:-len(b'\0application-trailer!\xff')])
expected[32:40]=out[32:40]; expected[56:58]=out[56:58]
assert out[:len(expected)]==expected

# A large BSS ending well above the file must be rejected when the compact
# family is sealed and the EOF table exceeds the driver's padding budget.
bad=bytearray(sealed)
j=max(i for i,p in enumerate(old) if p[0]==1)
struct.pack_into(order+'Q',bad,oldoff+stride*j+40,1<<40)
Path('huge').write_bytes(bad)
r=subprocess.run([tool,'--set-execstack','--output','unwanted','huge'],capture_output=True)
assert r.returncode and b'padding budget' in r.stderr and not Path('unwanted').exists()

# The same named-field codecs produce new ELF32 and ELF64 records in either
# byte order. Foreign fixtures are checked structurally on this host.
root=Path(os.environ['PATCHELF_ROOT'])
for name in ['tests/no-rpath-prebuild/no-rpath-i386','tests/no-rpath-prebuild/no-rpath-s390',
             'tests/endianness/ppc64/main']:
    original=(root/name).read_bytes()
    before=bytearray(original)
    ord0,of,ps,progs,_=parse(before)
    for i,row in enumerate(progs):
        if row[0] in (0,0x6474e551): struct.pack_into(ord0+'I',before,of+i*ps,0x6ffffff0)
    Path('foreign').write_bytes(before)
    run(tool,'--clear-execstack','--output','foreign.edited','foreign')
    _,of2,ps2,after,sh2=parse(Path('foreign.edited').read_bytes())
    assert len(after)>len(progs) and of2!=of and ps2==ps and sh2==parse(before)[4]
    assert [p[1] for p in after if p[0]==0x6474e551]==[6]
    assert run(tool,'--print-execstack','foreign.edited')==b'execstack: -\n'
PY
