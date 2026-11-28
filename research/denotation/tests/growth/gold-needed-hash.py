"""Reproduce the section/byte/provider constraints of upstream property case 12 on AArch64."""
import argparse
import os
from pathlib import Path
import re
from runpy import run_path
import shutil
import struct
import subprocess as sp
import tempfile

fixture = run_path(Path(__file__).with_name("needed-abs64.py"))
rows, env, pin, repo = (fixture[k] for k in ("rows", "ENV", "PIN", "ROOT"))
extra, dep = "libextra.so.0", "libdep.so.0"
probe = r'''
#define _GNU_SOURCE
#include <dlfcn.h>
#include <link.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
static uintptr_t slot, expected;
static void measure(const char *phase) {
    struct link_map *m;
    void *h = dlopen(NULL, RTLD_NOW);
    if (!h || dlinfo(h,RTLD_DI_LINKMAP,&m)) _exit(95);
    const ElfW(Dyn) *d = m->l_ld;
    uintptr_t hash = 0;
    for (; d->d_tag != DT_NULL; ++d)
        if (d->d_tag == DT_GNU_HASH) hash = d->d_un.d_ptr;
    void *rtti = dlvsym(h, "_ZTIi", "CXXABI_1.3");
    uintptr_t target = *(volatile uintptr_t *)(m->l_addr+slot);
    Dl_info provider;
    const char *object = dladdr((const void *)target,&provider) ? provider.dli_fname : "?";
    const unsigned char *old = (const unsigned char *)(m->l_addr+strtoull(getenv("OLD_HASH_VA"),NULL,0));
    const unsigned char *hole = (const unsigned char *)(m->l_addr+strtoull(getenv("HOLE_VA"),NULL,0));
    dprintf(2,"%s:hash=%lx raw=%u,%u copy=%d bound=%s\n",phase,(unsigned long)hash,*old,*hole,rtti==(void *)(m->l_addr+expected),object);
}
__attribute__((constructor)) static void before(void) {
    slot=strtoull(getenv("SLOT_VA"),NULL,0);
    expected=strtoull(getenv("RTTI_VA"),NULL,0);
    measure("before");
}
__attribute__((destructor)) static void after(void) {measure("after");}
'''


def assignment(raw, fixed=()):
    ps, ss = rows(raw)
    loads = [p for _, p in ps if p[0] == 1 and p[1] & 4]
    def address(pos, size):
        va, = {p[3] + pos - p[2] for p in loads if p[2] <= pos <= pos + size <= p[2] + p[5]}
        return va
    _, dyn = next(row for row in ss if row[1][1] == 6)
    hp, h = next(row for row in ss if row[1][1] == 0x6ffffff6)
    pp, pool = ss[dyn[6]]
    spelling = extra.encode() + b'\0'
    end = pool[4] + pool[5]
    assert pool[1] == 3 and end <= h[4] < end + len(spelling) <= h[4] + h[5]
    occupied = sorted((s[4], s[4]+s[5]) for _, s in ss if s[1] != 8 and s[2]&2 and s[5])
    assert not any(a < end + len(spelling) and end < b for a,b in occupied if a != h[4])
    offers = ((b+h[8]-1)//h[8]*h[8] for (_,b),(c,_) in zip(occupied,occupied[1:])
              if (b+h[8]-1)//h[8]*h[8]+h[5] <= c)
    hole = next(x for x in offers if any(p[2] <= x <= x+h[5] <= p[2]+p[5] for p in loads))
    va = address(hole,h[5])
    assert address(h[4],h[5]) == h[3] and address(pool[4],pool[5]+len(spelling)) == pool[3]
    positions = range(dyn[4],dyn[4]+dyn[5],16)
    data = [struct.unpack_from('<QQ',raw,p) for p in positions]
    j = next(i for i,(tag,_) in enumerate(data) if tag == 0)
    live = list(zip(positions,data[:j]))
    fields = {tag:(pos+8,n) for pos,(tag,n) in live}
    needed = [(pos,n) for pos,(tag,n) in live if tag == 1]
    assert fields[5][1] == pool[3] and fields[10][1] == pool[5]
    assert fields[0x6ffffef5][1] == h[3] and data[j+1][0] == 0
    out = bytearray(raw)
    out[hole:hole+h[5]] = raw[h[4]:h[4]+h[5]]
    out[end:end+len(spelling)] = spelling
    words = [(hp+16,va), (hp+24,hole), (fields[0x6ffffef5][0],va),
             (pp+32,pool[5]+len(spelling)), (fields[10][0],pool[5]+len(spelling))]
    for (p,_), index in zip(needed,[pool[5]]+[n for _,n in needed[:-1]]):
        words.append((p+8,index))
    for p,n in words:
        struct.pack_into('<Q',out,p,n)
    struct.pack_into('<QQ',out,positions[j],1,needed[-1][1])
    assert len(raw) == len(out) and raw[pool[4]:end] == out[pool[4]:end]
    for v in fixed:
        i, = {p[2]+v-p[3] for p in loads if p[3] <= v < p[3]+p[5]}
        if out[i] != raw[i]:
            return None
    return out, (h[3], va), (h[4], hole), h[5]


def replay(work, case, selected, upstream, broader, candidate):
    src = case/'app'
    raw = src.read_bytes()
    out, addresses, offsets, hash_size = assignment(raw)
    derived = work/'derived'
    derived.write_bytes(out)
    derived.chmod(0o755)
    images = [src,derived]
    for tool,dest,ok in [(selected,'refused',False),(upstream,'cpp',True),(broader,'broader',True)]:
        dest = work/dest
        dest.write_bytes(b'sentinel')
        q = sp.run([tool,'--add-needed',extra,'--output',dest,src],capture_output=True)
        assert (q.returncode == 0) == ok, q
        if ok:
            dest.chmod(0o755)
            images.append(dest)
        else:
            assert dest.read_bytes() == b'sentinel'
    old_names = sp.check_output([selected,'--print-needed',src])
    for image in images[1:]:
        assert sp.check_output([selected,'--print-needed',image]) == extra.encode()+b'\n'+old_names
    assert sp.check_output(['readelf','-W','--dyn-syms',src]) == sp.check_output(['readelf','-W','--dyn-syms',derived])
    rels = sp.check_output(['readelf','-Wr',src],text=True).splitlines()
    def reloc(kind,name):
        line, = [r for r in rels if kind in r and name in r]
        return int(line.split()[0],16)
    slot, copy = reloc('JUMP_SLOT','dep_value'), reloc('COPY','_ZTIi')
    observer = work/'probe.so'
    sp.run(['cc','-shared','-fPIC','-x','c','-','-o',observer,'-ldl'],input=probe.encode(),check=True)
    both = work/'both'
    both.mkdir()
    shutil.copyfile(case/dep,both/dep)
    versions = work/'version.map'
    versions.write_text('LIBDEP_1.0 { global: dep_value; local: *; };\n')
    sp.run(['cc','-fPIC','-shared','-x','c','-',f'-Wl,--version-script={versions}',f'-Wl,-soname,{dep}',
            '-o',both/extra],input=b'int dep_value(void) { return 73; }',check=True)
    for name in (dep,extra):
        (work/name).mkdir()
        os.link(both/name,work/name/name)
    before = tuple(raw[p] for p in offsets)
    after = tuple(out[p] for p in offsets)
    for i,v in enumerate(addresses):
        assert before[i] != after[i] and assignment(raw, [v]) is None
    old, hole = offsets
    packet = raw[old:old+hash_size]
    assert raw[hole:hole+hash_size] == bytes(hash_size)
    full_hold = range(addresses[1],addresses[1]+hash_size)
    for label, seed, first_ok, full_ok in [('zero',b'',False,False),('first',packet[:1],True,False),
                                          ('full',packet,True,True),('conflict',b'\xa5',False,False)]:
        origin = bytearray(raw)
        origin[hole:hole+len(seed)] = seed
        assert assignment(origin)[0] == out
        for hold,ok in [([addresses[1]],first_ok),(full_hold,full_ok)]:
            assert (assignment(origin,hold) is not None) == ok
        original = work/label
        original.write_bytes(origin)
        original.chmod(0o755)
        for mode in ({},{'LD_BIND_NOW':'1'}):
            assert sp.check_output([original],cwd='/',env=env | mode | dict(LD_LIBRARY_PATH=str(both))) == b'42'
        if full_ok:
            assert sum(a!=b for a,b in zip(origin,out)) == 30
        if candidate:
            dest = work/'candidate'
            dest.write_bytes(b'sentinel')
            result = sp.run([candidate,'--add-needed',extra,'--output',dest,original],capture_output=True)
            assert result.returncode == (0 if label=='zero' else 1), result
            assert dest.read_bytes() == (out if label=='zero' else b'sentinel'), label
    for image in images:
        for present in ('both',dep,extra):
            for eager in (False,True):
                provider = dep if image == src else extra
                success = present in ('both',provider)
                e = env | dict(LD_PRELOAD=str(observer),LD_LIBRARY_PATH=str(work/present),
                               OLD_HASH_VA=hex(addresses[0]),HOLE_VA=hex(addresses[1]),
                               SLOT_VA=hex(slot),RTTI_VA=hex(copy))
                if eager: e['LD_BIND_NOW']='1'
                run = sp.run([image],cwd='/',env=e,capture_output=True)
                assert run.returncode == (0 if success else 127), (image,present,eager,run)
                if success:
                    assert run.stdout == (b'42' if provider == dep else b'73')
                    trace = re.findall(r'^(before|after):hash=([0-9a-f]+) raw=(\d+),(\d+) copy=1 bound=(.+)$',
                                       run.stderr.decode(),re.M)
                    assert [s[0] for s in trace] == ['before','after'], run
                    for phase,h,x,y,bound in trace:
                        assert int(h,16) == addresses[image == derived]
                        assert (int(x),int(y)) == (after if image == derived else before)
                        assert Path(bound) == (work/present/provider if phase=='after' or eager else image)
                else:
                    assert provider.encode() in run.stderr and not run.stdout
    print('sizes', [p.stat().st_size for p in images], 'hash VAs',list(map(hex,addresses)),
          'raw',before,after,'changed',sum(a!=b for a,b in zip(raw,out)),'24 provider/phase checks passed')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('selected','upstream','broader'): parser.add_argument(name,type=Path)
    parser.add_argument('--packet-candidate','--candidate',type=Path)
    args = parser.parse_args()
    tools = [p.resolve() for p in (args.selected,args.upstream,args.broader)]
    with tempfile.TemporaryDirectory(prefix='gold-needed-') as tmp, \
         tempfile.TemporaryDirectory(dir='/tmp',prefix='gold-seed-') as short:
        work = Path(tmp)
        # RUNPATH length affects earlier edit decisions and hence the generator's RNG state.
        seed = Path(short)/('g' * (39-len(os.fsencode(short))-1))
        assert len(os.fsencode(seed)) == 39
        seed.mkdir()
        script = sp.check_output(['git','-C',repo,'show',pin+':tests/property-rewrite.sh'])
        ran = sp.run(['sh','-e'],input=script,cwd=work,capture_output=True,env=env | dict(
            PATH='/usr/bin:/bin',LC_ALL='C',PATCHELF=str(tools[0]),TMPDIR=str(seed),SEED='2085591',ITERS='12'))
        assert b'FAIL case 12: patchelf failed: --add-needed libextra.so.0' in ran.stdout, ran.stdout
        replay(work,work/'property-fail-2085591-12',*tools,
               args.packet_candidate.resolve() if args.packet_candidate else None)


if __name__ == '__main__': main()
