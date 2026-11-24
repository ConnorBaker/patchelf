"""Two concrete source projections, each in both admissible orderings."""
import ctypes
import os
from pathlib import Path
import shutil
import struct
import subprocess as sp
import sys

stage = Path(sys.argv[1]).resolve()
dst = stage / 'variants'
dst.mkdir()
pack = stage / 'pack'
tool = pack / 'RUNPATH-lean-tools'
for profile, chosen, other, misses, before, rel in [
    ('four', 'winner', 'rival', ['absent'], [], '$ORIGIN/fallback-a'),
    ('six', 'rival', 'winner', ['never', 'also-absent'], ['$ORIGIN/empty'], '$ORIGIN/private-b')
]:
    winner = pack / chosen
    competitor = pack / other
    missing = [dst/n for n in misses]
    original = ':'.join(map(str, [*before, *missing, winner, competitor, rel]))
    target = ':'.join(map(str, [*before, winner, rel]))
    binary = dst/(profile + '.so')
    sp.run(['cc','-shared','-fPIC','-nostdlib', '-Wl,--build-id=none,--enable-new-dtags,-rpath,' + original,
            '-x','c','-','-x','none','-L'+str(winner),'-lfit','-o',binary],
           input=b'extern int answer(void);int bound(void){return answer();}',check=True)
    raw = bytearray(binary.read_bytes())
    ph = struct.unpack_from('<Q',raw,32)[0]
    phsz,n = struct.unpack_from('<HH',raw,54)
    dyn = next(struct.unpack_from('<Q', raw, ph + j*phsz+8)[0] for j in range(n)
               if struct.unpack_from('<I',raw,ph+j*phsz)[0]==2)
    assert (struct.unpack_from('<Q',raw,dyn)[0],struct.unpack_from('<Q',raw,dyn+16)[0])==(1,29)
    for order in ('normal','swapped'):
        pkg=dst/(profile+'-'+order)
        pkg.mkdir()
        out = pkg/'engine.so'
        if order=='swapped':
            raw[dyn:dyn+16],raw[dyn+16:dyn+32] = raw[dyn+16:dyn+32],raw[dyn:dyn+16]
        src = dst/(profile+'-'+order+'.input')
        src.write_bytes(raw)
        out.write_bytes(raw)
        log=pkg.with_suffix('.log')
        calls=pkg.with_suffix('.calls')
        def guest():
            return sp.check_output([sys.executable,'-c','import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).bound())',out],text=True).strip()
        expected='31' if chosen=='winner' else '73'
        assert guest()==expected
        run=sp.run(['strace','-f','-qq','-s','400','-e','trace=%file','-o',calls,'bash','-c',
                    'source "$1/predicate.sh"; source "$1/hook.sh"; prefix="$2"; eval "${fixupOutputHooks[0]}"','sh',stage,pkg],
                   env=dict(os.environ,PATH=str(tool)+':'+os.environ['PATH'],TRACE=str(log),PATCH=str(stage/'editor/.lake/build/bin/patchelf')),
                   capture_output=True,check=True)
        assert log.read_text().splitlines()==['--shrink-rpath',str(out),'status 0']
        assert sp.check_output([stage/'editor/.lake/build/bin/patchelf','--print-rpath',out],text=True).strip()==target
        assert guest()==expected and out.read_bytes()!=src.read_bytes()
        paths=[str(x/'libfit.so') for x in missing+[winner]]
        lines=[l for l in calls.read_text().splitlines() if any('"'+p+'"' in l for p in paths)]
        assert len(lines)==len(paths) and all('"'+p+'"' in l for p,l in zip(paths,lines))
        assert not any('"'+str(competitor/'libfit.so')+'"' in l for l in calls.read_text().splitlines())
        pkg.with_suffix('.target').write_text(target)
        pkg.with_suffix('.old').write_text(original)
        pkg.with_suffix('.opens').write_text('\n'.join(paths))
        print(profile,order,f'libfit={expected}',f'opens={len(paths)}',target)
