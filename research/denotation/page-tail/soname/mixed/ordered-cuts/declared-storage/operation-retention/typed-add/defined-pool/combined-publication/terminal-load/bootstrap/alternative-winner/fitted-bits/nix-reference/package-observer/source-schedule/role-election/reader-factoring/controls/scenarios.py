from pathlib import Path
import hashlib,struct,subprocess,runpy
def make(scratch,repo,source):
    scratch=Path(scratch);repo=Path(repo); source=Path(source)
    so=source.read_bytes(); assert hashlib.sha256(so).hexdigest()=="06f28083d88143aebba24ee6a7080d82c45f4bae47b381ba4155c489f07cf8a5"
    r=scratch/'fixtures'; r.mkdir(exist_ok=True)
    ref='1392e3b13cc1d05fcb41642f1e17659d2953ad84:lean/tests/fixtures/page-tail/'
    for n in ['probe.s','dynamic.ld','grow.py']:
        (r/n).write_bytes(subprocess.check_output(['git','-C',repo,'show',ref+n]))
    original,_=runpy.run_path(str(r/'grow.py'))['build'](r)
    assert hashlib.sha256(original).hexdigest()=='0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0'
    source_dir=repo/'research/denotation/page-tail/activated'
    role,election=runpy.run_path(str(source_dir/'common-traversal/precedence.py'))['make'](original)
    common=runpy.run_path(str(source_dir/'common-pages.py'))['build'](original)
    w=lambda x,o,v:struct.pack_into('<I',x,o,v)
    q=lambda x,o,v:struct.pack_into('<Q',x,o,v)
    u=lambda x,o:struct.unpack_from('<Q',x,o)[0]
    section=u(so,40); sym=section+2*64; dyn=section+6*64
    assert struct.unpack_from('<I',so,sym+4)==(11,) and struct.unpack_from('<I',so,dyn+4)==(6,)
    bad=bytearray(so)
    w(bad,u(so,sym+24)+24,0xffffffff)
    q(bad,u(so,dyn+24)+8,2**64-1)
    swapped=bytearray(bad)
    swapped[sym:sym+64],swapped[dyn:dyn+64]=swapped[dyn:dyn+64],swapped[sym:sym+64]
    absent=bytearray(election)
    pht=u(absent,32)
    assert struct.unpack_from('<I',absent,pht+56)==(2,)
    w(absent,pht+56,0)
    badpool=bytearray(so)
    q(badpool,u(so,dyn+24)+16+8,2**64-1)
    tail=bytearray(so)
    q(tail,dyn+32,u(so,dyn+32)+1)
    miss=bytearray(bad)
    w(miss,sym+40,0xfffffff0)
    q(miss,sym+24,len(so)*2)
    withdrawn=bytearray(so)
    q(withdrawn,u(so,dyn+24)+4*16,0x77770000)
    mixed=bytearray(so)
    extra=section+4*64
    mixed[extra:extra+64]=mixed[sym:sym+64]
    q(mixed,extra+32,24)
    perm=bytearray(mixed)
    perm[sym:sym+64],perm[extra:extra+64]=perm[extra:extra+64],perm[sym:sym+64]
    foreign=bytearray(miss)
    struct.pack_into('<H',foreign,18,62)
    cases={'elf':so,'rx':original,'decl-before-refs':bad,'refs-before-decl':swapped,
           'view-before-link':miss,'path-index-absent':badpool,'partial-row':tail,
           'no-DT_SYMTAB':withdrawn,'common-pages':common,'first-role':role,
           'first-election':election,'absent-conflicting-pht':absent,'foreign-bad-directory':foreign,'two-groups':mixed,'swapped-groups':perm,'short-ident':so[:3]}
    for n,b in cases.items():(scratch/n).write_bytes(b)
    return list(cases)
if __name__=='__main__':
    import sys
    print(*make(*sys.argv[1:]),sep='\n')
