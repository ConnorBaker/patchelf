"""Recover the joined proof on the original 027b PathRows from source. --lower reuses verified interfaces."""
import argparse, gzip, hashlib, json, os, shutil, struct, subprocess as sp, sys, tempfile
from pathlib import Path

here = Path(__file__).resolve().parent
fit, shared, stored, pkg = here.parents[:4]
repo = Path(sp.check_output(['git','rev-parse','--show-toplevel'],cwd=here,text=True).strip())
p = argparse.ArgumentParser(description=__doc__)
p.add_argument('sdk',type=Path,help='Lean 4.29.1 bin directory')
p.add_argument('--cli',type=Path,default=repo/'lean/.lake/packages/Cli')
p.add_argument('--lower',type=Path,help='existing flat 027b module prefix')
p.add_argument('--bash',type=Path,default=Path('/nix/store/czx7cscpnqqmc9nwmbpnv2zcvck64mmf-bash-5.3p20/bin/bash'))
p.add_argument('--rebind-to',type=Path,help='verify a freshly built --lower against its source/facet/import ledger and recompile all research units')
p.add_argument('--with-prefix', nargs=argparse.REMAINDER, metavar='COMMAND',
    help='after verifying all parent checks, run COMMAND in the proof directory with the verified LEAN_PATH and SDK on PATH')
a=p.parse_args()
if a.rebind_to and not a.lower: p.error('--rebind-to requires --lower')
fresh=json.loads(a.rebind_to.read_text()) if a.rebind_to else {}
sdk=a.sdk.resolve()
records=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
cold=json.loads((here/'cold-facets.json').read_text()) if not a.lower else {}
digest=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
def blob(pin,file):
    return sp.check_output(['git','-C',repo,'show',pin+':'+str(file.relative_to(repo))])

with tempfile.TemporaryDirectory(prefix='canonical-fitting-join-') as tmp:
    work=Path(tmp)/'proof';work.mkdir()
    lib=a.lower.resolve() if a.lower else Path(tmp)/'lib'
    if not a.lower:lib.mkdir()
    env=os.environ|{'LEAN_PATH':f'{work}:{lib}','PATH':f'{sdk}:'+os.environ['PATH']}
    def run(*args,**kwargs):
        return sp.run(args,env=env,cwd=work,check=True,**kwargs)
    for n in ['Selected','Election','SourceAction','Package','Runtime','Qualify','RowEdit','Stored','Fit','Guarded','Canonical','RewriteFrame','RewriteSpan']:
        if n=='Selected': pin,d='2be342edb',pkg.parents[1]/'normalize/selector'
        elif n in ['Runtime','Qualify']: pin,d='2be342edb',pkg.parent/'retag'
        elif n in ['RowEdit','Stored']: pin,d='f04c68c2f',stored
        elif n in ['Fit','Guarded']:pin,d='75cfdee98',fit
        elif n=='Canonical':pin,d='d3b3d3bcc',stored/'ordinary-comparison/corpus/new-spelling/public-source/executed'
        elif n.startswith('Rewrite'):pin,d='75cfdee98',repo/'research/production-cli-parity/installed-nix-version-needs/new-spelling/version-slot/encode-pool-factor'
        else:pin,d='83a98b768',pkg
        (work/(n+'.lean')).write_bytes(blob(pin,d/(n+'.lean')))
    for pin,file in [('c417e2003',pkg/'independent-readers/two-indices.patch'),('5d12fa071',shared/'shared.patch'),('75cfdee98',fit/'project.patch')]:
        run('patch','-s','-p1',input=blob(pin,file))
    run('patch','-s','-p1','-i',here/'coordinates.patch')
    for src in here.glob('*.lean'):shutil.copyfile(src,work/src.name)
    # The ledger is in direct-dependency order, including both imported Cli leaves.
    seen=set()
    actual={}
    for n,r in records.items():
        assert set(r['deps'])<=seen
        normal=n.startswith(('Patchelf.','Cli.'))
        root=lib if normal else work
        f=root/Path(*n.split('.')).with_suffix('.lean')
        if normal and not a.lower:
            f.parent.mkdir(exist_ok=True,parents=True);rel=f.relative_to(lib)
            f.write_bytes(blob('027bebb85',repo/'lean'/rel) if n.startswith('Patchelf.') else
                sp.check_output(['git','-C',a.cli,'show','7802da0:'+str(rel)]))
        assert digest(f)==r['source'],n
        if not normal or not a.lower:
            run(sdk/'lean','--root='+str(root),'-DwarningAsError=true','-o',f.with_suffix('.olean'),f)
        got=digest(f.with_suffix('.olean'))
        if a.rebind_to and normal:
            assert fresh[n]['source']==r['source'],n
            assert all(digest(f.with_suffix(ext))==sha for ext,sha in fresh[n]['facets'].items()),n
        elif not a.rebind_to:
            assert got==cold.get(n,r['olean']),n
        deps=[Path(x) for x in sp.check_output([sdk/'lean','--deps',f],env=env,text=True).splitlines()]
        edges=['.'.join(x.relative_to(ro).with_suffix('').parts) for x in deps for ro in [work,lib] if x.is_relative_to(ro)]
        assert edges==r['deps'],n
        direct={k:actual[k]['olean'] for k in edges}
        for x in deps:
            for ro in [work,lib]:
                if x.is_relative_to(ro):
                    assert digest(x)==direct['.'.join(x.relative_to(ro).with_suffix('').parts)],n
        if a.rebind_to and normal: assert direct==fresh[n]['direct'],n
        actual[n]=dict(source=r['source'],olean=got,lines=r['lines'],deps=edges)
        seen.add(n)
    (work/'verified-bindings.json').write_text(json.dumps(actual))
    for n in ['SourceBound','VerifyJoin']:run(sdk/'leanchecker',n)
    src=a.bash.resolve();assert digest(src)=='7645d8a9d01ee94760f41a829ed77efd1fc248ad8ce55c5f4cc326761710d519'
    out=work/'result'
    def apply(src,w):return sp.run([sdk/'lean','--run',work/'VerifyJoin.lean',src,w,out],env=env,capture_output=True)
    def good(src):
        r=apply(src,'$ORIGIN/../lib');assert r.returncode==0,r.stderr
        assert digest(out)=='dca3b4cc230c49e5d4554878ae26955794772363e3dc6507ec4eae79af65b7fc'
    good(src)
    old=bytearray(src.read_bytes());assert struct.unpack_from('<Q',old,1043128)==(29,)
    struct.pack_into('<Q',old,1043128,15);rp=work/'original-rpath';rp.write_bytes(old);good(rp)
    unchanged=work/'unchanged';unchanged.write_bytes(out.read_bytes());out.write_bytes(b'sentinel')
    assert b'unchanged spelling' in apply(unchanged,'$ORIGIN/../lib').stderr and out.read_bytes()==b'sentinel'
    (work/'symbol.c').write_text('int PKG_SUFFIX(void) { return 37; }')
    libso=work/'symbol.so'
    run('cc','-shared','-nostdlib','-fPIC','-Wl,--build-id=none','-Wl,--hash-style=both','-Wl,-rpath,XPKG_SUFFIX','symbol.c','-o',libso)
    b=bytearray(libso.read_bytes()); sh=struct.unpack_from('<Q',b,40)[0]; stride,count=struct.unpack_from('<HH',b,58)
    sym,=[n for n in range(sh,sh+stride*count,stride) if struct.unpack_from('<I',b,n+4)[0]==11]
    struct.pack_into('<Q',b,sym+32,struct.unpack_from('<Q',b,sym+56)[0])
    short=work/'short.so';short.write_bytes(b)
    for src,msg in [(libso,b'not canonical exclusive slot'),(short,b'original owner or symbol extent')]:
        r=apply(src,'Z');assert r.returncode!=0 and msg in r.stderr and out.read_bytes()==b'sentinel',(src,r.stderr)
    print('PASS two tag branches, unchanged and two symbol refusals, both kernels and complete graph')
    if a.with_prefix:
        run(*a.with_prefix)
