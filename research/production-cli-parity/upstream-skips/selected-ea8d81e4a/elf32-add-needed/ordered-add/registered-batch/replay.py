"""Compile the matched source reverse, validate every imported facet and exercise the actual files."""
import argparse, gzip, hashlib, io, json, os, shutil, struct, subprocess as sp, sys, tarfile, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
a=argparse.ArgumentParser(description=__doc__)
a.add_argument('normal',type=Path,help='verified direct 8659 or 132155ba normal prefix')
a.add_argument('sdk',type=Path,help='Lean 4.29.1 bin directory')
a.add_argument('--guest',nargs=3,type=Path,metavar=('QEMU_I386','LD_LINUX','LIBC'))
a.add_argument('--on-b192',action='store_true',help='use the layout proof successor + held case70')
args=a.parse_args(); lower=args.normal.resolve();sdk=args.sdk.resolve()
repo=Path(sp.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
pin='132155bae9b1a7989ca2d49904f66ba645e25bed'
records=here
if args.on_b192:
    pin='b192f052daf7fb4f48d6b426c7db8ba6e4670dbc'
    records=here/'on-b192'
product=lambda entry:sp.check_output(['git','-C',repo,'show',entry])
roster=json.loads(gzip.decompress((records/'bindings.json.gz').read_bytes()))
sources=json.loads((here/'sources.json').read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
with tempfile.TemporaryDirectory(prefix='batch-add-replay-') as temp:
    w=Path(temp)
    proj=w/'product'; proof=w/'proof'; proof.mkdir();proj.mkdir()
    (w/'version').write_bytes(product(pin+':version'))
    kit=w/'sources.py';kit.write_bytes(product('2fdd9b709:research/production-cli-parity/grow-eof-dispatch/section-readings/program-readings/joined-0834265e/common-command/on-c326/sources.py'))
    sp.run([sys.executable,kit,repo,w],check=True)
    env={**os.environ,'PATH':str(sdk)+os.pathsep+os.environ['PATH'],'LEAN_PATH':str(proof)+os.pathsep+str(proj)}
    done=set()
    def build(n):
        if n in done:return
        rec=roster[n]
        for child in rec['direct']:build(child)
        base=proj if n.startswith(('Patchelf.','Cli.')) else proof
        rel=Path(*n.split('.')); s=rel.with_suffix('.lean'); (base/s).parent.mkdir(exist_ok=True,parents=True)
        dest=base/s
        if n.startswith('Patchelf.'):dest.write_bytes(product(pin+':lean/'+str(s)))
        elif n.startswith('Cli.'):shutil.copyfile(lower/s,dest)
        elif (here/s).is_file():shutil.copyfile(here/s,dest)
        elif n in sources:dest.write_bytes(product(sources[n]))
        else:shutil.copyfile(w/'joined'/s,dest)
        assert sha(dest)==rec['source'],n
        same=base==proj and all((lower/rel.with_suffix(ext)).is_file() and sha(lower/rel.with_suffix(ext))==h for ext,h in rec['facets'].items())
        if same:
            for ext,h in rec['facets'].items():
                fac=rel.with_suffix(ext);assert sha(lower/fac)==h,(n,ext)
                shutil.copyfile(lower/fac,base/fac)
        else:
            sp.run([sdk/'lean','-DwarningAsError=true','-o',rel.with_suffix('.olean'),s],cwd=base,env=env,check=True)
        for ext,h in rec['facets'].items():assert sha(base/rel.with_suffix(ext))==h,(n,ext)
        done.add(n)
    build('Patchelf.Main');build('UsefulAdd')
    sp.run([sys.executable,here.parent/'original/roster.py',sdk,w/'bound.gz','Patchelf.Main','UsefulAdd'],cwd=w,env=env,check=True)
    assert json.loads(gzip.decompress((w/'bound.gz').read_bytes()))==roster
    for n in ['Patchelf.Elf.OrderedAdd','UsefulAdd']:sp.run([sdk/'leanchecker',n],cwd=proof,env=env,check=True)
    sp.run([sdk/'leanchecker','Registration'],cwd=proof,env=env,check=True)
    inputs=w/'inputs';results=w/'results';inputs.mkdir();results.mkdir()
    with tarfile.open(here.parent.parent/'fixtures.tar.gz') as fixtures:
        for n in ['ordinary','large','libfoo.so','libbar.so']:
            (inputs/n).write_bytes(fixtures.extractfile('lld/'+n).read())
    b=bytearray((inputs/'ordinary').read_bytes());p=0x490
    assert struct.unpack_from('<I',b,p)[0]==1 and struct.unpack_from('<I',b,p+14*8)[0]==12
    b[p+14*8:p+15*8]=b[p:p+8];(inputs/'duplicate').write_bytes(b)
    cases=w/'case70';cases.mkdir()
    ref=(pin if args.on_b192 else '5fe0a594a2e6322f00c12fc67972ce1f726b1345')+':lean/tests/fixtures/'
    for file in ['elf32_roles.py','add-needed-anchor.py','add-needed-anchor.elf.gz','add-needed-anchor-stripped.elf.gz']:
        (cases/file).write_bytes(product(ref+file))
    for k,f in [('client','add-needed-anchor.elf.gz'),('stripped','add-needed-anchor-stripped.elf.gz')]:
        (inputs/k).write_bytes(gzip.decompress((cases/f).read_bytes()))
    env.update(BATCH_ADD_INPUTS=str(inputs),BATCH_ADD_OUTPUTS=str(results),PYTHONDONTWRITEBYTECODE='1')
    def match(command,record):
        result=sp.check_output(command,cwd=w,env=env)
        assert result==(here/record).read_bytes(),(record,result)
    match([sdk/'lean',here/'DataGrid.lean'],'grid.log')
    match([sdk/'lean','--run',here/'SourceCases.lean',inputs,results],'source.log')
    match([sdk/'lean','--run',here/'Layouts.lean',inputs,results],'layouts.log')
    match([sys.executable,here/'rows.py',cases,inputs,results],'rows.json')
    assert {p.name:sha(p) for p in results.iterdir()}==json.loads((here/'outputs.json').read_text())
    wrapper=w/'editor';wrapper.write_text('#!'+sys.executable+'\nimport os,sys\nassert not any("\\n" in a for a in sys.argv[1:])\nos.environ["NORMAL_ADD_ARGUMENTS"]="\\n".join(sys.argv[1:])\nos.execv('+repr(str(sdk/'lean'))+',['+repr(str(sdk/'lean'))+','+repr(str(here/'Invoke.lean'))+'])\n');wrapper.chmod(0o755)
    env['PATCHELF_BIN']=str(wrapper)
    match([sys.executable,cases/'add-needed-anchor.py'],'normal.log')
    if args.on_b192:
        env['JOINED_ADD_REISSUE']=str(results)
        data=sp.check_output([sdk/'lean',records/'Reissue.lean'],cwd=w,env=env,stderr=sp.STDOUT)
        assert data==(records/'reissue.log').read_bytes(),data
    if args.guest:
        qemu,ld,libc=[p.resolve() for p in args.guest];root=w/'runtime';root.mkdir()
        for p,n in [(ld,'ld-linux.so.2'),(libc,'libc.so.6')]:shutil.copy2(p,root/n)
        old=json.loads((here.parent/'batch/controls.json').read_text())['tools']
        for p,k in [(qemu,'qemu'),(ld,'lib/ld-linux.so.2'),(libc,'lib/libc.so.6')]:assert sha(p)==old[k],k
        assert json.loads(sp.check_output([sys.executable,here/'guest.py',inputs,results,inputs,qemu,root]))==json.loads(gzip.decompress((here/'guest.json.gz').read_bytes()))
    print("PASS 168 source bindings, both public kernels, original-source pairs, both placement budgets and strict case70")
