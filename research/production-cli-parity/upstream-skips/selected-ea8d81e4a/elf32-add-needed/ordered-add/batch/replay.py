"""Compile the matched source reverse, validate every imported facet and exercise the actual files."""
import argparse, gzip, hashlib, io, json, os, shutil, struct, subprocess as sp, sys, tarfile, tempfile
from pathlib import Path
here=Path(__file__).resolve().parent
a=argparse.ArgumentParser(description=__doc__)
a.add_argument('normal',type=Path,help='verified normal 11d, 04e, or final 145-module direct compiler prefix')
a.add_argument('sdk',type=Path,help='Lean 4.29.1 bin directory')
a.add_argument('--old-normal',type=Path,help='optional exact 04e baseline for fifteen prior verdicts')
a.add_argument('--guest',nargs=3,type=Path,metavar=('QEMU_I386','LD_LINUX','LIBC'))
args=a.parse_args(); lower=args.normal.resolve();sdk=args.sdk.resolve()
repo=Path(sp.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
pin='f3f34a41634ac12ac432e357be85848f87d81ab2'
product=lambda entry:sp.check_output(['git','-C',repo,'show',entry])
roster=json.loads(gzip.decompress((here/'bindings.json.gz').read_bytes()))
old=json.loads(gzip.decompress((here.parent/'original/public.gz').read_bytes()))
sources=json.loads((here/'sources.json').read_text()); expected=json.loads((here/'controls.json').read_text())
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
        same=base==proj and old[n]['source']==rec['source'] and old[n]['facets']==rec['facets']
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
    sp.run([sdk/'lean','-DwarningAsError=true',here/'Legacy.lean'],env=env,cwd=w,check=True)
    inputs=w/'inputs';results=w/'results';inputs.mkdir();results.mkdir()
    with tarfile.open(here.parent.parent/'fixtures.tar.gz') as fixtures:
        for n in ['ordinary','large','libfoo.so','libbar.so']:
            (inputs/n).write_bytes(fixtures.extractfile('lld/'+n).read())
    b=bytearray((inputs/'ordinary').read_bytes());p=0x490
    assert struct.unpack_from('<I',b,p)[0]==1 and struct.unpack_from('<I',b,p+14*8)[0]==12
    b[p+14*8:p+15*8]=b[p:p+8];(inputs/'duplicate').write_bytes(b)
    for f,r in expected['cases'].items():assert sha(inputs/f)==r['source']
    env.update(BATCH_ADD_INPUTS=str(inputs),BATCH_ADD_OUTPUTS=str(results))
    def match(cmd,file):
        x=sp.check_output(cmd,cwd=w,env=env);assert x==(here/file).read_bytes(),x
    match([sdk/'lean','-DwarningAsError=true',here/'ProcessGrid.lean'],'final-grid.log')
    match([sdk/'lean','--run',here/'Cases.lean',inputs,results],'final-source.log')
    match([sdk/'lean','--run',here/'NonFits.lean',inputs/'ordinary'],'nonfits.log')
    match([sys.executable,here/'pools.py',inputs,results],'pools.json')
    sp.run([sys.executable,here/'bounds.py',inputs/'ordinary',w/'bounds'],check=True)
    env['BATCH_ADD_BOUNDS']=str(w/'bounds')
    match([sdk/'lean','-DwarningAsError=true',here/'Bounds.lean'],'boundaries.log')
    for f,r in expected['cases'].items():
        for c in r['commands']:assert sha(results/(f+'-'+c['label']))==c['new']
    if args.old_normal:
        prev=args.old_normal.resolve()
        for n,r in json.loads(gzip.decompress((here/'04e-main.gz').read_bytes())).items():
            stem=Path(*n.split('.'))
            assert sha(prev/stem.with_suffix('.lean'))==r['source']
            assert all(sha(prev/stem.with_suffix(e))==h for e,h in r['facets'].items())
        previous=w/'previous-outputs';previous.mkdir()
        baseline_env={**env,'LEAN_PATH':str(prev),'BATCH_ADD_OUTPUTS':str(previous)}
        sp.run([sdk/'lean',here/'ProcessGrid.lean'],env=baseline_env,cwd=w,check=True)
        for f,r in expected['cases'].items():
            for c in r['commands']:assert sha(previous/(f+'-'+c['label']))==c['prior']
    if args.guest:
        (w/'guest/lib').mkdir(parents=True);(w/'relocated/pkgs').mkdir(parents=True)
        for p,k in zip(args.guest,['qemu','lib/ld-linux.so.2','lib/libc.so.6']):
            assert sha(p)==expected['tools'][k];shutil.copy2(p,w/'guest'/k)
        for n in ['libfoo.so','libbar.so']:shutil.copyfile(inputs/n,w/'relocated/pkgs'/n)
        sp.run([sys.executable,here/'guests.py',w],cwd=w,check=True)
    print('PASS matched sources, kernels, 15 ordinary actions, nine original-source certificates and bounded counted-name controls')
