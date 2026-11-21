"""Re-elaborate the reader compatibility proof on an authenticated old or new product tree."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

here = Path(__file__).resolve().parent
packet = here.parent
repo = Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
old_pin='86f63c64f74427288d17b556f959b726cea8ddbc'
new_pin='74a206848bb27d4897bb98225b56bb5916509916'
ledgers={p:json.loads(gzip.decompress((packet/f).read_bytes())) for p,f in
         [(old_pin,'zero-boundaries/native-86f63c64f/main.json.gz'),
          (new_pin,'sparse-collector/native-74a206848/main.json.gz')]}
assert all(p==v['source'] for p,v in ledgers.items())
sha=lambda b: hashlib.sha256(b).hexdigest()
git=lambda ref,path: subprocess.check_output(['git','-C',repo,'show',ref+':lean/'+str(path)])
history=repo/'research/production-cli-parity/foreign-stored-needed/page-authority'
research={'PageOrigin':history,'Dense':packet/'dense-fallback','ZeroCells':packet/'zero-boundaries',
          'Baseline':None,**{name:here for name in ('FastOrigin','Materialize','OriginCases','Reached')},
          'Blocks':packet/'sparse-equality','Fragment':packet/'sparse-equality','Collector':packet/'sparse-equality',
          'EffectiveCell':packet/'sparse-collector','ByteFrame':packet,
          **{name:packet/'sparse-equality/traversal' for name in ('Traverse','Algebra','Attains','ReadPiece','Cursor','Refines')},
          'Compatible':here,'Admitted':here,'DomainLaw':packet/'sparse-collector'}
names=['FastOrigin.address','FastOrigin.offset','FastOrigin.direct','FastOrigin.covering',
       'FastOrigin.collectRange','FastOrigin.runtimeSuccess','FastOrigin.payloadSuccess','FastOrigin.agrees',
       'FastOriginCases.conservative','FastOriginCases.outsideFile','FastOrigin.sparseAgrees','FastOrigin.eachOKOfPayload','FastOrigin.retained','ObjectDomain.onOriginal']

def replay(sdk,work,source,lower,pin):
    ledger=ledgers[pin]
    is_new=pin==new_pin
    targets=['OriginCases','Reached','Admitted']
    roots=research.copy()
    audited=names.copy()
    if is_new:
        roots.update({'Prior86':None,'RawBridge':packet/'sparse-equality/traversal',
                      'Actual':packet/'sparse-equality/traversal','RawDomain':packet/'sparse-collector','Migration':here})
        targets.append('Migration')
        audited+=['ObjectBlocks.raw_blocks','ObjectDomain.rawOnOriginal','ObjectBlocks.actual_reads',
                  'ObjectBlocks.actual_equality','FastOrigin.migrate','FastOrigin.widthNecessary']
    env=os.environ|{'LEAN_PATH':str(work), 'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    def command(*args):
        proc=subprocess.run(args,cwd=work,env=env,text=True,capture_output=True)
        if proc.returncode or proc.stderr:
            raise RuntimeError(f'{args} ({proc.returncode})\n{proc.stdout}{proc.stderr}')
        return proc.stdout
    assert 'version 4.29.1' in command(sdk/'lean','--version')
    generated={}
    for name,folder in roots.items():
        if folder:
            generated[name]=(folder/(name+'.lean')).read_bytes()
            if is_new and name in {'ZeroCells','Materialize','Reached','Compatible','Admitted'}:
                # Bind only unqualified uses in old proofs/controls to the two archived declarations.
                import re
                generated[name]=re.sub(rb'(?<![.\w])(zeroFillCovers|objectPayload)\b',
                                       rb'Prior86.\1',generated[name])
                if name=='ZeroCells':
                    generated[name]=b'import Prior86\n'+generated[name]
        elif name=='Prior86':
            old=git(old_pin,'Patchelf/Elf/ClassObjects.lean')
            assert sha(old)==ledgers[old_pin]['modules']['Patchelf.Elf.ClassObjects']['sourceSHA']
            body=old[old.index(b'def zeroFillCovers'):old.index(b'abbrev ObjectValue')]
            generated[name]=(b'import Patchelf.Elf.ClassObjects\nopen Patchelf.Elf.ClassView\nnamespace Prior86\n'+body+b'end Prior86\n')
        else:
            original=git('b1fdcd302','Patchelf/Elf/ClassObjects.lean').decode()
            body=original[original.index('def objectPayload'):original.index('abbrev ObjectValue')]
            generated[name]=('import Patchelf.Elf.ClassObjects\nopen Patchelf.Elf.ClassView\nnamespace Baseline\n'+body+'end Baseline\n').encode()
    visited={}
    def load(name):
        if name in visited:
            return
        rel=Path(*name.split('.')).with_suffix('.lean')
        if name in generated:
            body=generated[name]
            deps=[line.split()[-1] for line in body.decode().splitlines() if line.startswith('import ')]
            deps=[d for d in deps if d in generated or d.startswith('Patchelf.')]
        else:
            row=ledger['modules'][name]
            body=git(pin,rel)
            assert sha(body)==row['sourceSHA']
            deps=row['direct']
        for d in deps:
            load(d)
        file=work/rel
        file.parent.mkdir(parents=True,exist_ok=True)
        file.write_bytes(body)
        actual={Path(p).relative_to(work).with_suffix('').as_posix().replace('/','.') for p in
                command(sdk/'lean','--deps',rel).splitlines() if Path(p).is_relative_to(work)}
        assert actual==set(deps),(name,actual,deps)
        if lower and name not in generated:
            for ext,digest in row['facets'].items():
                f=rel.with_suffix(ext)
                assert sha((lower/f).read_bytes())==digest
                (work/f).symlink_to(lower/f)
        else:
            command(sdk/'lean','-DwarningAsError=true','-o',rel.with_suffix('.olean'),rel)
        visited[name]={'source':sha(body),'lines':len(body.splitlines()),'deps':deps}
    for name in targets:
        load(name)
        command(sdk/'leanchecker',name)
    (work/'Audit.lean').write_text(''.join(f'import {n}\n' for n in targets if n!='Reached')+''.join(f'#print axioms {n}\n' for n in audited))
    axioms=command(sdk/'lean','-DwarningAsError=true','Audit.lean').splitlines()
    for n,line in zip(audited,axioms,strict=True):
        assert line.startswith("'"+n+"'") and 'sorry' not in line
        assert set(filter(None,line.partition('[')[2].removesuffix(']').split(', '))) <= {'propext','Quot.sound','Classical.choice'}
    assert sha(source.read_bytes())=='c99a8db846910b85d244c5a4188d7a45a3fb93f07cb80c9a4c646a16d7a48bf7'
    reached=command(sdk/'lean','--run','Reached.lean',source).strip()
    assert reached.count('[64, 64], 28, 27, 2048')==5
    imports=''.join(f'import {n}\n' for n in targets)
    owners=', '.join('"'+n+'"' for n in visited if n in generated)
    (work/'All.lean').write_text('import Lean\n'+imports+'open Lean\nrun_elab do\n'
        +'  let env ← getEnv\n  let mut count := 0\n  let owners : List String := ['+owners+']\n'
        +'  for (decl, info) in env.constants.toList do\n'
        +'    let some idx := env.getModuleIdxFor? decl | continue\n'
        +'    if owners.contains env.header.moduleNames[idx.toNat]!.toString then\n'
        +'      if info.isUnsafe then throwError "unsafe declaration {decl}"\n'
        +'      let ax ← collectAxioms decl\n'
        +'      if ax.any (fun n => ![`propext,`Quot.sound,`Classical.choice].contains n) then throwError "unexpected axioms {decl} {ax}"\n'
        +'      count := count+1\n  logInfo m!"{count}"\n')
    all_count=int(command(sdk/'lean','-DwarningAsError=true','All.lean').strip())
    assert all_count>0
    return {'revision':pin,'all_research_declarations':all_count,'reader_modules':visited,'axioms':axioms,'source_sha':sha(source.read_bytes()),'reached':reached}

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sdk',type=Path)
    cli.add_argument('--revision',choices=['86','74'],default='74')
    cli.add_argument('--lower',type=Path,help='reuse facets matching the selected native ledger')
    cli.add_argument('--libz',type=Path,default=Path.home()/'.mamba/envs/handheld/lib/libz.so.1.3.2')
    args=cli.parse_args()
    with tempfile.TemporaryDirectory() as d:
        print(json.dumps(replay(args.sdk.resolve(),Path(d),args.libz,args.lower.resolve() if args.lower else None,old_pin if args.revision=='86' else new_pin),indent=2))
