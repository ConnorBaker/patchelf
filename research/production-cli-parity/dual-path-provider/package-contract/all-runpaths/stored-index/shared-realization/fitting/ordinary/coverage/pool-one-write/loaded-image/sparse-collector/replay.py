#!/usr/bin/env python3
"""Rebuild only the six affected observer modules and replay the chosen object reader."""
from argparse import ArgumentParser
from pathlib import Path
import gzip
import hashlib
import json
import os
import struct
import subprocess as sp
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = ['ClassObjects', 'MappedRequirements', 'PathVersionNeeds', 'MappedPathSet',
           'ClassSymbolVersions', 'PathVersionPlacement']

def digest(data):
    return hashlib.sha256(data).hexdigest()

def source(repo,rev,filename):
    return sp.check_output(['git','-C',repo,'show',rev+':'+filename])

def verify(product,old,cli,base,clilib):
    data=json.loads(gzip.decompress(old.read_bytes()))
    for name,row in data['modules'].items():
        if name.startswith('Cli.'):
            bs=source(cli,data['Cli'],row['source'].removeprefix('.lake/packages/Cli/'))
            lib=clilib
        else:
            bs=source(product,'18a66998a','lean/'+row['source'])
            lib=base
        assert digest(bs)==row['sourceSHA'],name
        for ext,want in row['facets'].items():
            assert digest((lib/(name.replace('.','/')+ext)).read_bytes())==want,(name,ext)
        for dep, files in row['compilerBindings'].items():
            for actual,want in files.items():
                assert data['modules'][dep]['facets'][actual.split(dep.replace('.','/'))[-1]]==want
    return data

def run():
    ap=ArgumentParser(description=__doc__)
    for arg in ('repo','sdk','lib','cli-lib','cli','ledger','reference','z','zstd','report'):
        ap.add_argument('--'+arg,type=Path,required=True)
    ap.add_argument('--choice',choices=['selected','byte-map','block-map','ordered-block','nonzero-runs','block-map-cover'],
                    default='block-map-cover')
    ap.add_argument('--fresh', action='store_true',help='Also replay all imported constants in a fresh kernel for the chosen domain and electors.')
    args=ap.parse_args()
    for k,v in vars(args).items():
        if isinstance(v,Path):setattr(args,k,v.resolve())
    old=json.loads((HERE/'measurements.json').read_text())
    assert digest(args.ledger.read_bytes())==old['lowerLedgerSHA']
    data=verify(args.repo,args.ledger,args.cli,args.lib,args.cli_lib)
    tested=json.loads((HERE.parent/'native-split-zero/matched.json').read_text())
    assert digest(args.reference.read_bytes())==tested['upstream']
    report={'choice':args.choice,'sourceModules':len(data['modules'])}
    with tempfile.TemporaryDirectory(prefix='patchelf-object-replay-') as temp:
        work=Path(temp);src=work/'src';src.mkdir();lib=work/'lib';lib.mkdir()
        for root in [args.lib,args.cli_lib]:
            for name,row in data['modules'].items():
                if ('Cli.' in name)!=(root==args.cli_lib) and args.cli_lib!=args.lib:continue
                if args.choice!='selected' and name.startswith('Patchelf.Elf.') and name.split('.')[-1] in MODULES:continue
                for ext in row['facets']:
                    rel=name.replace('.','/')+ext; dest=lib/rel
                    if not dest.exists():
                        dest.parent.mkdir(exist_ok=True,parents=True);dest.symlink_to(root/rel)
        env=dict(os.environ,LEAN_PATH=str(lib),PATH=str(args.sdk)+os.pathsep+os.environ['PATH'])
        def command(argv):
            r=sp.run(argv,cwd=src,env=env,capture_output=True,text=True)
            if r.returncode:raise RuntimeError(f'{argv!s}\n{r.stdout}\n{r.stderr}')
            return r.stdout
        if args.choice!='selected':
            e=src/'lean/Patchelf/Elf';e.mkdir(parents=True)
            for m in MODULES:(e/(m+'.lean')).write_bytes(source(args.repo,'18a66998a','lean/Patchelf/Elf/'+m+'.lean'))
            command(['git','apply','--whitespace=error',HERE/(args.choice+'.patch')])
            for m in MODULES:
                name='Patchelf/Elf/'+m
                r=sp.run([args.sdk/'lean','-DwarningAsError=true','-o',lib/(name+'.olean'),name+'.lean'],
                         env=env,cwd=src/'lean',capture_output=True,text=True)
                if r.returncode:raise RuntimeError(r.stdout+r.stderr)
        cases=work/'cases';cases.mkdir()
        archive=HERE.parent/'native-split-zero/fixture-inputs.tar.gz'
        with tarfile.open(archive,'r:gz') as tar:
            bs=tar.extractfile('file-prefix.so').read()
            (cases/'file-prefix.so').write_bytes(bs)
        orig=cases/'file-prefix.so';out=cases/'upstream.so';change=cases/'changed.so'
        command([args.reference,'--force-rpath','--set-rpath','$ORIGIN/lib','--output',out,orig])
        bs=bytearray(out.read_bytes());off,=struct.unpack_from('<Q',bs,32);step,count=struct.unpack_from('<HH',bs,54)
        spot,=[q for q in range(off,off+step*count,step) if struct.unpack_from('<II6Q',bs,q)==(1,6,0,0x120000,0x120000,4,2**20,65536)]
        struct.pack_into('<Q',bs,spot+32,3);change.write_bytes(bs)
        assert all(digest(p.read_bytes())==old['source_sha256'][p.name] for p in [orig,out,change])
        for name,argv in [('Bench',[args.z,args.zstd]),('ZeroBench',[orig]),('Domain',[orig])]:
            report[name]=command([args.sdk/'lean','-DwarningAsError=true','--run',HERE/(name+'.lean'),*argv]).splitlines()
        if args.choice!='selected':
            report['Controls']=command([args.sdk/'lean','-DwarningAsError=true','--run',HERE/'Controls.lean',args.zstd]).splitlines()
            report['Probe']=command([args.sdk/'lean','-DwarningAsError=true','--run',HERE/'Probe.lean',orig,out,change]).splitlines()
            assert 'retained=Except.ok () direct=Except.ok () check=true' in report['Probe'][0]
            assert 'retained=Except.error "initial object data changed" direct=Except.error "initial object data changed" check=false' in report['Probe'][1]
        if args.choice in ['block-map','block-map-cover']:
            for file in [orig,out,change]:
                prefix=work/('dump-'+file.stem)
                report[file.stem]=command([args.sdk/'lean','-DwarningAsError=true','--run',HERE/'ByteOracle.lean',file,prefix]).splitlines()
                assert all(digest(f.read_bytes())==old['full_object_sha256'][f.name] for f in work.glob(prefix.name+'.*'))
                assert len(list(work.glob(prefix.name+'.*')))==5
        (src/'EffectiveCell.lean').write_bytes((HERE/'EffectiveCell.lean').read_bytes())
        report['geometry']=command([args.sdk/'lean','-DwarningAsError=true','-o',lib/'EffectiveCell.olean','EffectiveCell.lean']).splitlines()
        geom = (src/'EffectiveCell.lean').read_bytes()
        report['geometrySource']={'sha256':digest(geom),'lines':len(geom.splitlines())}
        kernels=['EffectiveCell']
        if args.choice=='block-map-cover':
            family=next(d for d in HERE.parents if d.name=='production-cli-parity')
            modules=[family/'foreign-stored-needed/page-authority/PageOrigin.lean',
                HERE.parent/'dense-fallback/Dense.lean',HERE.parent/'prior-byte-meaning/FastOrigin.lean',
                *[HERE.parent/'sparse-equality'/(m+'.lean') for m in ('Blocks','Fragment')],
                *[HERE.parent/'sparse-equality/traversal'/(m+'.lean') for m in ('Traverse','Algebra')],
                HERE/'DomainLaw.lean', HERE.parent/'sparse-equality/traversal/RawBridge.lean', HERE/'RawDomain.lean', HERE/'Enrolled.lean']
            proofSources={}
            for module in modules:
                text=module.read_bytes()
                (src/module.name).write_bytes(text)
                proofSources[module.stem]={'sha256':digest(text),'lines':len(text.splitlines())}
                command([args.sdk/'lean','-DwarningAsError=true','-o',lib/(module.stem+'.olean'),module.name])
            report['domainSources']=proofSources
            kernels.extend(['DomainLaw','RawBridge','RawDomain','Enrolled'])
            report['audit']=command([args.sdk/'lean','-DwarningAsError=true',HERE/'Audit.lean']).splitlines()
        report['kernel']=command([args.sdk/'leanchecker','-v',*kernels]).splitlines()
        if args.fresh:
            if args.choice!='block-map-cover':ap.error('--fresh requires block-map-cover')
            (src/'Checked.lean').write_text('import RawDomain\nimport Enrolled\n')
            command([args.sdk/'lean','-DwarningAsError=true','-o',lib/'Checked.olean','Checked.lean'])
            report['fresh']=command([args.sdk/'leanchecker','-v','--fresh','Checked']).splitlines()
    args.report.write_text(json.dumps(report,indent=2)+'\n')

if __name__=='__main__':
    run()
