"""Recheck the actual 92d bare RUNPATH public decision and the matched FORCE proof."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
OLD = HERE.parent/'public-force'
NORMAL = '7287c130ca8e8ab5e591395faa98242dffb566893d881432fec750123dfb0982'
COMPACT = 'Recovery Earlier Boundary ParsedAt Argv SplitBody Cache Ordinary SplitChoice NativeSetDash MainEntry OneFile'.split()
FORCE = 'PublicationProjection DataRoles DataClass ClassEarlier AllClassRoute'.split()
FLAGS = ['-DwarningAsError=true','-DmaxHeartbeats=200000']
ROOTS = {'file':['Boundary'], 'command+file':['Argv'], 'ordinary':['SplitChoice'],
         'public+ordinary':['Argv','SplitChoice'], 'force':['AllClassRoute'],
         'joint':['AllClassRoute','Argv','SplitChoice'], 'setupToFile':['OneFile'], 'setupToFile+ordinary':['OneFile','SplitChoice'], 'main':['MainEntry'], 'main+ordinary':['MainEntry','SplitChoice'], 'shipping+joint':['MainEntry','AllClassRoute','SplitChoice']}
sys.dont_write_bytecode = True

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def data(path):
    return json.loads(gzip.decompress(path.read_bytes()))

def cost(graph, roots):
    done = set()
    todo = list(roots)
    while todo:
        n = todo.pop()
        if n not in done:
            done.add(n)
            todo.extend(graph[n]['direct'])
    return {'modules':len(done),'physical':sum(graph[n]['physical'] for n in done),
            'edges':sum(len(set(graph[n]['direct'])) for n in done),
            'facets':sum(len(graph[n]['facets']) for n in done)}

def command(sdk, stage, lib, *args, code=0):
    env = {**os.environ,'PATH':str(sdk)+os.pathsep+os.environ['PATH'],
           'LEAN_PATH':os.pathsep.join(map(str,[stage,lib]))}
    ran = subprocess.run(args, cwd=stage, env=env, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT)
    if ran.returncode != code:
        raise RuntimeError(f"{args} yielded {ran.returncode}, expected {code}\n{ran.stdout}")
    return ran.stdout

def record(sdk, stage, lib, n):
    path = stage/(n+'.lean')
    deps = command(sdk,stage,lib,sdk/'lean','--deps',path)
    direct = []
    for f in map(Path,deps.splitlines()):
        for base in (stage,lib):
            if f.is_relative_to(base):
                direct.append('.'.join(f.relative_to(base).with_suffix('').parts))
                break
    return {'sourceSHA':sha(path),'physical':len(path.read_bytes().splitlines()),'direct':sorted(set(direct)),
            'facets':{s:sha(path.with_suffix(s)) for s in ('.olean','.olean.private','.olean.server','.ir') if path.with_suffix(s).is_file()},
            'publicOleanBytes':path.with_suffix('.olean').stat().st_size}

def bind(sdk, stage, lib, n):
    command(sdk,stage,lib,sdk/'lean',*FLAGS,'-o',n+'.olean',n+'.lean')
    return record(sdk,stage,lib,n)

def controls(sdk,stage,lib):
    rs = json.loads((HERE/'controls.json').read_bytes())
    with tarfile.open(HERE.parent.parent/'fixtures.tar.gz') as source:
        base = source.extractfile('base').read()
    for i,(k,r) in enumerate(rs.items()):
        src,dest = stage/f'input-{i}.elf',stage/f'output-{i}.elf'
        b = bytearray(base)
        b[0xf0+24+4] = 17
        struct.pack_into('<HQQ',b,0xf0+24+6,8,0x400210,r['width'])
        src.write_bytes(b)
        assert sha(src)==r['sourceSHA'], k
        stdout = command(sdk,stage,lib,sdk/'lean',*FLAGS,'--run',HERE/'Routes.lean',src,r['raw'],dest,code=r.get('exitCode',0))
        assert stdout == r['stdout'] and sha(src)==r['sourceSHA'], k
        assert {p.name.removeprefix(dest.name) or 'published':{'bytes':p.stat().st_size,'sha':sha(p)}
                for p in stage.glob(dest.name+'*')}==r['stages'],k
        if 'qualification' in r:
            assert command(sdk,stage,lib,sdk/'lean',*FLAGS,'--run',HERE/'Facts.lean',src,r['raw'])==r['qualification'], k

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sdk',type=Path,help='Lean bin directory')
    parser.add_argument('normal',type=Path,help='flat normal product source and facet directory')
    parser.add_argument('ledger',type=Path)
    parser.add_argument('--compare',action='store_true',help='recompile both FORCE variants and the direct unforced kernel')
    parser.add_argument('--controls',action='store_true')
    a = parser.parse_args()
    sdk,lib = a.sdk.resolve(),a.normal.resolve()
    assert sha(a.ledger)==NORMAL
    normal = data(a.ledger)
    assert sha(sdk/'lean')==normal['sdk']['lean']
    graph = normal['modules'].copy()
    for n,r in graph.items():
        file = lib/Path(*n.split('.'))
        for ext,h in {'.lean':r['sourceSHA'],**r['facets']}.items():
            assert sha(file.with_suffix(ext))==h, (n,ext)
    known = json.loads((HERE/'proof.json').read_text())
    with tempfile.TemporaryDirectory(prefix='patchelf-unforced-public-') as tmp:
        root = Path(tmp)
        stage = root/'compact'
        stage.mkdir()
        for n in COMPACT:
            shutil.copyfile(HERE/(n+'.lean'),stage/(n+'.lean'))
            graph[n] = bind(sdk,stage,lib,n)
            assert graph[n]==known['compact'][n],n
        command(sdk,stage,lib,sdk/'leanchecker','OneFile','SplitChoice')
        assert command(sdk,stage,lib,sdk/'lean',*FLAGS,HERE/'Audit.lean').strip()==known['audit']['compact']
        if a.controls:
            controls(sdk,stage,lib)
        if a.compare:
            restored = root/'sources'
            restored.mkdir()
            prior = runpy.run_path(str(OLD/'replay.py'))['prior']
            selected = data(OLD/'bindings.json.gz')['actual']
            prior['restore'](root,restored,'actual',{n:selected[n] for n in FORCE},normal['modules'],lib)
            forced = root/'forced'
            forced.mkdir()
            for n in FORCE:
                src = restored/(n+'.lean')
                assert sha(src)==selected[n]['sourceSHA'],n
                shutil.copyfile(src,forced/src.name)
                row = bind(sdk,forced,lib,n)
                assert row['facets']==selected[n]['facets'],n
            assert row['publicOleanBytes']==known['priorForceBytes']
            subprocess.run(['patch','--quiet','-p0','-i',HERE/'compact-force.patch'],cwd=forced,check=True)
            for n in FORCE:
                graph[n] = bind(sdk,forced,lib,n) if n=='AllClassRoute' else record(sdk,forced,lib,n)
                assert graph[n]==known['force'][n],n
            command(sdk,forced,lib,sdk/'leanchecker','AllClassRoute')
            assert command(sdk,forced,lib,sdk/'lean',*FLAGS,HERE/'ForceAudit.lean').strip()==known['audit']['force']
            direct = root/'direct'
            direct.mkdir()
            shutil.copyfile(HERE/'Recovery.lean',direct/'Recovery.lean')
            subprocess.run(['patch','--quiet','-p0','-i',HERE/'direct-recovery.patch'],cwd=direct,check=True)
            assert bind(sdk,direct,lib,'Recovery')==known['direct']
            command(sdk,direct,lib,sdk/'leanchecker','Recovery')
        for name,roots in ROOTS.items():
            if all(n in graph for n in roots):
                assert cost(graph,roots)==known['cost'][name],name
        print('Bound research modules, checked kernels and matched source costs verified.')
if __name__=='__main__':
    main()
