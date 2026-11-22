"""Check compiler bindings, declarations, and original-to-file witnesses of the package editor."""
import argparse
import gzip
import json
import os
from pathlib import Path
import runpy
import shutil
import struct
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOTS = ('Patchelf.Main', 'SourceFile', 'CachePublication', 'SpellingFileSource')
REPLAY = runpy.run_path(str(HERE.parent / 'source-proof/replay.py'))
CONTROL = runpy.run_path(str(HERE.parent / 'overlap.py'))
BASE = CONTROL['PARENT']


def manifest(sdk, stage, product, env):
    graph = REPLAY['capture'](sdk,stage,stage,product,env,roots=ROOTS)
    groups = {'command': ROOTS[:1], 'command_and_previous_files': ROOTS[:3],
              'command_and_spelling_file': (ROOTS[0],ROOTS[3]), 'all': ROOTS}
    return dict(counts={k: REPLAY['GRAPH']['counts'](graph, rs) for k,rs in groups.items()}, modules=graph)


def literal(sdk, stage, env):
    source = stage/'LiteralSpelling.lean'
    shutil.copyfile(HERE/source.name,source)
    subprocess.run([sdk/'lean','-j1','-DwarningAsError=true','-o','LiteralSpelling.olean',source.name],
                   cwd=stage,env=env,check=True)
    paths = subprocess.check_output([sdk/'lean','--deps',source.name],cwd=stage,env=env,text=True).splitlines()
    actual = dict(source=BASE['digest'](source.read_bytes()), olean=BASE['digest'](source.with_suffix('.olean').read_bytes()),
                  lines=len(source.read_bytes().splitlines()),
                  imports=[Path(v).stem for v in paths if Path(v).is_relative_to(stage)])
    assert actual == json.loads((HERE/'literal-binding.json').read_text()), 'literal theorem binding differs'


def files(sdk, env, receipts):
    repo = Path(subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
    with TemporaryDirectory(prefix='registered-spelling-certificates-') as tmp:
        root = Path(tmp)
        BASE['fixtures'](repo,root)
        strict = (root/'strict').read_bytes()
        single = bytearray(strict)
        struct.pack_into('<Q',single,CONTROL['RUNPATH'],0)
        (root/'one').write_bytes(single)
        for label,mode in [('strict','both'),('one','one'),('one','repeated')]:
            src = root/label
            dst = root/(label+'.out')
            before = src.read_bytes()
            BASE['loader'](src)
            dst.write_bytes(b'unchanged')
            result = subprocess.check_output([sdk/'lean','-DwarningAsError=true','--run',HERE/'FileCase.lean',
                                              mode,src,dst],env=env,text=True)
            assert result.strip()=='certified 70912 -> 70912'
            actual = dst.read_bytes()
            assert src.read_bytes()==before
            BASE['loader'](dst)
            print(mode, BASE['digest'](before), BASE['digest'](actual), flush=True)
            assert dict(source=BASE['digest'](before),published=BASE['digest'](actual))==receipts[label]
        source = root/'strict'
        sentinel = root/'sentinel'
        sentinel.write_bytes(b'unchanged')
        runner = HERE.parents[3]/'FileRun.lean'
        command = [sdk/'lean','-DwarningAsError=true','--run',runner,'25:47','25:50','--',
                   *CONTROL['REPLACEMENTS'],'--output']
        for dest, src, why in [(sentinel,root/'absent','no such file or directory'),(root,source,'is a directory')]:
            failed = subprocess.run([*command,dest,src],env=env,capture_output=True,text=True)
            assert failed.returncode == 1 and not failed.stdout and why in failed.stderr
        assert sentinel.read_bytes() == b'unchanged' and source.read_bytes() == strict
        tools = root/'tools'
        tools.mkdir()
        chmod = tools/'chmod'
        chmod.write_text('#!/bin/sh\necho permission-failure >&2\nexit 23\n')
        chmod.chmod(0o755)
        published = root/'new-output'
        failed = subprocess.run([*command,published,source],env=dict(env,PATH=f"{tools}:{env['PATH']}"),
                                capture_output=True,text=True)
        assert failed.returncode == 1 and not failed.stdout and 'permission-failure' in failed.stderr
        assert BASE['digest'](published.read_bytes()) == receipts['strict']['published']
        assert source.read_bytes() == strict
        print('two pre-write failures and a post-write chmod failure returned 1',flush=True)


def previous(sdk, product, env):
    cache = HERE.parents[2]
    original = cache.parent / 'source-proof/ordered-choices'
    with TemporaryDirectory(prefix='registered-stored-certificates-') as tmp:
        root = Path(tmp)
        repo = Path(subprocess.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
        BASE['fixtures'](repo,root)
        editor = product / '.lake/build/bin/patchelf'
        subprocess.run([editor,'--build-resolution-cache','--output',root/'late',root/'watch'],cwd=root,check=True)
        (root/'early').write_bytes(BASE['CACHE']['permute']((root/'late').read_bytes()))
        native = runpy.run_path(str(cache / 'roster-boundary.py'))
        for src, target in [('late','high'),('early','high-early')]:
            (root / target).write_bytes(native['high_owner'](root / src))
        cached = json.loads((cache / 'selective-roster/cases.json').read_text())
        for name, receipt in cached.items():
            script = cache / ('selective-roster/SingleCase.lean' if name.startswith('high') else 'source-proof/RegisteredCase.lean')
            src, dst = root / name, root / (name+'.out')
            result = subprocess.check_output([sdk/'lean','-DwarningAsError=true','--run',script,src,dst],env=env,text=True)
            assert result.strip() == receipt['message']
            assert BASE['digest'](src.read_bytes()) == receipt['source'] and BASE['digest'](dst.read_bytes()) == receipt['output']
            BASE['loader'](dst)
        watch = (root/'watch').read_bytes()
        bound = bytearray(watch)
        table, = struct.unpack_from('<Q',bound,40)
        struct.pack_into('<Q',bound,table+5*64+32,469)
        bound[4096+468] = 0
        (root/'watch469').write_bytes(bound)
        named = runpy.run_path(str(cache.parent/'named-bound.py'))
        (root/'separate457').write_bytes(named['separated'](watch,457))
        uncached = json.loads((original/'cases.json').read_text())['actual_file_actions']
        count = 0
        for name, receipt in uncached.items():
            if not receipt['result'].startswith('certified and published '):
                continue
            fixture, ids = name.split('-')
            index = receipt['result'].split()[3]
            src, dst = root / fixture, root / (name+'.out')
            result = subprocess.check_output([sdk/'lean','-DwarningAsError=true','--run',original/'OrderedCase.lean',
                                              src,dst,index,*ids.split(',')],env=env,text=True)
            assert result.strip() == receipt['result']
            assert BASE['digest'](src.read_bytes()) == receipt['source'] and BASE['digest'](dst.read_bytes()) == receipt['output']
            BASE['loader'](dst)
            count += 1
        assert count == 8 and len(cached) == 4
        print('8 prior stored and 4 cache-erasing original-to-file certificates matched',flush=True)


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for arg in ('sdk','product','stage'):
        p.add_argument(arg,type=Path)
    p.add_argument('--record-bindings',action='store_true')
    a=p.parse_args()
    sdk,product,stage=(t.resolve() for t in (a.sdk,a.product,a.stage))
    env=dict(os.environ,LEAN_PATH=str(stage),PATH=f"{sdk}:{os.environ['PATH']}")
    record=manifest(sdk,stage,product,env)
    canonical=json.dumps(record,sort_keys=True,separators=(',',':')).encode()
    path=HERE/'bindings.json.gz'
    if a.record_bindings:
        path.write_bytes(gzip.compress(canonical,mtime=0))
    else:
        assert canonical==gzip.decompress(path.read_bytes()),'compiler source, facet, or import mismatch'
    print(record['counts'],flush=True)
    literal(sdk,stage,env)
    files(sdk,env,json.loads((HERE/'files.json').read_text()))
    previous(sdk,product,env)
    shutil.copyfile(HERE/'Audit.lean',stage/'JointSpellingAudit.lean')
    output=subprocess.check_output([sdk/'lean','-j1','-DwarningAsError=true','-o','JointSpellingAudit.olean',
                                    'JointSpellingAudit.lean'],cwd=stage,env=env,text=True)
    assert output==(HERE/'audit.log').read_text(), 'declaration audit changed'
    subprocess.run([sdk/'leanchecker','--fresh','JointSpellingAudit'],cwd=stage,env=env,check=True)
