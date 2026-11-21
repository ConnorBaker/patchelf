"""Replay the pinned normal FORCE comparison and inspect the two exported zstd objects."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

PARENT = Path(__file__).resolve().parent.parent
OLD = '24c5d45c323c4708c37ae4f0d29211352d25c00e5406c436d95a7b0a8ee3e768'
UPSTREAM = '48efde6a0b19fe6d6f371f770f2a67323b5c656fdb0cc93ea1217b3903ab4261'
ZSTD = 'e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load_values(file, mode):
    code = """
import ctypes, json, os, sys
library=ctypes.CDLL(sys.argv[1], mode=getattr(os,sys.argv[2])|os.RTLD_LOCAL)
values={n:ctypes.c_int.in_dll(library,n).value for n in ('g_debuglevel','g_ZSTD_threading_useless_symbol')}
values['version']=library.ZSTD_versionNumber()
print(json.dumps(values))
"""
    proc=subprocess.run(['/usr/bin/python3','-I','-S','-c',code,str(file),mode],env={'LC_ALL':'C'},text=True,capture_output=True)
    return {'exit':proc.returncode,'objects':json.loads(proc.stdout) if proc.returncode==0 else None,'stderr':proc.stderr.strip()}

def main(coverage,editor,ref,expected,output):
    sys.dont_write_bytecode=True
    assert sha(editor)==expected and sha(ref)==UPSTREAM
    spec=importlib.util.spec_from_file_location("installed_coverage",coverage/"check.py")
    m=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    old=json.loads((coverage/'results.json').read_text())
    assert old['native']==OLD and m.selected_sha==OLD
    m.selected_sha=expected
    current=m.main(editor,ref)
    assert len(current['files'])==len(old['files'])==42
    # The corpus contains distinct installed paths; some identical files could have the same hash.
    before={r['path']:r for r in old['files']}
    changes=[]; identical=0; old_success=0; current_success=0
    for r in current['files']:
        b=before[r['path']]
        assert {k:v for k,v in b.items() if k!='commands'}=={k:v for k,v in r.items() if k!='commands'}
        assert b['commands']['upstream']==r['commands']['upstream']
        original=b['commands']['027b']; candidate=r['commands'].pop('027b')
        r['commands']['candidate']=candidate
        old_success+=original['exit']==0
        current_success+=candidate['exit']==0
        if original['exit']==0 and candidate['exit']==0 and original['sha']==candidate['sha']:
            identical+=1
        if candidate!=original:
            changes.append({'path':r['path'],'input':r['sha'],'prior':original,'candidate':candidate})
    current['ssl']['candidate']=current['ssl'].pop('027b')
    current['ssl']['candidate_withdrawn']=current['ssl'].pop('027b_withdrawn')
    for key in ['before','upstream','upstream_withdrawn']:
        assert current['ssl'][key]==old['ssl'][key]
    with tempfile.TemporaryDirectory() as temp:
        src=Path(next(r['path'] for r in current['files'] if r['sha']==ZSTD))
        objects={}
        for label,tool in [('source',None),('candidate',editor),('upstream',ref)]:
            file=src
            if tool is not None:
                file=Path(temp)/(label+'.so');file.write_bytes(b'sentinel')
                p=subprocess.run([tool,'--force-rpath','--set-rpath',current['request'],'--output',file,src],capture_output=True)
                if p.returncode:
                    assert file.read_bytes()==b'sentinel'
                    objects[label]={'exit':p.returncode,'stderr':p.stderr.decode().strip()};continue
            objects[label]={'sha':sha(file),'now':load_values(file,'RTLD_NOW'),'lazy':load_values(file,'RTLD_LAZY')}
        current['zstd']=objects
    current['comparison']={'baseline':OLD,'previous_successes':old_success,'candidate_successes':current_success,
                           'byte_identical_previous_successes':identical,'changed':changes}
    output.write_text(json.dumps(current,sort_keys=True,indent=2)+'\n')
    print(json.dumps(current['comparison'],indent=2))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('editor',type=Path);p.add_argument('reference',type=Path)
    p.add_argument('expected_sha');p.add_argument('output',type=Path)
    p.add_argument('--coverage',type=Path,default=PARENT)
    a=p.parse_args()
    main(a.coverage.resolve(),a.editor.resolve(),a.reference.resolve(),a.expected_sha,a.output.resolve())
