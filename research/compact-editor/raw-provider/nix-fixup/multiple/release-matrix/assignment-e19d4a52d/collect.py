"""Verify the original package allowlists and seal completed outputs of their existing Automake runner."""
import base64
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import sys

here=Path(__file__).resolve().parent
previous=here.parent/'name-ae6211e82'
roles=('candidate','previous','reference')
groups=('fixed','additional','placement','notes','zsh')
def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    with gzip.open(path,'rt') as f:return json.load(f)

def store(path,obj):
    path.write_bytes(gzip.compress(json.dumps(obj,sort_keys=True,separators=(',',':')).encode(),mtime=0))

def manifest(path):
    rows={}
    with tarfile.open(path) as archive:
        for member in archive.getmembers():
            if member.isfile():
                content=archive.extractfile(member).read()
                rows[member.name]={'bytes':len(content),'mode':oct(member.mode),'sha256':hashlib.sha256(content).hexdigest()}
            elif member.issym():
                rows[member.name]={'mode':oct(member.mode),'target':member.linkname}
    return rows

def main(w,dest):
    dest.mkdir(exist_ok=True)
    baseline=load(previous/'stock.json.gz')
    assert digest(previous/'stock.json.gz')=='1cf8764b300607290f54d1056ddcf5e2d2adb60fa263dea924a7f366652bfb88'
    fixed={k:v for k,v in baseline['fixed_verdicts_by_script']['candidate'].items() if v!='UNVERIFIED'}
    expected_zsh=baseline['stock']['profiles']['zsh']['candidate']['tests']
    allowlists=json.loads((w/'profiles.json').read_text())
    results={};raw={};seen={}
    natives={'candidate':digest(w/'candidate'),'previous':digest(w/'selected'),'reference':digest(w/'reference')}
    assert natives['previous']==baseline['native']['candidate']
    assert natives['candidate']==digest(w/'product/editor/.lake/build/bin/patchelf')=='37f2143c2b71129c28c8e50921b9bcf5c097dbc4bd416bae5e3acda31d527b3a'
    for g in groups:
        results[g]={};raw[g]={}
        assert digest(w/'scripts'/g/'ordinary.py')==baseline['stock']['runner']['sha256']
        if g in ('fixed','zsh'):
            assert digest(w/'scripts'/g/'ordinary-scripts.txt')==baseline['stock']['ordinary_list']['sha256']
        else:
            assert allowlists[g]==baseline[{'notes':'legacy_note_packages','additional':'additional_packaging','placement':'placement'}[g]]['allowlist']
        for role in roles:
            reported=json.loads((w/f'ordinary-{g}-{role}.json').read_text())
            assert reported['native']==natives[role] and reported['make_exit']==0 and reported['restored_source_blobs']==105
            assert set(reported['tests'])==set(allowlists[g])
            expected=expected_zsh if g=='zsh' else {k:fixed[k] for k in allowlists[g]}
            assert reported['tests']==expected
            logs=load(w/f'ordinary-{g}-{role}.raw.json.gz')
            assert set(logs)=={'make.check.stdout',*(s+ext for s in allowlists[g] for ext in ('.log','.trs'))}
            assert hashlib.sha256(base64.b64decode(logs['make.check.stdout'])).hexdigest()==reported['automake_stdout_sha256']
            results[g][role]=reported;raw[g][role]=logs
            if g=='placement':
                txt=base64.b64decode(logs['property-rewrite.sh.log']).decode(errors='replace')
                reported['property_summary']=next(s for s in txt.splitlines() if 'done: 25 passed' in s)
            if g!='zsh':
                seen.setdefault(role,{}).update(reported['tests'])
    assert all(c==fixed for c in seen.values()) and len(fixed)==62
    inputs=manifest(w/'qa/pristine.tar');old=load(previous/'fixtures.json.gz')
    native_zsh=w/'zsh/bin/zsh';zpty=next((w/'zsh/lib').rglob('zpty.so'))
    assert digest(w/'zsh.tar.xz')==baseline['stock']['zsh_source_archive']
    assert digest(zpty)==baseline['stock']['zpty_module']
    assert digest(w/'fixtures.mk')==baseline['stock']['fixture_makefile_sha256']
    with (w/'notes.json').open('w') as fp:
        observations={}
        for case in allowlists['notes']:
            stem=case.removesuffix('.sh')
            src=w/'stock-notes/tests'/stem
            out=w/'stock-notes/tests/scratch'/stem/stem
            lines=subprocess.check_output(['readelf','-lW',out],text=True)
            assert re.search(r'Requesting program interpreter: ld-linux-x86-64\.so\.2\]',lines)
            observations[case]={'original':digest(src),'emitted':digest(out),'emitted_interp':'ld-linux-x86-64.so.2'}
        json.dump(observations,fp)
    inputs_file='fixtures.json.gz';rawfile='script-logs.json.gz';sourcefile='editor-files.json.gz'
    store(dest/inputs_file,inputs);store(dest/rawfile,raw)
    source=json.loads((w/'source.json').read_text())
    assert source['commit']=='e19d4a52d6578db1f74769b39f1a588e74f22c8a'
    store(dest/sourcefile,source['files'])
    stock=dict(candidate=source['commit'],editor_tree=source['editor_tree'],checked_editor_files=len(source['files']),
        base='30327376fe9e0b6a1747dc46091a00b7f33ec884',shared_patch=digest(w/'shared.patch'),
        previous=baseline['source_commit'],upstream=baseline['upstream'],native=natives,prior_scope=digest(previous/'stock.json.gz'),
        raw_artifacts={k:digest(dest/k) for k in [inputs_file,rawfile,sourcefile]},host=os.uname().machine,
        fixture_tar_sha256=digest(w/'qa/pristine.tar'),fixture_members=len(inputs),prior_fixture_members=len(old),
        exact_prior_fixture_records=sum(old.get(k)==v for k,v in inputs.items()),fixture_makefile=digest(w/'fixtures.mk'),
        zsh={'source':digest(w/'zsh.tar.xz'),'native':digest(native_zsh),'zpty':digest(zpty),'ncurses':digest(next(w.glob('libncurses-dev_*.deb')))},
        runner=baseline['stock']['runner'],ordinary_list=baseline['stock']['ordinary_list'],allowed=allowlists,
        property_seed=2085591,property_iterations=25,results=results,actual_script_observations=sum(len(v) for v in allowlists.values())*3,
        fixed_distinct_per_binary=dict(Counter(fixed.values())),real_zsh_per_binary=dict(Counter(expected_zsh.values())),
        fixed_automake_occurrences={'PASS':60,'SKIP':3,'UNVERIFIED':12},candidate_final_note_readback=observations)
    assert stock['actual_script_observations']==330
    store(dest/'stock.json.gz',stock)

if __name__=='__main__':
    main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
