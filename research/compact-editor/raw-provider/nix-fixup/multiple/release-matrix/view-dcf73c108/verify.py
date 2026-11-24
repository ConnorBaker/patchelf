"""Bind the same stock profiles to both clean editor archives and compare each raw verdict."""
import base64
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

here=Path(__file__).resolve().parent
prior=here.parent/'assignment-e19d4a52d'
sys.path.insert(0,str(prior))
from collect import digest, load, manifest, store

repo=Path(subprocess.check_output(['git','-C',here,'rev-parse','--show-toplevel'],text=True).strip())
candidate='dcf73c108dd5898487b04e2fc040123352aae904'
def git(*args):return subprocess.check_output(['git','-C',repo,*args])
def archives(w,old):
    result={}
    for role,commit,src,binary in [('candidate',candidate,'product','candidate'),('previous',old['candidate'],'earlier','selected')]:
        files={}
        for s in git('ls-tree','-rz',commit,'editor').split(b'\0')[:-1]:
            meta,raw=s.split(b'\t',1)
            path=raw.decode();f=w/src/path;data=f.read_bytes()
            assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest().encode()==meta.split()[2]
            assert bool(f.stat().st_mode & 0o111)==(meta.split()[0]==b'100755')
            files[path]=digest(f)
        assert digest(w/src/'editor/.lake/build/bin/patchelf')==digest(w/binary)
        result[role]={'commit':commit,'editor_tree':git('rev-parse',commit+':editor').decode().strip(),'files':files}
    return result

def main(w,out):
    assert digest(prior/'stock.json.gz')=='671a3776a237f93322cddbeb7ed687b943a4897f511047bfa76d5bf655dcfb1a'
    old=load(prior/'stock.json.gz');previous_raw=load(prior/'script-logs.json.gz')
    native={k:digest(w/v) for k,v in [('candidate','candidate'),('previous','selected'),('reference','reference')]}
    assert native['candidate']=='291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa'
    assert native['previous']==old['native']['candidate']
    reports={};raw={};number=0
    for g,names in old['allowed'].items():
        reports[g]={};raw[g]={}
        assert digest(w/'scripts'/g/'ordinary.py')==old['runner']['sha256']
        assert (w/'scripts'/g/'ordinary-scripts.txt').read_text().splitlines()==names
        for role,oldrole in [('candidate','candidate'),('previous','candidate'),('reference','reference')]:
            rep=json.loads((w/f'ordinary-{g}-{role}.json').read_text())
            assert rep['native']==native[role] and rep['make_exit']==0 and rep['restored_source_blobs']==105
            logs=load(w/f'ordinary-{g}-{role}.raw.json.gz')
            assert set(rep['tests'])==set(names) and rep['tests']==old['results'][g][oldrole]['tests']
            assert rep['ordered_verdicts']==old['results'][g][oldrole]['ordered_verdicts']
            assert set(logs)=={'make.check.stdout',*(n+t for n in names for t in ('.log','.trs'))}
            assert hashlib.sha256(base64.b64decode(logs['make.check.stdout'])).hexdigest()==rep['automake_stdout_sha256']
            for name,v in rep['tests'].items():
                stream=base64.b64decode(logs[name+'.trs'])
                assert re.search(rb'^:test-result: '+v.encode()+rb'$',stream,re.M)
                assert stream==base64.b64decode(previous_raw[g][oldrole][name+'.trs'])
                number+=1
            if g=='placement':
                text=base64.b64decode(logs['property-rewrite.sh.log']).decode()
                rep['property_summary']=next(l for l in text.splitlines() if 'done: 25 passed' in l)
            reports[g][role]=rep;raw[g][role]=logs
    assert number==330
    fixture=manifest(w/'qa/pristine.tar');old_fixture=load(prior/'fixtures.json.gz')
    attested=archives(w,old)
    files={'script-logs.json.gz':raw,'fixtures.json.gz':fixture,'editor-files.json.gz':attested}
    for n,data in files.items():store(out/n,data)
    zsh={'source':digest(w/'zsh.tar.xz'),'native':digest(w/'zsh/bin/zsh'),'zpty':digest(next((w/'zsh/lib').rglob('zpty.so'))),
         'ncurses':digest(next(w.glob('libncurses-dev_*.deb')))}
    assert all(zsh[k]==old['zsh'][k] for k in ('source','zpty','ncurses'))
    assert digest(w/'fixtures.mk')==old['fixture_makefile']
    receipt={k:old[k] for k in ['allowed','runner','ordinary_list','property_seed','property_iterations','fixed_distinct_per_binary',
                                'real_zsh_per_binary','fixed_automake_occurrences','fixture_makefile','upstream','host']}
    receipt.update(candidate=candidate,previous=old['candidate'],candidate_editor_tree=attested['candidate']['editor_tree'],
        editor_inputs={k:len(x['files']) for k,x in attested.items()},native=native,prior_matrix_sha256=digest(prior/'stock.json.gz'),
        results=reports,zsh=zsh,actual_script_observations=number,identical_raw_trs_to_preceding=number,
        fixture_tar=digest(w/'qa/pristine.tar'),fixture_members=len(fixture),
        prior_identical_fixture_records=sum(old_fixture.get(k)==v for k,v in fixture.items()),
        raw_artifacts={n:digest(out/n) for n in files})
    store(out/'stock.json.gz',receipt)
if __name__=='__main__':main(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve())
