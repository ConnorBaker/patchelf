"""Replay the shared first-NUL qualifications from the verified grouped compiler tier."""
import argparse
import gzip
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PUB = HERE.parents[1] / 'publication'
VERIFY = runpy.run_path(str(PUB / 'verify.py'))
ROOTS = ('Patchelf.Main','SourceFile','CachePublication','SpellingFileSource','LiteralSpelling')
GROUPS = {'command':ROOTS[:1], 'both previous':ROOTS[:3], 'spelling':(ROOTS[0],ROOTS[3]),
          'all files':ROOTS[:4], 'all and literal':ROOTS}
SOURCES = ROOTS[1:] + ('SourceRequest',)
OLD_REQUEST = '1b9289337bd960facd68491691d9e550cd44a4198de6be40496684f6d2c41089'


def run(args, cwd, env):
    return sp.check_output(args, cwd=cwd, env=env, text=True)


def patch(file, work):
    sp.run(['patch','--batch','--fuzz=0','-sp1','-i',file],cwd=work,check=True)


def partial(sdk, work, env, word):
    fixture = VERIFY['BASE']
    repo = Path(sp.check_output(['git','-C',HERE,'rev-parse','--show-toplevel'],text=True).strip())
    with TemporaryDirectory(prefix='partial-dependency-read-') as temporary:
        f=Path(temporary)
        fixture['fixtures'](repo,f)
        source=(f/'strict').read_bytes()
        _,rows,labels=fixture['CACHE']['sections'](source)
        offset=rows[rows[labels.index(b'.dynamic')][6]][4]+456
        prefix=bytearray(source)
        prefix[offset:offset+4]=b'libo'
        (f/'prefix').write_bytes(prefix)
        controls=[('whole','strict','true true true'),('split','strict','false true true'),
                  ('partial','prefix','false true true'),('wrong','prefix','false false false')]
        if word:
            controls[1:3]=[(k,f,'true true true') for k,f,_ in controls[1:3]]
            controls += [('word','strict','false true true'),('word-wrong','strict','false false false')]
        result=[]
        for kind,filename,wanted in controls:
            input_file,output=f/filename,f/('out-'+kind)
            # The last occurrence of the repeated key supplies the requested replacement.
            flags=['--replace-needed','libother.so','discarded.so',*VERIFY['CONTROL']['REPLACEMENTS'],
                   '--output',output,input_file]
            verdict=run([sdk/'lean','-j1','-DwarningAsError=true','--run',work/'Partial.lean',kind,*flags],
                        work,env).strip()
            assert verdict==wanted,(kind,verdict,wanted)
            fixture['loader'](input_file)
            if kind != 'word-wrong':
                fixture['loader'](output)
            result.append(dict(kind=kind,source=fixture['digest'](input_file.read_bytes()),
                               result=fixture['digest'](output.read_bytes()),former=verdict.split()[0],
                               shared=verdict.split()[1],actual=verdict.split()[2]))
        assert len({x['result'] for x in result if x['actual']=='true'}) == 1
        return result


def check(sdk, product, parent, work, word):
    env=dict(os.environ,LEAN_PATH=str(work),PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    def compile(name):
        sp.run([sdk/'lean','-j1','-DwarningAsError=true','-o',name+'.olean',name+'.lean'],
               cwd=work,env=env,check=True)
    for f in parent.iterdir():
        stem=f.name.split('.')[0]
        if stem in SOURCES:
            if f.suffix=='.lean':
                shutil.copyfile(f,work/f.name)
        elif stem not in {'Former','FormerFile','Window','Inclusion','FileInclusion','Partial','Audit'}:
            (work/f.name).symlink_to(f)
    expected_native=json.loads((HERE.parent/'verification.json').read_text())['ordinary_native']
    assert VERIFY['BASE']['digest']((product/'.lake/build/bin/patchelf').read_bytes())==expected_native
    old=(parent/'SourceRequest.lean').read_text()
    assert VERIFY['BASE']['digest'](old.encode()) == OLD_REQUEST
    patch(HERE/'source.patch',work)
    former=(work/'SourceRequest.lean').read_text() if word else old
    if word:
        patch(HERE/'word/source.patch',work)
    for mod in ('SourceRequest','SourceFile','CachePublication','SpellingFileSource','LiteralSpelling'):
        compile(mod)
    # Co-import the former implementation in a separate namespace, sharing the exact effect type.
    (work/'Former.lean').write_text(former.replace('NeededReplacement.SourceRequest','NeededReplacement.FormerSourceRequest'))
    file=(parent/'SpellingFileSource.lean').read_text().split('def fromOriginal',1)[1]
    (work/'FormerFile.lean').write_text('import Former\nimport SpellingFileSource\nopen Patchelf Elf CLI ClassView '
      'StoredNeeded NeededReplacement EnrolledFile\nnamespace PrivateSpellingPublication\ndef formerFile'
      +file.replace('SourceRequest.qualify','FormerSourceRequest.qualify'))
    for m in ('Window','Inclusion','FileInclusion','Partial','Audit'):
        shutil.copyfile(HERE/(m+'.lean'),work/(m+'.lean'))
    if word:
        patch(HERE/'word/inclusion.patch',work)
    for m in ('Former','FormerFile','Window','Inclusion','FileInclusion','Audit'):
        compile(m)
    # Re-elaborate every changed client; the unchanged underlying product is the preverified parent.
    for m in ('SourceRequest','SpellingFileSource','LiteralSpelling','Window','Inclusion','FileInclusion'):
        sp.run([sdk/'leanchecker',m],cwd=work,env=env,check=True)
    ref=VERIFY['REPLAY']
    graph=ref['capture'](sdk,work,work,product,env,roots=ROOTS)
    before=ref['capture'](sdk,parent,parent,product,dict(env,LEAN_PATH=str(parent)),roots=ROOTS)
    baseline=json.load(gzip.open(PUB/'bindings.json.gz'))['modules']
    changed=json.load(gzip.open(HERE.parent/'bindings-delta.json.gz'))['changed']
    facets=json.loads((HERE.parent/'lake-facets.json').read_text())
    assert set(before)==set(baseline)|{'LiteralSpelling'}
    for mod,old_record in baseline.items():
        expected=changed.get(mod,old_record)
        assert before[mod]['imports']==old_record['imports'],mod
        assert all(before[mod][field]==expected[field] for field in ('source','lines')),mod
        assert before[mod]['facets']==facets.get(mod,expected['facets']),mod
    literal=json.loads((PUB/'literal-binding.json').read_text())
    obs=before['LiteralSpelling']
    assert all(obs[field]==literal[field] for field in ('source','lines','imports'))
    assert obs['facets']=={'.olean':literal['olean']}
    delta={k:[before.get(k),graph.get(k)] for k in sorted(before.keys()|graph.keys()) if before.get(k)!=graph.get(k)}
    where=HERE/'word' if word else HERE
    assert delta==json.loads(gzip.decompress((where/'bindings.json.gz').read_bytes()))
    counts={k:{'before':ref['GRAPH']['counts'](before,x),'after':ref['GRAPH']['counts'](graph,x)}
            for k,x in GROUPS.items()}
    assert counts==json.loads((where/'cost.json').read_text())
    audit_roots=('Patchelf.Main','Audit')
    audit_graph=ref['capture'](sdk,work,work,product,env,roots=audit_roots)
    assert ref['GRAPH']['counts'](audit_graph,audit_roots)==json.loads((where/'comparison-cost.json').read_text())
    assert partial(sdk,work,env,word)==json.loads((where/'partial.json').read_text())
    VERIFY['files'](sdk,env,json.loads((PUB/'files.json').read_text()))
    VERIFY['previous'](sdk,product,env)
    print(counts)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ('sdk','product','parent'):
        parser.add_argument(arg,type=Path)
    parser.add_argument('--word',action='store_true',help='also use the sparse window for index words')
    a=parser.parse_args()
    with TemporaryDirectory(prefix='patchelf-first-nul-rebind-') as temp:
        check(a.sdk.resolve(),a.product.resolve(),a.parent.resolve(),Path(temp),a.word)
