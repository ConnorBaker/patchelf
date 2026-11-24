"""Recheck the old-to-new exact public constructors on a bound release."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess as sp
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
STAGE=HERE.parent.parent
FACTOR=STAGE.parent/'forced-stage/factoring'
BASE=runpy.run_path(str(STAGE/'replay.py'))
AUTH=BASE['AUTH']


def check(editor, release, assembly):
    selected=json.loads((AUTH/(release+'.json')).read_bytes())
    observed=runpy.run_path(str(AUTH/'direct_release.py'))['measurements'](editor,selected['distribution'])
    assert all(observed[k]==selected[k] for k in observed)
    paths=[editor/'.lake/build/lib/lean',editor/'proofs/.lake/build/lib/lean',
           editor/'proofs/.lake/packages/batteries/.lake/build/lib/lean']
    with TemporaryDirectory(prefix='resident-coverage-') as tmp:
        work=Path(tmp)
        candidate=work/'candidate';candidate.mkdir()
        for m in BASE['MODULES']:
            shutil.copyfile(STAGE/(m+'.lean'),candidate/(m+'.lean'))
        shutil.copyfile(editor/'proofs/SourceFile.lean',candidate/'SourceFile.lean')
        extra=[]
        if assembly=='ticket':
            all_hunks=re.split(r'(?=^--- )',(FACTOR/'ticket.patch').read_text(),flags=re.M)
            names={m+'.lean' for m in [*BASE['MODULES'],'SourceFile','FileRealization']}
            patch=''.join(f for f in all_hunks if any(s in names for s in re.findall(r'^\+\+\+ b/(\S+)',f,re.M)))
            extra=['FileRealization']
        else:
            patch=(HERE.parent/'shared.patch').read_text()
        sp.run(['patch','-s','--fuzz=0','-p1'],cwd=candidate,input=patch,text=True,check=True)
        if assembly == 'ticket':
            expected = {
                'SourceFile':'842ee6faf2ad76bba4d7d1a1b9e23790cf0c3ffac61e637c4b4fabcd31bf98b9',
                'WheelDirectory':'908fcee470a91651e18aadc894cecb58c98e82584c75eb0bf6da06960782ce54',
                'WheelOperands':'30d80432c5970eebfa973e59b6b77d639d492e20e09fb92a1233337be581a8ac',
                'WheelStage':'02410c36ec854a650c4a5dad7af380379cb8166952f6c8fdd8bc203cff8bbe37',
            }
            for m, digest in expected.items():
                assert hashlib.sha256((candidate/(m+'.lean')).read_bytes()).hexdigest()==digest, m
        for m in [*extra,*BASE['MODULES']]:
            shutil.copyfile(candidate/(m+'.lean'),work/(m+'.lean'))
        successor=(candidate/'SourceFile.lean').read_text()
        prior=(editor/'proofs/SourceFile.lean').read_text()
        def segment(s,start,end):
            return s[s.index(start):s.index(end)].strip()
        assert segment(successor,'def prediction','/-- Returns the two')==segment(prior,'def prediction','/-- Returns the two')
        assert segment(successor,'def args','deriving instance')==segment(prior,'def args','deriving instance')
        names=(editor/'proofs/ResidentNames.lean').read_text()
        assert segment(successor,'def winner','def prediction')==segment(names,'def winner','theorem finish')
        # Keep the actual release's SourceFile in the environment. Give the
        # successor body a different namespace so its result can be compared.
        copied='import PublicInclusion\nopen Editor Header Dynamic Acquisition FileReading Resident\nnamespace SharedComparison\n'
        copied+=successor[successor.index('def certifiedWrites'):].replace('end Resident','end SharedComparison')
        (work/'Compared.lean').write_text(copied)
        scope=[('GeometryInclusion',HERE.parent),('VersionInclusion',HERE.parent),('OperandInclusion',HERE.parent),
               ('TraceResources',FACTOR/'domain'),('OldGeometry',FACTOR/'domain'),('OriginalSuccess',FACTOR/'domain'),
               ('ElectionInclusion',HERE),('TicketInclusion',HERE),('PublicInclusion',HERE),('Covered',HERE)]
        for name,folder in scope:
            shutil.copyfile(folder/(name+'.lean'),work/(name+'.lean'))
        modules=[*extra,*BASE['MODULES'],*(name for name,_ in scope[:-1]),'Compared','Covered']
        env={**os.environ,'LEAN_PATH':':'.join(map(str,[work,*paths]))}
        for m in modules:
            sp.run(['lean','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],cwd=work,env=env,check=True)
        sp.run(['leanchecker','--fresh','Covered'],cwd=work,env=env,check=True)
        print(json.dumps({'commit':selected['commit'],'native':selected['editor_sha256'],'assembly':assembly,
                          'proposed':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(candidate.glob('*.lean'))},
                          'comparison_lines':sum(len((work/(m+'.lean')).read_bytes().splitlines()) for m,_ in scope),
                          'compared_wrapper_lines':len(copied.splitlines())},indent=2))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('editor',type=Path);p.add_argument('--release',default='direct-first-add')
    p.add_argument('--assembly',choices=['ticket','shared-resident'],default='ticket')
    a=p.parse_args();check(a.editor.resolve(),a.release,a.assembly)
