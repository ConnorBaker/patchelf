"""Check public reader and elected-write equality on the two release graphs."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
SHIPPING=HERE.parents[1]/'shipping-query'
SPAN=HERE.parents[2]/'version-sites/success-permits'
REPO=next(p for p in HERE.parents if (p/'editor/proofs').is_dir())

def invoke(cmd,**kw):return subprocess.run(cmd,check=True,**kw)
def digest(p):return sha256(p.read_bytes()).hexdigest()
def note(source,name):
    pattern=r'^private (?:abbrev|def) '+name+r'(?=\s|\().*?(?=\n\n|\Z)'
    return re.search(pattern,source,re.M|re.S).group().strip()
def lean(w,paths,mods,kernel):
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[w,*paths])))
    for n in mods:invoke(['lean','-DwarningAsError=true','-DmaxHeartbeats=1500000','-o',n+'.olean',n+'.lean'],cwd=w,env=env)
    invoke(['leanchecker','--fresh',kernel],cwd=w,env=env)

def check(work,old,ed,batteries):
    basis=json.loads((SHIPPING/'release.json').read_text())
    a7=json.loads((SHIPPING/'release-a7.json').read_text())
    for n,expected in {**basis['sources'],**a7['sources']}.items():
        assert digest(old/(n.replace('.','/')+'.lean'))==expected,n
    direct=json.loads((HERE.parent/'release.json').read_text())
    assert digest(ed/'.lake/build/bin/patchelf')==direct['editor_sha256']
    lib=batteries/'.lake/build/lib/lean'
    source=work/'source';source.mkdir()
    for n in ['PermitAlgebra','SpanChain','SpanLayout','Admission']:
        s=(SPAN/(n+'.lean')).read_text().replace('Header Versions','Header VersionSurface')
        s=s.replace(' Versions.',' VersionSurface.').replace('(Versions.','(VersionSurface.').replace('LegacyVersions.','Versions.')
        (source/(n+'.lean')).write_text(s)
    for n in ['Matched','FileMeaning']:shutil.copy2(HERE/(n+'.lean'),source)
    lean(source,[old,lib],['PermitAlgebra','SpanChain','SpanLayout','Admission','Matched','FileMeaning'],'FileMeaning')
    target=work/'target';target.mkdir()
    projection=(old/'Projection.lean').read_text().split('private instance : LawfulMonad Query')[0]
    (target/'DirectGeometry.lean').write_text(projection+'theorem directGeometry : factored = geometryQuery := rfl\nend NeededGeometry\n')
    shutil.copy2(HERE/'DirectNames.lean',target)
    actual=(HERE/'DirectNames.lean').read_text()
    for name in ['versionAt','whole','withImage','withRefs','namesWith','planWith']:
        template=(HERE/('Matched.lean' if name in ['versionAt','whole'] else 'FileMeaning.lean')).read_text()
        assert note(template,name)==note(actual,name),name
    lean(target,[ed/'proofs/.lake/build/lib/lean',ed/'.lake/build/lib/lean',lib],['DirectGeometry','DirectNames'],'DirectNames')

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--shipping-proof',type=Path,help='Optional retained A7 shipping-query proof directory')
    ap.add_argument('--direct-editor',type=Path,help='Optional retained candidate editor and its built proof library')
    ap.add_argument('--batteries',type=Path,default=REPO/'editor/proofs/.lake/packages/batteries')
    a=ap.parse_args()
    with TemporaryDirectory(prefix='patchelf-version-agreement-') as tmp:
        w=Path(tmp)
        if a.shipping_proof:old=a.shipping_proof.resolve()
        else:
            oldBase=w/'shipping';oldBase.mkdir()
            runpy.run_path(str(SHIPPING/'replay.py'))['replay'](oldBase,None,a.batteries.resolve(),'a7',False)
            old=oldBase/'proof'
        if a.direct_editor:ed=a.direct_editor.resolve()
        else:
            data=invoke(['git','-C',REPO,'archive','a7b8573cc','editor'],capture_output=True).stdout
            invoke(['tar','-x'],cwd=w,input=data)
            invoke(['git','apply',HERE.parent/'direct.patch'],cwd=w)
            ed=w/'editor'
            invoke(['lake','build','Editor','patchelf'],cwd=ed)
            invoke([ed/'proofs/check'],cwd=ed)
        check(w,old,ed,a.batteries.resolve())
