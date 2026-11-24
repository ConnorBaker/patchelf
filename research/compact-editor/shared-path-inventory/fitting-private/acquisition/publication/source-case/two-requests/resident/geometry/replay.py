"""Compile the source-only geometry implication and its unchanged-editor comparator."""
import argparse
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tempfile
sys.dont_write_bytecode = True
from packages import run as packages

HERE = Path(__file__).resolve().parent
REPO = next(p for p in HERE.parents if (p/'editor/proofs').is_dir())
RELEASE = REPO/'research/compact-editor/resolution-note/repeat'
PIN = '4d139b33c6c0ae8bd543bc525159c6a215110969'
def original_reader(root, candidate):
    def cut(start, end):
        return candidate[candidate.index('private def '+start+' '):candidate.index('private def '+end+' ')].rstrip()
    parts = cut('locatedRows','rowsAt')+'\n\n'+cut('geometryOwners','image')
    parts = parts.replace('private def','def').replace('def geometryQuery ', 'def factored ')
    # Expose existing private projections at another module boundary.
    parts = parts.replace('⟨tag,value,area.pos+(2*i+1)*f.width⟩','Row.mk tag value (area.pos+(2*i+1)*f.width)')
    parts = parts.replace('⟨ss,ps,[header,pht,sht],st,load,dyn,ptr,len,active,.empty⟩',
                          'Image.mk ss ps [header,pht,sht] st load dyn ptr len active .empty')
    parts = parts.replace('ptr.value','(Row.value ptr)').replace('len.value','(Row.value len)').replace('(·.tag == ','(fun r => Row.tag r == ')
    exposes = 'Image Image.mk Row Row.mk Row.tag Row.value unique backing programFor effectiveRead sourcePages require geometryQuery rowsAt'
    (root/'Projection.lean').write_text(f'import Support\nopen Editor Editor.Header Editor.Dynamic Acquisition\nopen private {exposes} from Editor.Dynamic\nnamespace NeededGeometry\n'+parts+'\n\n'+(HERE/'query-law.inc').read_text())
    def edit(name, pairs):
        path = root/(name+'.lean'); text = path.read_text()
        for before, after in pairs:
            assert before in text, before
            text = text.replace(before, after)
        path.write_text(text)
    edit('Geometry',[('import Support','import Projection'),('geometryLoad geometryOwners geometryQuery','geometryQuery'),
                     ('simp only [geometryQuery,readingBind','rw [sameQuery]\n  simp only [factored,readingBind')])
    edit('Rows',[('import Support','import Projection'),('Row.operand locatedRows rowsAt','Row.operand rowsAt')])
    edit('Map',[('open private locatedRows Row','open private Row')])
    edit('Changed',[('geometryOwners geometryLoad geometryQuery','geometryQuery')])
    edit('Original',[('geometryLoad geometryOwners image','image')])

def replay(w, editor, unchanged, kernel):
    manifest = json.loads((RELEASE/'direct-editable-names.json').read_text())
    tools = runpy.run_path(str(RELEASE/'direct_release.py'))
    assert manifest['sdk'] == sp.check_output(['lean','--version'],text=True).strip()
    seen = tools['measurements'](editor, manifest['distribution'])
    for key in ['product_interfaces','tools']:
        assert seen['bindings'][key] == manifest['bindings'][key], key
    assert seen['editor_sha256'] == manifest['editor_sha256']
    def get(ref,path):
        return sp.check_output(['git','show',f'{ref}:editor/{path}'],cwd=REPO)
    for lib in [editor/'.lake/build/lib/lean',
                editor/'proofs/.lake/packages/batteries/.lake/build/lib/lean']:
        shutil.copytree(lib,w,dirs_exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(w))
    def run(argv):sp.run(argv,cwd=w,env=env,check=True)
    def compile(name):run(['lean','-DmaxHeartbeats=1500000','-DwarningAsError=true','-o',name+'.olean',name+'.lean'])
    for f in HERE.glob('*.lean'):shutil.copyfile(f,w/f.name)
    for name,patch in [('Dynamic','reader'),('DynamicPrefixProof','word')]:
        path = 'Editor/'+name+'.lean'; original=get(PIN,path)
        assert original == get(manifest['distribution'],path)
        (w/path).write_bytes(original)
        run(['patch','--batch','--fuzz=0','-p0','-i',HERE/(patch+'.patch')])
        if unchanged and name=='Dynamic':
            original_reader(w,(w/path).read_text())
            (w/path).write_bytes(original)
        else:compile('Editor/'+name)
    # Re-elaborate every shipped proof leaf from the actual pinned distribution.
    paths = sp.check_output(['git','ls-tree','-rz','--name-only',manifest['distribution'],'editor/proofs'],cwd=REPO).split(b'\0')
    proof = {Path(os.fsdecode(p)).stem for p in paths if p.endswith(b'.lean')}
    for n in proof:(w/(n+'.lean')).write_bytes(get(manifest['distribution'],'proofs/'+n+'.lean'))
    done=set()
    def build(n):
        if n in done:return
        for line in (w/(n+'.lean')).read_text().splitlines():
            if line.startswith('import '):
                for dep in line.split()[1:]:
                    if dep in proof:build(dep)
        compile(n)
        done.add(n)
    for n in sorted(proof):build(n)
    for name in ['Support']+(['Projection'] if unchanged else [])+['Geometry','Rows','Map','Changed','Original']:compile(name)
    (w/'Joint.lean').write_text('import Audit\nimport Changed\nimport Map\nimport Original\n#print axioms NeededGeometry.images\n#print axioms NeededGeometry.Window.mapNeeded\n')
    compile('Joint')
    if kernel:run(['leanchecker','--fresh','Joint'])
    packages(w/'package',editor/'.lake/build/bin/patchelf',lambda fs:run(['lean','--run','ReadOriginal.lean',*fs]))
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--editor',type=Path,default=REPO/'editor');p.add_argument('--unchanged',action='store_true')
    p.add_argument('--kernel',action='store_true');a=p.parse_args()
    with tempfile.TemporaryDirectory(prefix='needed-geometry-') as d:replay(Path(d),a.editor.resolve(),a.unchanged,a.kernel)
