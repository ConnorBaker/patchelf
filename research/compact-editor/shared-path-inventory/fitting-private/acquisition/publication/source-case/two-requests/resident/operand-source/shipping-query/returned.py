"""Check the direct witnessed assignment API against the original qualifier and native command."""
import os
from pathlib import Path
import runpy
import shutil
import subprocess
from tempfile import TemporaryDirectory

here=Path(__file__).resolve().parent
base=here.parent
def check(root, binary, env):
    with TemporaryDirectory(prefix='patchelf-certified-writes-') as tmp:
        w=Path(tmp)
        env=dict(env,LEAN_PATH=str(w)+os.pathsep+env['LEAN_PATH'])
        def run(args):subprocess.run(args,cwd=w,env=env,check=True)
        before=(root/'SourceFile.lean').read_text()
        (w/'SourceFile.lean').write_text(before)
        run(['patch','--fuzz=0','-p0','-i',base/'return-writes.patch'])
        # Keep the literal former result and qualifier only in this comparison client.
        imports=before[before.index('open Editor'):before.index('namespace Resident')]
        prop=before[before.index('def Result '):before.index('private def test ')].replace('def Result ','private def LegacyResult ')
        prior=before[before.index('def sourceFile '):before.index('end Resident')].replace(
            'def sourceFile ','private def priorQualifier ').replace('PLift (Result','PLift (LegacyResult')
        (w/'Compare.lean').write_text('import SourceFile\n'+imports+'open private objectsAfter test from SourceFile\nnamespace Resident\n'
            +prop+prior+'''
example (src : ByteArray) (old new : String) : LegacyResult src old new = Result src old new := rfl
theorem old_eq_returned (src : ByteArray) (old new : String) :
    priorQualifier src old new = sourceFile src old new := by
  unfold priorQualifier sourceFile certifiedWrites
  simp only [bind, pure, Option.map_bind, Function.comp_def, Option.map_some]
  rfl
#print axioms old_eq_returned
end Resident
''')
        for name in ['SourceFile','Compare']:
            run(['lean','-DwarningAsError=true','-DmaxHeartbeats=1500000','-o',name+'.olean',name+'.lean'])
        run(['leanchecker','--fresh','Compare'])
        kit=runpy.run_path(str(base.parent/'independent.py'))
        for tag,src in kit['prepare'](w):
            out=w/(tag+'.out')
            shutil.copyfile(src,out)
            run([binary,'--replace-needed',kit['original_name'],kit['requested'],out])
        env['PKG_LAW_INPUTS']=str(w)
        run(['lean','-DwarningAsError=true',base/'Return.lean'])
        print('Returned API net lines',len((w/'SourceFile.lean').read_bytes().splitlines())-len(before.splitlines()),
              'separate materialized agreement client',len((w/'Compare.lean').read_bytes().splitlines()))
