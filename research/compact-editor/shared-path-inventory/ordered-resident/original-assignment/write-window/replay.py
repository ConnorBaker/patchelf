"""Replay the source assignment on the write-window implementation, including one complete auditwheel repair."""
from pathlib import Path
import runpy, sys, tempfile
base = Path(__file__).resolve().parent
shared=runpy.run_path(str(base.parent/'replay.py'))
shared['original'].__globals__['base']='30327376fe9e0b6a1747dc46091a00b7f33ec884'
def package(w,proofs):
    shared['run'](sys.executable,'-B',base/'wheel.py',w,proofs)
def earlier(proofs):
    revision='36480baebbbb42b2301165f0f4eb608e97ab67bd'
    packet='research/compact-editor/shared-path-inventory/ordered-resident/shared-file/write-windows'
    run,out=shared['run'],shared['output']
    for name in ['ComparisonModel','Inclusion']:
        source=out('git','-C',shared['repo'],'show',revision+':'+packet+'/'+name+'.lean')
        if name=='ComparisonModel':
            source='import Scalar\n'+source
        else:
            source='import Admission\n'+source.replace('namespace Comparison','open private Wheel.oldWithNames from Admission\nnamespace Comparison',1)
            old='  unfold BeforeWheel.withNames Wheel.withNames'
            assert source.count(old)==1
            source=source.replace(old,'  rw [Wheel.withNames_eq]\n  unfold BeforeWheel.withNames Wheel.oldWithNames')
            source+='\n#print axioms Comparison.sourceInclusion\n#print axioms Comparison.namedInclusion\n'
        (proofs/(name+'.lean')).write_text(source)
        run('lake','env','lean','-DwarningAsError=true','-R','.','-o','.lake/build/lib/lean/'+name+'.olean',name+'.lean',cwd=proofs)
    run('lake','env','leanchecker','--fresh','Inclusion',cwd=proofs)
if __name__=='__main__':
  with tempfile.TemporaryDirectory(prefix='patchelf-shared-window-') as scratch:
    shared['compare'](Path(scratch),counts=(4142,7389,7650),growth=True,package=package,extra_kernel=earlier)
