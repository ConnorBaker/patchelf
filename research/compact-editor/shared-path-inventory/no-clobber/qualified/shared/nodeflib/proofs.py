"""Authenticate the alternative's source, then run the unchanged 19 registered roots, including the strengthened public FLAGS_1 file action."""
import hashlib, importlib.util, subprocess, sys
from pathlib import Path
from tempfile import TemporaryDirectory,TemporaryFile
q=Path(__file__).resolve().parent
r=q.parents[6]; registry=r/'research/compact-editor/resolution-note/repeat/replay.py'
spec=importlib.util.spec_from_file_location('registry',registry);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
def source(lib,work,release):
    e=lib.parents[3]
    assert release['commit'].startswith('49fcd39bf') and release['sdk'] in subprocess.check_output(['lean','--version'],text=True)
    m.checked(q/'candidate.patch','3066c7c19291a6feb75d2199b01d576552f326c258e882a42df924859ea60bd3')
    m.checked(e/'.lake/build/bin/patchelf','7191196aa27d03d6558fcc61a92210c07d164ac556e6dd1fb9421fe26c1d33f1')
    with TemporaryDirectory() as tmp,TemporaryFile() as archive:
        dest=Path(tmp)
        subprocess.run(['git','archive','d03d62d7daaddbe697813b2c4518053aec2361f2','editor'],cwd=r,stdout=archive,check=True)
        archive.seek(0);subprocess.run(['tar','xf','-'],cwd=dest,stdin=archive,check=True)
        subprocess.run(['git','apply',q/'candidate.patch'],cwd=dest,check=True)
        for name in release['sources']: assert (e/name).read_bytes()==(dest/'editor'/name).read_bytes()
    for name in release['interfaces']:
        release['interfaces'][name]=hashlib.sha256((lib/name).read_bytes()).hexdigest()
    release['proof_interfaces'].clear()
    m.checked(q/'public.patch','06e8eb5b336ccf6d1a68b71c5e9d2202a1080bb615f54a0e7af91aec6a4e97e2')
    release['final_client_patches']=[*release['final_client_patches'],q/'public.patch']
    release['proof_sources']['FlagFile']='fd108a23423e64b50f85c58b3d3815d541d2154062bf0ce150427f073d3dbea4'
    release['proof_lines']['FlagFile']=54
    return lib
def old_uses(work,env,lib):
    original=work/'previous.lean'
    original.write_bytes((work/'FlagFile.lean').read_bytes())
    subprocess.run(['patch','--batch','-R','--fuzz=0','-s',original,q/'public.patch'],check=True)
    old=m.checked(original,'e2fc861c88d2c46e93e129ecbf14a92ba40d95c6501b3ef2aa03733bb8951008').decode()
    lines=['import FlagFile','open Editor CommandLaw','open private debugLine from Main']
    for name,params in [('noDefaultLib_mode','file plain q head read'),('noDefaultLib_existing','file plain q head quiet read saved')]:
        t=old.split('theorem CommandLaw.'+name+' ',1)[1].split(' := by',1)[0]
        for keep in (False,True):
            statement=t.replace('["--no-default-lib",file]','["--no-clobber-old-sections","--no-default-lib",file]') if keep else t
            lines += ['example '+statement+' := CommandLaw.'+name+' '+params+(' true' if keep else '')]
    (work/'PublicCalls.lean').write_text('\n'.join(lines)+'\n')
    subprocess.run(['lean','-DwarningAsError=true','PublicCalls.lean'],cwd=work,env=env,check=True)
    print('Both original public theorem statements compile with their original applications and with the flagged argv.')

m.current_library=source
sys.argv+=['--release','retained-soname-file-proofs','--kernel']
m.main(old_uses)
