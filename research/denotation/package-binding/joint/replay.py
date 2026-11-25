"""Observe joint field/spelling offers with mandatory and default pathname retirement."""
import contextlib
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess as sp
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import compare
import native
from metadata import client
from retirement import experiment, lost_offer


def check(work, scanner):
    lld = work / 'lld'
    lld.mkdir()
    versioned = HERE.parent / 'versioned-call.py'
    with contextlib.redirect_stdout(sys.stderr):
        runpy.run_path(str(versioned))['check'](lld)
    env = {'PATH': str(compare.SDK) + ':' + os.defpath, 'LEAN_PATH': str(lld)}
    fixed = HERE.parent / 'fixed'
    for src in (fixed / 'FixedSpelling.lean', HERE / 'JointSpelling.lean'):
        shutil.copyfile(src, lld / src.name)
        sp.run(['lean','-DwarningAsError=true','-o',src.with_suffix('.olean').name,src.name],
               cwd=lld,env=env,check=True,stdout=sys.stderr)
    sp.run(['leanchecker','--fresh','JointSpelling'],cwd=lld,env=env,check=True,stdout=sys.stderr)
    for mandatory in [False,True]:
        readback = (fixed / 'Readback.lean').read_text().replace('import FixedSpelling','import JointSpelling')
        (work / f'Probe{mandatory}.lean').write_text(readback.replace('FixedSpelling.derive src old newName path',
            'JointSpelling.derive src old newName path '+str(mandatory).lower())+'\n#print axioms JointSpelling.select_spec\n')

    def invoke(src,dst,old,new,path,slots=(),ok=True,policy='both'):
        if not slots and ok:
            slots = [client(src,watched=s)['slot'] for s in ('api','left','right')]
        for mandatory in ([False,True] if policy=='both' else [policy=='hard']):
            file = dst.with_suffix('.hard.so') if mandatory and policy=='both' else dst
            proc = sp.run(['lean','-DwarningAsError=true','--run',work/f'Probe{mandatory}.lean',src,file,old,new,path,*map(str,slots)],
                          env=env,text=True,capture_output=True)
            if ok:
                assert proc.returncode == 0 and file.exists(), (proc.stdout,proc.stderr)
                if mandatory and policy=='both':
                    assert file.read_bytes()==dst.read_bytes()
            else:
                assert proc.returncode and not file.exists(), (proc.stdout,proc.stderr)
        return proc.stderr.strip()

    new = 'librevision.so'
    moved = work / 'relocated'
    shutil.copytree(lld / 'moved/prefix/new',moved/'new')
    cases = {}
    for v,expected in [('V1',35),('V2',88)]:
        src,dst = lld/'source'/(v+'.so'),moved/(v+'.so')
        slots = [client(src,watched=name)['slot'] for name in ('api','left','right')]
        invoke(src,dst,'libversions.so',new,'$ORIGIN/new',slots)
        got = sp.check_output([sys.executable,'-B',versioned,'--inspect',dst,moved/'new'/new,*map(str,slots)],
                              env={'PATH':os.defpath},text=True).strip()
        assert list(map(int,got.split())) == [66660 if v=='V1' else 66668,66676,66684,expected,3]
        cases[v] = dict(original=native.sha(src),joint=native.sha(dst),bytes=dst.stat().st_size,slots=slots,effects=got)
    for mode in ['version','fixed']:
        src = native.GEN['build'](work,mode)
        root = moved/mode
        (root/'lib').mkdir(parents=True)
        shutil.copyfile(src.parent/'libanswer.so',root/'lib/libanswer.so')
        dst = root/'client.so'
        message = invoke(src,dst,'libold.so','libanswer.so','$ORIGIN/lib',[131072],mode=='version')
        if mode=='fixed':
            assert 'no compatible' in message
            cases[mode] = dict(original=native.sha(src),refusal=message)
            continue
        expected = root/'selected.so'
        sp.run([native.EDITOR,'--replace-needed','libold.so','libanswer.so','--set-rpath','$ORIGIN/lib',
                '--output',expected,src],check=True)
        assert expected.read_bytes()==dst.read_bytes()
        actual = json.loads(sp.check_output([sys.executable,'-B',HERE.parent/'native.py','--child',dst,'','',
                                             native.reloc_offset(src)],env={'PATH':os.defpath},text=True))
        assert Path(actual.pop('provider')).samefile(root/'lib/libanswer.so')
        assert actual['call']==53 and actual['retained']==[1]*4
        _, rows, *_ = native.GEN['decode'](dst)
        cases[mode] = dict(original=native.sha(src),joint=native.sha(dst),bytes=dst.stat().st_size,
                           indices={k:v[0] for k,v in rows.items()},effects=actual,selected_equal=True)
    return dict(source=native.sha(HERE/'JointSpelling.lean'),fixed=native.sha(fixed/'FixedSpelling.lean'),
                same_bytes_for_both_retirement_policies=cases,hash_scans=experiment(work,invoke,scanner),
                future=lost_offer(work,invoke))


if __name__ == '__main__':
    os.environ['PATH'] = '/nix/store/6i3iq0f0rmqjv0pav50hb17y2k4bjbsc-lld-22.1.8/bin:'+os.environ['PATH']
    with tempfile.TemporaryDirectory(prefix='patchelf-joint-spelling-') as scratch:
        print(json.dumps(check(Path(scratch),Path(sys.argv[1]).resolve()),indent=2))
