"""Recheck the source-to-publication-or-logger law for the 599 FORCE caller."""
import argparse
import json
import hashlib
from pathlib import Path
import runpy
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent
base = runpy.run_path(str(here.parent / 'replay.py'))
fixture = runpy.run_path(str(here / 'fixture.py'))
aliases = {'ClassEarlier':'FinalEarlier','AllClassRoute':'FinalRoute','ClassDecision':'Choice',
           'ClassNormal':'Normal','ClassWitness':'WinnerCase'}


def sources(up,lo,root,revision,graph):
    base['research'](up,lo,root,revision,graph)
    for name,old in aliases.items():
        shutil.copyfile(up/(old+'.lean'),up/(name+'.lean'))
    subprocess.run(['patch','--quiet','-p0','-i',str(here/'class.patch')],cwd=up,check=True)
    shutil.copyfile(here/'LogCase.lean',up/'LogCase.lean')
    shutil.copyfile(here/'NoClassEffect.lean',up/'NoClassEffect.lean')
    shutil.copyfile(here/'ClassPublic.lean',up/'ClassPublic.lean')
    audit = up/'Audit.lean'
    template = audit.read_text()
    audit.write_text(template.replace('import WinnerCase','import ClassWitness\nimport NoClassEffect'))
    (up/'ClassAuditLog.lean').write_text(template.replace('WinnerCase','LogCase').replace(
        "unless moduleName == `Init || moduleName == `Lean || moduleName.toString.contains '.' do", "if moduleName == `LogCase then"))


def check(args,root,up,sdk,run):
    assert "standard axioms" in run(sdk/'lean','-DwarningAsError=true','ClassAuditLog.lean')
    if not args.controls: return
    src = root/'input'
    data = fixture['original']()
    for name,blob,expected in [
        ('plain',data,'2eb4e86de95774f70bdb31e3fad8082ad939427f12f6b8141cb6d8278948e150'),
        ('sampled',fixture['sampled'](data),'857050411ef99f5a234ae542ab0c4bcb9058cab27f525dae31f61f1bef0807ed')]:
        src.write_bytes(blob)
        out = root/name
        print(run(sdk/'lean','--run','ClassWitness.lean',src,'Z',out).strip())
        assert hashlib.sha256(out.read_bytes()).hexdigest()==expected
    def call(mode,dest):
        return run(sdk/'lean','--run','LogCase.lean',mode,src,'Z',dest)
    actual = root/'published'
    call('normal',actual)
    assert actual.read_bytes()==(root/'sampled').read_bytes()
    refused = root/'refused'
    try: call('reject',refused)
    except subprocess.CalledProcessError as e:
        assert e.returncode==1 and e.output.strip()=='flagFile returned class message rejected'
    else: raise AssertionError('class logging did not fail')
    assert not refused.exists()
    if args.installed:
        data=args.installed.read_bytes()
        assert hashlib.sha256(data).hexdigest()=='e7808cb1d5adf241cb251ac0cb0f3b4497f404880aca38338126d740e64d567f'
        geometry=runpy.run_path(str(base['parent']['publication']/'replay.py'))
        rows=json.loads((here/'results.json').read_text())
        for offset in ('40','43'):
            src.write_bytes(geometry['with_os'](geometry['zero_comment'](data),int(offset),1))
            assert hashlib.sha256(src.read_bytes()).hexdigest()==rows['fixture'][offset]
            out=root/offset
            message=run(sdk/'lean','--run','ClassWitness.lean',src,'$ORIGIN/../lib',out)
            record=rows['controls'][offset]
            assert message.strip()==record['message'] and hashlib.sha256(out.read_bytes()).hexdigest()==record['published']


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sdk',type=Path)
    parser.add_argument('--product',type=Path,required=True)
    parser.add_argument('--controls',action='store_true')
    parser.add_argument('--installed',type=Path,help='also run the two installed-derived libzstd cases with --controls')
    args=parser.parse_args()
    args.revision='599'
    base['verify'](args,here,sources,check)
