"""Compile source-selected placement callers on compatible SDKs; no generated binaries are inputs."""
import argparse, hashlib, json, os, pathlib, subprocess, tempfile
from pathlib import Path
parser=argparse.ArgumentParser()
parser.add_argument('--baseline-sdk',type=Path,required=True)
parser.add_argument('--candidate-sdk',type=Path,required=True)
parser.add_argument('--mathlib',type=Path,required=True)
parser.add_argument('--output',type=Path,required=True)
a=parser.parse_args()
here=Path(__file__).resolve().parent
repo=here.parents[2]
placement=repo/'research/dynamic-path-window'
sources={p.stem:p.read_text() for p in [placement/'backing/CongruentPlacement.lean',placement/'backing/AfterHeaderPage.lean',placement/'insertion/placement/AlignedBacking.lean',repo/'lean/Patchelf/Elf/Layout.lean',here/'Page.lean',here/'WPSuccess.lean']}
expected_hashes=json.loads((here/'probes.json').read_text())['baseline']['source_hashes']
for name,body in sources.items():
    if hashlib.sha256(body.encode()).hexdigest()!=expected_hashes[name]:
        raise RuntimeError(f'{name} source differs from the audited input')
assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=a.mathlib,text=True).strip()=='25af27fb7047bced697eba2c9c7932584be12c21'
def run(args,cwd,env):
    p=subprocess.run(args,cwd=cwd,env=env,capture_output=True,text=True)
    if p.returncode or 'warning:' in p.stdout+p.stderr:
        raise RuntimeError(p.stdout+p.stderr)
    return p.stdout.strip()
def sha(s): return hashlib.sha256(s.encode()).hexdigest()
report={}
for name,sdk,expected,math in [('baseline',a.baseline_sdk,'b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a',False),
                              ('core',a.baseline_sdk,'b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a',False),
                              ('candidate',a.candidate_sdk,'0b77e12952ad39077d80d8bd6b66d601f225c321',False),
                              ('mathlib',a.baseline_sdk,'b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a',True)]:
    sdk=sdk.resolve()
    d=Path(tempfile.mkdtemp(prefix='patchelf-placement-review-'))
    env=dict(os.environ, PATH=str(sdk/'bin')+':'+os.environ['PATH'],LEAN_PATH=str(d))
    version=run([sdk/'bin/lean','--version'],d,env)
    assert expected in version
    cmds=[sdk/'bin/lake','env',sdk/'bin/lean'] if math else [sdk/'bin/lean']
    cwd=a.mathlib if math else d
    if math:
        run([sdk/'bin/lake','build','Mathlib.Data.Nat.ModEq'],cwd,env)
    local=dict(sources)
    if math or name=='core':
        s=local['CongruentPlacement']
        if math:
            s=s.replace('import Init.Data.Nat.Div.Lemmas','import Mathlib.Data.Nat.ModEq')
        cut=s.index(' := by\n',s.index('theorem least'))+len(' := by\n')
        local['CongruentPlacement']=s[:cut]+(here/('least-proof.txt' if math else 'least-core-proof.txt')).read_text()+s[s.index('\nend CongruentPlacement',cut):]
    for mod,body in local.items():
        p=d/(mod+'.lean')
        p.write_text(body)
        run([*cmds,'-DmaxHeartbeats=200000','-R',str(d),'-o',str(d/(mod+'.olean')),str(p)],cwd,env)
    audit=d/'Audit.lean'
    audit.write_text('import CongruentPlacement\nimport AfterHeaderPage\nimport AlignedBacking\nimport Page\nimport Lean\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  logInfo m!"MODULES {env.header.moduleNames.size}"\n#print axioms CongruentPlacement.least\n#print axioms CongruentPlacement.afterHeaderPage_least\n#print axioms ElfDenotation.AlignedBacking.placement\n#print axioms pageStarts\nexample : CongruentPlacement.nextCongruent 10 7 16 > 10 := by decide\n')
    msg=run([*cmds,'-DmaxHeartbeats=200000','-R',str(d),str(audit)],cwd,env)
    wp=d/'WpAudit.lean'
    wp.write_text('import WPSuccess\n#print axioms Std.WP.Triple.post_of_ok\n')
    msg+='\n'+run([*cmds,'-DmaxHeartbeats=200000','-R',str(d),str(wp)],cwd,env)
    import re
    axioms={s.strip() for m in re.findall(r'depends on axioms: \[([^\]]*)\]',msg) for s in m.split(',')}
    assert axioms<={'propext','Quot.sound','Classical.choice'} and 'MODULES ' in msg
    report[name]={'version':version,'source_hashes':{k:sha(s) for k,s in local.items()},
        'placement_lines':len(local['CongruentPlacement'].splitlines()),'proof_and_import_audit':msg}
a.output.write_text(json.dumps(report,indent=2)+'\n')
