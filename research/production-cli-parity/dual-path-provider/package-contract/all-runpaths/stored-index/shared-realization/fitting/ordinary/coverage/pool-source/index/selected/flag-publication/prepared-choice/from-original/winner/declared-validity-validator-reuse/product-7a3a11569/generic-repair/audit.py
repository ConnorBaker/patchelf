"""Kernel check the actual caller modules and inspect their declarations."""
from pathlib import Path
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor

def audit(stage, sdk, kernel, out):
    template = (Path(__file__).resolve().parents[3]/'Audit.lean').read_text()
    body = template[template.index('open Lean'):]
    before = 'unless moduleName == `Init || moduleName == `Lean || moduleName.toString.contains \'.\' do'
    after = "if !moduleName.toString.contains '.' && moduleName != `Init && moduleName != `Lean || [`Patchelf.CLI.PathOccurrences, `Patchelf.Elf.PathVersionPlacement].contains moduleName then"
    assert before in body
    body = body.replace(before, after)
    env = os.environ | {'LEAN_PATH':str(kernel)+':'+str(stage), 'PATH':str(sdk)+':'+os.environ['PATH']}
    def check(names):
        modules=names.split()
        local=kernel if names=='Compatibility' else stage
        runenv=env | {'LEAN_PATH':str(local)+':'+str(stage)}
        subprocess.run([sdk/'leanchecker',*modules],cwd=local,env=runenv,check=True)
        f=out/('Audit'+modules[-1].split('.')[-1]+'.lean')
        f.write_text('import Lean\n'+''.join('import '+n+'\n' for n in modules)+body)
        return subprocess.check_output([sdk/'lean','-DwarningAsError=true','-DmaxHeartbeats=200000',f],cwd=local,env=runenv,text=True).strip()
    groups=['ChoiceValidity NoClassEffect ClassWitness', 'OriginalCase', 'LogCase', 'Compatibility', 'Patchelf.Main']
    with ThreadPoolExecutor(max_workers=3) as pool:
        return dict(zip(groups,pool.map(check,groups)))
