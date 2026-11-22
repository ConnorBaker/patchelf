from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import os
import subprocess

CASES={'class':(['proof'],[['NoClassEffect','ClassWitness'],['LogCase']]),
       'structural':(['struct','proof'],[['ChoiceValidity','NoClassEffect','ClassWitness'],['OriginalCase']]),
       'trailer':(['trailer','struct','proof'],[['ChoiceValidity']]),
       'stored':(['stored','proof'],[['FirstCandidate','StoredOriginal','ValidatedFirst','ValidityCases'],['ProfileCases']]),
       'inlineWire':(['inline','struct','stored','proof'],[['ChoiceValidity']]),
       'inlineEncoded':(['inline','struct','stored','proof'],[['EncodedValidity']])}

def verify(t,sdk,template):
    def check(item):
        mode,(layers,groups)=item
        roots=[t/d for d in layers]+[t/'lib']
        env=os.environ|{'LEAN_PATH':os.pathsep.join(map(str,roots)),'PATH':str(sdk)+':'+os.environ['PATH']}
        result={}
        for index,group in enumerate(groups):
            name=' '.join(group)
            log=subprocess.check_output([sdk/'leanchecker',*group],cwd=roots[0],env=env,text=True)
            assert log=='',(mode,group,log)
            code='import Lean\n'+''.join(f'import {m}\n' for m in group)+template[template.index('open Lean'):]
            filename=t/f'Audit_{mode}_{index}.lean'
            filename.write_text(code)
            output=subprocess.check_output([sdk/'lean','-DwarningAsError=true',filename],cwd=roots[0],env=env,text=True)
            assert 'standard axioms' in output
            result[name]=output.strip()
        return mode,result
    with ThreadPoolExecutor(max_workers=3) as pool:
        return dict(pool.map(check,CASES.items()))
