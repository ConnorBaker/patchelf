"""Coinstall both public proof consumers before counting the shared parse equation."""
from pathlib import Path
import json
import os
import subprocess
from measure import graph,size

def compare(t,sdk):
    result={}
    for label,layers in [('shared',['struct','stored','proof']),('inline',['inline','struct','stored','proof'])]:
        name='compare-'+label;up=t/name;up.mkdir(exist_ok=True)
        src=up/'Both.lean';src.write_text('import ChoiceValidity\nimport EncodedValidity\n')
        roots=[name,*layers]
        paths=os.pathsep.join(str(t/k) for k in [*roots,'lib'])
        env=os.environ|{'LEAN_PATH':paths,'PATH':str(sdk)+':'+os.environ['PATH']}
        for cmd in [[sdk/'lean','-DwarningAsError=true','-o','Both.olean','Both.lean'],[sdk/'leanchecker','Both']]:
            subprocess.run(cmd,cwd=up,env=env,check=True,capture_output=True)
        g=graph(t,sdk,roots,['Both'],{})
        result[label]=size(g,['Both'])
    return result
