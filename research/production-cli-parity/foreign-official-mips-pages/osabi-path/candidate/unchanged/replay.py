"""Bind the historical and current IO schedulers on their respective, verified products."""
import hashlib, json, os, shutil, subprocess, sys, tempfile
from pathlib import Path

here=Path(__file__).resolve().parent
sdk,prior,current=map(lambda s:Path(s).resolve(),sys.argv[1:])
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def historical():
    s=subprocess.check_output(['git','-C',here,'show','67ebc86f31a8fe78895b09354db19e3339d66e39:lean/Patchelf/CLI/Flags.lean'],text=True)
    def decl(n):
        a=s.index('def '+n+' (')
        return s[a:s.index('def ',a+5)]
    return ('import Patchelf.CLI.Flags\nopen Patchelf Patchelf.Elf\nnamespace Patchelf.CLI\n'
            'set_option maxHeartbeats 1000000\nset_option maxRecDepth 8192\n'+
            decl('classActions').replace('def classActions ','def baselineActions ',1).rstrip()+'\n'+
            decl('flagFile').replace('def flagFile ','def baselineFile ',1).replace('classActions a input','baselineActions a input')+
            '\nend Patchelf.CLI\n')
records=json.loads((here/'checked.json').read_text())
assert 'f72c35b3f637c8c6571d353742168ab66cc22c00' in subprocess.check_output([sdk/'bin/lean','--version'],text=True)
for stage,proof in [(prior,'Historical'),(current,'Preserved')]:
    with tempfile.TemporaryDirectory(prefix='osabi-scheduler-') as tmp:
        d=Path(tmp);env=dict(os.environ,PATH=str(sdk/'bin')+':'+os.environ['PATH'],LEAN_PATH=str(d)+':'+str(stage))
        assert sha(stage/'Patchelf/CLI/Flags.olean')==records[proof]['productFlags']
        if proof=='Preserved':assert sha(stage/'Header.olean')==records[proof]['header']
        (d/'Prior.lean').write_text(historical())
        shutil.copyfile(here/'Matchers.lean',d/'Matchers.lean')
        shutil.copyfile(here/(proof+'.lean'),d/(proof+'.lean'))
        for n in ['Matchers','Prior',proof]:
            assert sha(d/(n+'.lean'))==records[proof]['modules'][n]['source']
            subprocess.run(['lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'],cwd=d,env=env,check=True)
            assert sha(d/(n+'.olean'))==records[proof]['modules'][n]['facet']
        subprocess.run(['leanchecker',proof],cwd=d,env=env,check=True)
        (d/'Axioms.lean').write_text('import '+proof+'\n'+'\n'.join('#print axioms Patchelf.CLI.'+n for n in records[proof]['axioms'])+'\n')
        out=subprocess.check_output(['lean','Axioms.lean'],cwd=d,env=env,text=True)
        assert out==records[proof]['axiomOutput']
        print(out,end='')
