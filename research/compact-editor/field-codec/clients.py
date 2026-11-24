from pathlib import Path
import subprocess
import os

def clients(repo, rev, tree, mathpath, new, src):
    work = tree/'file-laws'
    work.mkdir(exist_ok=True)
    base = 'research/compact-editor/'
    repeat = base + 'resolution-note/repeat/'
    def get(path):
        return subprocess.check_output(['git','show',rev+':'+path],cwd=repo)
    for module in ['OneInput','Snapshot','Published']:
        (work/(module+'.lean')).write_bytes(get(repeat+module+'.lean'))
    if new:
        p = work/'OneInput.lean'
        p.write_text(''.join(line for line in p.read_text().splitlines(keepends=True) if 'Init.Data.Range.Lemmas' not in line and 'Range.forIn_eq_forIn_range' not in line))
    for patch in ['multi-input','clear-nodeflib','one-input']:
        subprocess.run(['patch','--batch','--fuzz=0','-s','Published.lean'],cwd=work,input=get(repeat+patch+'.patch'),check=True)
    (work/'FlagFile.lean').write_bytes(get(base+'package-options/FlagFile.lean'))
    (work/'ClearedWord.lean').write_bytes((src/'KeptWord.lean').read_bytes() if new else get(base+'clear-version/ClearedWord.lean'))
    env = dict(os.environ, LEAN_PATH=f"{work}:{tree}/.lake/build/lib/lean:{mathpath}")
    lengths = {}
    for module in ['OneInput','Snapshot','Published','FlagFile','ClearedWord']:
        command = ['lean','-DmaxHeartbeats=200000','-o',module+'.olean',module+'.lean']
        subprocess.run(command,cwd=work,env=env,check=True)
        lengths[module] = len((work/(module+'.lean')).read_text().splitlines())
    return lengths
