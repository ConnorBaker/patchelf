"""Read each marked byte from the process mapping using the previous published observer."""
import concurrent.futures, json, os, re, subprocess, sys
from pathlib import Path
root,observer=map(lambda s:Path(s).resolve(),sys.argv[1:])
report=json.loads((root/'result.json').read_bytes())
offsets=[i for lo,hi in report['geometry']['gaps'] for i in range(lo,hi)]
def read(case,pos):
    f=root/('marked' if case=='source' else case+'/nix')
    env=dict(os.environ)
    for k in ['LD_LIBRARY_PATH','LD_AUDIT','NIX_PATH','NIX_REMOTE','NIX_CONFIG']: env.pop(k,None)
    env.update(HOME=str(f.parent),LD_PRELOAD=str(observer),ELF_OBSERVED_FILE_OFFSET=str(pos),
               NIX_USER_CONF_FILES='/dev/null',NIX_CONF_DIR=str(f.parent/'no-config'))
    proc=subprocess.run([f,'--extra-experimental-features','nix-command','--offline','--store','dummy://','store','info','--json'],
                        env=env,check=True,capture_output=True)
    matches=re.findall(rb'main-loaded-byte=(\d+)\n',proc.stderr)
    assert len(matches)==1 and json.loads(proc.stdout)=={'trusted':True,'url':'dummy://'}
    value=int(matches[0])
    assert value==f.read_bytes()[pos]
    return value
with concurrent.futures.ThreadPoolExecutor(4) as ex:
    result={c:[f.result() for f in [ex.submit(read,c,x) for x in offsets]] for c in ['source','9e','d18']}
assert result['source']==result['d18'] and all(result['d18']) and not any(result['9e'])
(root/'process.json').write_text(json.dumps(dict(offsets=offsets,values=result),indent=2)+'\n')
