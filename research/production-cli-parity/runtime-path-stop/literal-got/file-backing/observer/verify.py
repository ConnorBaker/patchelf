"""Read existing ELF fixtures in fresh loader processes; write only the observation receipt."""
import argparse
import hashlib
import json
import os
import platform
import subprocess
import sys
from pathlib import Path

def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--originals', type=Path, required=True)
    p.add_argument('--targets', type=Path)
    p.add_argument('--receipt', type=Path, required=True)
    p.add_argument('--editor', type=Path, action='append', required=True)
    args=p.parse_args()
    assert platform.machine()=='aarch64'
    env = {k:v for k,v in os.environ.items() if k not in ('LD_BIND_NOW','LD_PRELOAD','LD_AUDIT','LD_LIBRARY_PATH')}
    observer=Path(__file__).with_name('observe.py')
    editors={digest(f): f.resolve() for f in args.editor}
    def watch(f):
        before=digest(f)
        modes={}
        for mode in ('lazy','now'):
            proc=subprocess.run([sys.executable,observer,mode,f],env=env,capture_output=True,check=True,text=True)
            modes[mode]=json.loads(proc.stdout)
        prints={}
        for key,editor in editors.items():
            proc=subprocess.run([editor,'--print-rpath',f],env=env,capture_output=True)
            prints[key]=dict(rc=proc.returncode,stdout=proc.stdout.hex(),stderr=proc.stderr.hex())
        assert digest(f)==before
        return dict(sha256=before,loaded=modes,print_rpath=prints)
    orig={}
    after={}
    for base in ('match','adjacent'):
        for typ in ('symbols','stripped'):
            name=f'{base}-{typ}'
            orig[name]=watch(args.originals / (name+'.guarded.so'))
            if args.targets:
                for page in ('4096','16384','65536'):
                    after.setdefault(page,{})[name]=watch(args.targets/page/(name+'.so'))
    report=dict(kernel=platform.release(),libc=os.confstr('CS_GNU_LIBC_VERSION'),machine=platform.machine(),
                host_page=os.sysconf('SC_PAGESIZE'),observer_sha256=digest(observer),
                editors={k:str(v) for k,v in editors.items()},originals=orig,targets=after)
    args.receipt.write_text(json.dumps(report,indent=2)+'\n')
    for table in [orig,*after.values()]:
        for name,entry in table.items():
            o=orig[name]['loaded']['now']; ll=entry['loaded']['lazy']
            assert ll==entry['loaded']['now'] and o['read_root']['call']==o['dynamic_va']
            assert ll['read_root']['call']==ll['dynamic_va'], (name, ll)
            assert ll['read_marker']['call']==o['read_marker']['call']==o['dynamic_va']+int(name.startswith('adjacent')), (name,ll)
            expected=[[29,'2f6f6c64']] if table is orig else []
            assert ll['path_rows']==expected,(name,ll)
            for print_result in entry['print_rpath'].values():
                assert print_result==dict(rc=0,stdout=(b'/old\n' if expected else b'\n').hex(),stderr=''),(name,print_result)
if __name__=='__main__':main()
