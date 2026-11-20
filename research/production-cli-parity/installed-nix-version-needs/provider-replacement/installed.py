"""Run a real provider rename independently of the RUNPATH repacking experiment."""
from pathlib import Path
import argparse,json,os,subprocess
from observe import roles,read
from replay import sha,expected,logical
p=argparse.ArgumentParser(description=__doc__)
for key in ('lean','nix','provider','cpp','editor','out'):p.add_argument(key,type=Path)
a=p.parse_args();out=a.out.resolve();out.mkdir();old=a.provider.name;new='libselected-cxx-provider.so.6'
(out/new).symlink_to(a.provider.resolve())
src=a.nix.read_bytes();sr=roles(src);result={};roster=[];reference={}
for label,exe in [('upstream',a.cpp),('lean',a.editor)]:
    target=out/('nix-'+label);target.write_bytes(b'sentinel');target.chmod(0o755)
    done=subprocess.run([exe,'--replace-needed',old,new,'--output',target,a.nix],capture_output=True,text=True,timeout=180)
    row=result[label]=dict(editor=sha(exe),rc=done.returncode,stderr=done.stderr,output=sha(target),roles={})
    if done.returncode:
        row['unchanged_destination']=target.read_bytes()==b'sentinel'
        continue
    dst=target.read_bytes();tr=roles(dst)
    for role in sr:
        before=read(src,sr[role]);want=expected(before,old,new)
        try: after=read(dst,tr[role])
        except (UnicodeError,ValueError) as e:after={'error':str(e)}
        row['roles'][role]=dict(before=before,desired=want,after=after,match=logical(after)==want)
        for phase,file,geom,change,ref in [('before',a.nix,sr[role],('',''),before),('desired',a.nix,sr[role],(old,new),want),('after',target,tr[role],('',''),after)]:
            if 'demands' not in ref:continue
            key='/'.join([label,role,phase]);reference[key]=ref['demands']
            roster.append('\t'.join([key,str(file),*change,*map(str,geom[:5])]))
    env={k:v for k,v in os.environ.items() if k not in ['LD_AUDIT','LD_PRELOAD','LD_LIBRARY_PATH','LD_BIND_NOW','NIX_CONFIG','NIX_REMOTE','NIX_PATH']}
    env.update(LD_LIBRARY_PATH=str(out),LD_DEBUG='libs,versions',HOME=str(out),NIX_CONF_DIR=str(out/'unused'),NIX_USER_CONF_FILES='/dev/null')
    x=subprocess.run([target,'--extra-experimental-features','nix-command','--offline','--store','dummy://','store','info','--json'],env=env,capture_output=True,text=True,timeout=60)
    row.update(client_rc=x.returncode,client_stdout=x.stdout,loaded_alias=any('calling init:' in line and str(out/new) in line for line in x.stderr.splitlines()),checks=[line.split('checking for version',1)[1].split(' in file ',1)[0].strip() for line in x.stderr.splitlines() if 'checking for version' in line and str(out/new) in line and str(target) in line])
roster_file=out/'roster.tsv';roster_file.write_text('\n'.join(roster)+'\n')
data=subprocess.check_output([a.lean,'--run',Path(__file__).with_name('Demands.lean'),roster_file],text=True)
actual={line.split('\t',1)[0]:json.loads(line.split('\t',1)[1]) for line in data.splitlines()}
assert actual==reference
(out/'result.json').write_text(json.dumps(dict(source=sha(a.nix),provider=sha(a.provider),old=old,new=new,lean_reads=len(actual),cases=result),indent=2)+'\n')
for label,row in result.items():
    print(label,row['rc'],[(k,x['match']) for k,x in row['roles'].items()],row.get('client_rc'),row.get('loaded_alias'),row.get('client_stdout'),row['stderr'],flush=True)
