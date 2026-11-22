"""Check fixed-size member substitution in actual registered package archives."""
import argparse, gzip, hashlib, json, os, shutil, subprocess, tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
BASE=HERE.parent
PIN='aabfd3efbefbecd5d2529c3bda267ad1974f4b70'
ENV=os.environ | {'NIX_REMOTE':'daemon'}
def sha(data): return hashlib.sha256(data).hexdigest()
def command(*args): return subprocess.check_output(args,env=ENV)
def dump(path): return command('nix-store','--store','daemon','--dump',path)
def refs(query,path):
    return command('nix-store','--store','daemon','-q',query,path).decode().splitlines()
def run(d,sdk):
    repo=Path(command('git','-C',HERE,'rev-parse','--show-toplevel').decode().strip())
    f=(BASE/'one-byte/FileByte.lean').relative_to(repo)
    (d/'FileByte.lean').write_bytes(command('git','-C',repo,'show',PIN+':'+str(f)))
    assert (d/'FileByte.lean').read_bytes()==(repo/f).read_bytes()
    for name in ['NarCell','Apply']:
        shutil.copyfile(HERE/(name+'.lean'),d/(name+'.lean'))
    env=os.environ|{'LEAN_PATH':str(d),'PATH':str(sdk)+os.pathsep+os.environ['PATH']}
    def lean(*args):
        return subprocess.check_output([sdk/'lean','-DwarningAsError=true',*args],cwd=d,env=env)
    for name in ['FileByte','NarCell','Apply']:
        output=lean('-o',name+'.olean',name+'.lean')
        assert b'sorryAx' not in output
    subprocess.run([sdk/'leanchecker','--fresh','NarCell'],cwd=d,env=env,check=True)
    assert b'f72c35b3' in subprocess.check_output([sdk/'lean','--version'])
    original=json.loads(gzip.decompress((BASE.parent/'verified.json.gz').read_bytes()))
    cell=original['geometry']['last31']['file']
    target,=original['registered']['last31.so']['references']
    key=Path(target).name.split('-')[0].encode()
    records=json.loads((BASE/'results.json').read_text()); result={}
    for case,r in records.items():
        package=Path(r['package'])
        eligible=target in refs('--requisites',r['drv'])
        assert eligible==r['targetIsInput']
        nar=dump(package); file=(package/'lib.so').read_bytes()
        assert sha(file)==r['elfSHA256'] and sha(nar)==r['narSHA256']
        assert (target in refs('--references',package))==(eligible and key in nar)
        assert len(key)==32 and cell==456 and file[cell]==80
        assert nar.count(file)==1
        start=nar.index(file)
        assert nar[start-8:start]==len(file).to_bytes(8,'little')
        j=start+cell
        (d/'input.nar').write_bytes(nar)
        printed=lean('--run','Apply.lean',d/'input.nar',str(j),key.decode(),'yes' if eligible else 'no').decode().strip()
        selected=None if printed=='none' else int(printed)
        clear=[b for b in range(256) if key not in nar[:j]+bytes([b])+nar[j+1:]]
        ok=[b for b in range(256) if (b&8)==(file[cell]&8) and (not eligible or b in clear)]
        sibling=[i for i in range(len(nar)-len(key)+1) if nar.startswith(key,i) and
                 (i+len(key)<=start or start+len(file)<=i)]
        if sibling: assert not clear
        assert (selected in ok if selected is not None else not ok)
        assert selected==(min(ok) if eligible and ok else (None if eligible else file[cell]))
        trial=d/case
        shutil.copytree(package,trial,symlinks=True)
        member=trial/'lib.so'; member.chmod(member.stat().st_mode|0o200)
        hashes={}
        for b in sorted({115,selected}-{None}):
            changed=file[:cell]+bytes([b])+file[cell+1:]
            member.write_bytes(changed)
            fresh=dump(trial)
            assert fresh==nar[:start]+changed+nar[start+len(file):]==nar[:j]+bytes([b])+nar[j+1:]
            hashes[str(b)]={'narSHA256':sha(fresh),'keyOccurs':key in fresh}
        result[case]=dict(eligible=eligible,source=sha(nar),narSize=len(nar),memberOffset=start,
                          cell=j,before=file[cell],solution=selected,admissible=len(ok),unmaskedClear=len(clear),
                          siblingStarts=sibling,regenerated=hashes)
    return result

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('sdk_bin',type=Path);cli.add_argument('--verify',type=Path)
    a=cli.parse_args()
    with tempfile.TemporaryDirectory(prefix='nar-cell-replay-') as work:
        result=run(Path(work),a.sdk_bin.resolve())
    if a.verify: assert result==json.loads(a.verify.read_text())
    else: print(json.dumps(result,indent=2))
