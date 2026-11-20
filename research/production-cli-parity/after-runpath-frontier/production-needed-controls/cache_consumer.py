"""Exercise named-key lookup in the proposed Nix glibc with real suffix edits."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for opt in ('tool','loader','libc-dir','out'):
        p.add_argument('--'+opt, type=Path, required=True)
    args = p.parse_args()
    work = Path(tempfile.mkdtemp(prefix='consumer-', dir=args.out.resolve()))
    tool, loader, libc = map(Path.resolve, (args.tool,args.loader,args.libc_dir))
    def run(*cmd, text=None, env=None):
        return subprocess.run(list(map(str,cmd)),cwd=work,env=env,input=text,text=True,
                              capture_output=True,check=True)
    providers = work/'cache-alias-providers'
    providers.mkdir()
    for name,value in [('olddup.so',37),('dup.so',91)]:
        run('cc','-nostdlib','-fPIC','-shared','-x','c','-',f'-Wl,-soname,{name}',
            '-o',providers/name,text=f'int marker(void){{return {value};}}\n')
    # An ordinary temp-directory RUNPATH disables this proposed loader's hint.
    store = Path(run('nix-store','--add',providers).stdout.strip())
    env = {'LC_ALL':'C','LD_DEBUG':'libs'}
    records = []
    for duplicate in (False,True):
        directory = work/('both' if duplicate else 'single')
        directory.mkdir()
        src, cached, edited, raw = [directory/x for x in ('source.so','cached.so','edited.so','raw.so')]
        libs = ['-Wl,--no-as-needed,-l:olddup.so'] + (['-Wl,-l:dup.so'] if duplicate else [])
        run('cc','-nostdlib','-fPIC','-shared','-x','c','-','-L'+str(store),*libs,
            '-Wl,-soname,librequest.so,-rpath,'+str(store),'-o',src,
            text='extern int marker(void); int request(void){return marker();}\n')
        run(tool,'--build-resolution-cache','--output',cached,src)
        for target,source in [(edited,cached),(raw,src)]:
            run(tool,'--replace-needed','olddup.so','dup.so','--output',target,source)
        # Cache note stays byte-identical in the actual editor on suffix-only NEEDED.
        def note(source,dest):
            run('objcopy','--dump-section',f'.note.nixos.ldcache={dest}',source,directory/'inspection.so')
            return dest.read_bytes()
        oldnote = note(cached,directory/'old.note')
        assert oldnote == note(edited,directory/'edited.note') and (str(store)+'/olddup.so').encode() in oldnote
        assert str(store).encode() in raw.read_bytes()  # directory already present in RUNPATH
        link = directory/'librequest.so'
        shutil.copyfile(src,link)
        app = directory/'app'
        run('cc','-x','c','-','-L'+str(directory),'-lrequest','-Wl,-rpath,$ORIGIN,-rpath-link,'+str(store),
            '-o',app,text='#include <stdio.h>\nextern int request(void); int main(void){printf("%d\\n",request());}')
        for policy,file in [('before',cached),('after',edited),('no-note',raw)]:
            shutil.copyfile(file,link)
            cmd = [loader,'--library-path',libc,'--inhibit-cache']
            executed = run(*cmd,app,env=env)
            listing = run(*cmd,'--list',app,env=env)
            needed = run(tool,'--print-needed',file).stdout.splitlines()
            exact = [s for s in re.findall(r'trying cached file=([^\n]+)',executed.stderr) if s.startswith(str(store)+'/')]
            selected = dict(re.findall(r'^\s*(\S+) => ('+re.escape(str(store))+r'/\S+)',listing.stdout,re.M))
            expected = ['olddup.so'] + (['dup.so'] if duplicate else []) if policy=='before' else ['dup.so']*(1+duplicate)
            assert needed==expected and set(selected)==set(needed)
            assert int(executed.stdout)==(37 if policy=='before' else 91)
            expected_hits = expected if policy=='before' else (['dup.so'] if policy=='after' and duplicate else [])
            assert exact == [str(store/x) for x in expected_hits], (policy,duplicate,exact)
            records.append(dict(duplicate=duplicate,case=policy,needed=needed,provider_value=int(executed.stdout),
                                loader_selected=selected,exact_hits=exact,sha256=digest(file)))
    receipt=work/'cache-consumer.json'
    receipt.write_text(json.dumps(dict(loader_sha256=digest(loader),tool_sha256=digest(tool),
                                      providers={x.name:digest(x) for x in providers.iterdir()},rows=records),indent=2)+'\n')
    print(receipt)

if __name__=='__main__':
    main()
