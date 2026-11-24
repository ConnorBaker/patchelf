"""Reopen an edited DSO and inspect the running executable's Nix resolution note."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[4]/'editor/tests'))
from resolution_note import MAIN


def run(*args, source=None, cwd=None, check=True):
    return subprocess.run(args,input=source,text=True,capture_output=True,check=check,cwd=cwd,
                          env={k:v for k,v in os.environ.items() if not k.startswith('LD_')})


def root_candidate(d, tools):
    # The slash-bearing SONAME is relative. From cwd / it names this real
    # temporary library. No write to the filesystem root is required.
    allowed = d/'allowed'
    allowed.mkdir()
    lib = d/'provider.so'
    name = str(lib.relative_to('/'))
    run('cc','-shared','-nostdlib','-fPIC','-x','c','-','-Wl,-soname,'+name,'-o',lib,
        source='int value(void){return 17;}')
    copy = allowed/name
    copy.parent.mkdir(parents=True)
    shutil.copyfile(lib,copy)
    src, guest, out = d/'client.so',d/'dl',d/'edited.so'
    run('cc','-shared','-fPIC','-nostdlib','-x','c','-','-x','none',lib,'-Wl,-rpath,:'+str(allowed),'-o',src,
        source='extern int value(void); int observe(void){return value();}')
    run('cc','-x','c','-','-ldl','-o',guest,source='''
#include <dlfcn.h>
int main(int argc, char **argv) {
    void *h = dlopen(argv[1], RTLD_NOW);
    if (!h) return 1;
    int (*f)(void) = dlsym(h, "observe");
    return f ? f() : 2;
}''')
    assert run(tools[0],'--print-needed',src).stdout == name+'\n'
    assert run(guest,src,cwd='/',check=False).returncode == 17
    for i,tool in enumerate(tools):
        for pref in (str(allowed),':'+str(allowed),str(allowed)+':',None):
            args = ['--allowed-rpath-prefixes',pref] if pref is not None else []
            run(tool,'--shrink-rpath',*args,'--output',out,src)
            result = run(tool,'--print-rpath',out).stdout
            expected = '' if pref in (None,':'+str(allowed)) else str(allowed)
            if i == 2 and pref is None:
                expected = ':'+str(allowed)
            assert result == expected+'\n' and run(guest,out,cwd='/',check=False).returncode == 17
            print('root candidate',i,repr(pref),repr(result))


def note_after_shrink(d, tools):
    vacant, cwd = d/'vacant',d/'cwd'
    vacant.mkdir()
    cwd.mkdir()
    name = 'libcache-cwd.so'
    run('cc','-shared','-nostdlib','-fPIC','-x','c','-','-Wl,-soname,'+name,'-o',cwd/name,
        source='int package_version(void){return 17;}')
    src, out = d/'guest',d/'main'
    run('cc','-x','c','-','-x','none','-L'+str(cwd),'-l:'+name,'-Wl,-rpath,'+str(vacant)+':','-o',src,source=MAIN)
    assert run(src,cwd=cwd).stdout == 'provider 17\n'
    for i,tool in enumerate(tools):
        for shrink in (False,True):
            edit = run(tool,*(['--shrink-rpath'] if shrink else []),'--build-resolution-cache','--output',out,src)
            out.chmod(0o755)
            process = run(out,cwd=cwd,check=False)
            path = run(tool,'--print-rpath',out).stdout
            if shrink and i < 2:
                assert process.returncode == 127 and path == '\n' and 'no cache written' in edit.stderr
                print('no note',i,process.returncode)
                continue
            assert path == (':' if shrink else str(vacant)+':')+'\n'
            note, answer = process.stdout.splitlines()
            fields = bytes.fromhex(note.removeprefix('cache ')).split(b'\0')
            hint = fields[fields.index(name.encode())+1]
            assert process.returncode == 0 and answer == 'provider 17' and hint == (b'?:?' if shrink else b'?')
            print('live note',i,shrink,repr(hint),answer)


if __name__ == '__main__':
    tools = [Path(p).resolve() for p in sys.argv[1:]]
    if len(tools) != 3:
        raise SystemExit('usage: subscriptions.py UPSTREAM PREDECESSOR SELECTED')
    with TemporaryDirectory(prefix='patchelf-path-consumers-') as tmp:
        root_candidate(Path(tmp),tools)
        note_after_shrink(Path(tmp),tools)
