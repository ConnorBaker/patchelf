"""Compare literal prefix bytes and the provider selected by the host loader."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
for name in ['candidate','prior','upstream','work']:
    parser.add_argument('--'+name,type=Path,required=True)
a = parser.parse_args()
work = a.work.resolve()
work.mkdir()
root = os.fsencode(work)
raw = root+b'/pkg_\xff-v1'
unicode = root+b'/pkg_\xef\xbf\xbd-v2'
common = root+b'/deps'
none = root+b'/absent'
for directory in [raw,unicode,common]:
    os.mkdir(directory)
def run(*args,check=True):
    return subprocess.run(args,cwd=work,capture_output=True,check=check)
cc = os.environ.get('CC','cc')
for directory,value in [(raw,15),(unicode,49)]:
    (work/'shade.c').write_text(f'int shade(void) {{ return {value}; }}\n')
    run(cc,'-fPIC','-shared','-nostdlib','shade.c','-Wl,-soname,libshade.so','-o',directory+b'/libshade.so')
(work/'other.c').write_text('int support(void) { return 2; }\n')
run(cc,'-fPIC','-shared','-nostdlib','other.c','-Wl,-soname,libsupport.so','-o',common+b'/libsupport.so')
(work/'user.c').write_text('extern int shade(void),support(void); int query(void) { return shade()+support(); }\n')
(work/'load.c').write_text('''#include <dlfcn.h>
int main(int argc,char **argv){
    void *p=dlopen(argv[1], RTLD_NOW);
    if (!p) return 3;
    int (*query)(void)=dlsym(p,"query");
    return query ? query() : 4;
}
''')
run(cc,'load.c','-ldl','-o','load')
relative = b'$ORIGIN/relative'
old = b':'.join([none,raw,unicode,common,relative])
run(cc,'-shared','-fPIC','-nostdlib','user.c',b'-L'+raw,b'-L'+common,'-Wl,--no-as-needed',
    '-lshade','-lsupport',b'-Wl,--enable-new-dtags,-rpath,'+old,'-o','ordinary.so')
run(a.upstream,'--add-needed','libnever-provided-test.so','--output','unsatisfied.so','ordinary.so')
def data(prefixes):
    return [x for val in prefixes for x in ['--allowed-rpath-prefixes',val]]
configs = {
    'none':([],raw), 'raw':([raw+b':'+common],raw),
    'utf8-distinct':([unicode+b':'+common],unicode),
    'raw-partial-component':([raw[:-3]+b':'+common],raw),
    'raw-trailing-colon':([raw+b':'+common+b':'],raw),
    'missing-leading-empty':([b':'+none],raw),
    'missing-trailing-empty':([none+b':'],None),
    'empty':([b''],raw), 'at-literal':([b'@nonexistent-prefix-file'],None),
    'duplicate-option-last':([unicode+b':'+common,raw+b':'+common],raw)}
sha=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
records={}
for file in ['ordinary.so','unsatisfied.so']:
    initial = sha(work/file)
    names = run(a.upstream,'--print-needed',file).stdout
    for case,(prefixes,chosen) in configs.items():
        expect = b':'.join([chosen,common,relative]) if chosen is not None else relative
        wanted = 3 if file=='unsatisfied.so' or chosen is None else (17 if chosen==raw else 51)
        grouped={}
        for label,exe in [('prior',a.prior),('candidate',a.candidate),('upstream',a.upstream)]:
            run(exe,'--shrink-rpath',*data(prefixes),'--output','out.so',file)
            observed=run(a.upstream,'--print-rpath','out.so').stdout.rstrip(b'\n')
            assert run(a.upstream,'--print-needed','out.so').stdout==names
            actual=run('./load','./out.so',check=False).returncode
            if label!='prior':
                assert (observed,actual)==(expect,wanted),(case,observed,actual,expect,wanted)
            grouped[label]={'actual_path_hex':observed.replace(root,b'WORK').hex(),'guest':actual,'output':sha(work/'out.so')}
        records[file+'/'+case]=dict(prefixes_hex=[s.replace(root,b'WORK').hex() for s in prefixes],
            old_path_hex=old.replace(root,b'WORK').hex(),needed_hex=names.hex(),observed=grouped)
    assert sha(work/file)==initial
print(json.dumps({'tools':{k:sha(getattr(a,k)) for k in ['candidate','prior','upstream']},'cases':records},indent=2))
