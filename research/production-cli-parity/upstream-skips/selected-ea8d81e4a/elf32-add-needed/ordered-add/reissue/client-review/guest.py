from pathlib import Path
import json, subprocess,sys,os
data,kit=map(lambda x:Path(x).resolve(),sys.argv[1:])
lib=kit/'cross-i386/prefix/usr/i686-linux-gnu/lib'
runs={}
for k in ['add-needed-anchor','add-needed-anchor-stripped','foreign-tag','relro-less','relro-more']:
    for suffix in (['','.first','.first.libbar.so','.first.libbar.so.third'] if k.startswith('add-needed') else ['']):
        file=data/(k+suffix); expected={'':'libc.so.6','.first':'libfoo.so libc.so.6','.first.libbar.so':'libbar.so libfoo.so libc.so.6','.first.libbar.so.third':'libfoo.so libbar.so libfoo.so libc.so.6'}[suffix] if k.startswith('add-needed') else 'libfoo.so libc.so.6'
        args=[kit/'usr/bin/qemu-i386-static',lib/'ld-linux.so.2','--inhibit-cache','--library-path',str(data)+':'+str(lib),file]
        for eager in [False,True]:
            env={'LC_ALL':'C','PATH':os.defpath}
            if eager: env['LD_BIND_NOW']='1'
            r=subprocess.run(args,capture_output=True,text=True,env=env,timeout=10)
            s=f'_DYNAMIC {expected}\nPT_DYNAMIC {expected}\n'
            runs[file.name+('-eager' if eager else '-lazy')]=[r.returncode,r.stdout,r.stderr]
            if k.startswith('add-needed'):assert (r.returncode,r.stdout)==(0,s),(k,suffix,r)
print(json.dumps(runs,indent=2))
