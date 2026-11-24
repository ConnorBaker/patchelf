"""All top-level regular ELF bin/lib files of these installed Nix outputs."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess as sp
import sys

stage = Path(sys.argv[1]).resolve()
dst = stage / 'inventory'
dst.mkdir()
roots = [
    '06vv1xkkvplq5jsbdl7kwacs2ll47myl-patchelf-0.15.2',
    '91qsbvx8w31rd255w8ikficjqg4v3fh4-zstd-1.5.7',
    'linhs507yd8g96sxp5n0lg8x211xxn18-xz-5.8.4',
    'nw9zbfc171gdsali7fcgl6rayfy5ykkx-zlib-1.3.2',
    'zw8wg4lsihfr4l6cnhr14rwcgqhldnny-bzip2-1.0.8',
    '55isz7b95nilhagjk3nza9fpw77bavh6-libarchive-3.8.9-lib',
    'vyjbj4l5msqs1mwdq0wb8q2lmd9m285n-sqlite-3.53.3',
]
tool = stage / 'pack/RUNPATH-lean-tools'
native = stage / 'editor/.lake/build/bin/patchelf'
subjects = [(f,'installed') for name in roots for sub in ('bin','lib')
            for f in sorted((Path('/nix/store')/name/sub).glob('*'))
            if not f.is_symlink() and f.is_file() and f.open('rb').read(4)==b'\x7fELF']
subjects += [(stage/'variants/four-normal.input','locally built changed'),
             (stage/'variants/four-normal/engine.so','locally built already shrunk')]
# Pre-fixup controls are deliberate variations on existing installed files, outside
# the nine-file installed denominator. The unmodified Nix tool adds a dead prefix.
reference = Path((stage/'reference').read_text().strip())
pre = dst/'before-fixup'
pre.mkdir()
executed = {}
installed = list(subjects)
for name, observed in [(Path('bin/patchelf'), 'patchelf 0.15.2'), (Path('lib/libz.so.1.3.2'),'1.3.2')]:
    original = next(f for f,kind in installed if kind=='installed' and f.parts[-2:] == name.parts)
    copy = pre/name.name
    shutil.copy2(original,copy)
    copy.chmod(0o755)
    previous = sp.check_output([reference,'--print-rpath',original],text=True).strip()
    extra = str(dst/'no-library-installed-here')+':'+previous
    sp.run([reference, '--set-rpath',extra,copy],check=True)
    def invoke(f, name=name):
        if name.parent.name=='bin': return sp.check_output([f,'--version'],text=True).strip()
        code = 'import ctypes,sys; l=ctypes.CDLL(sys.argv[1]); l.zlibVersion.restype=ctypes.c_char_p;print(l.zlibVersion().decode())'
        return sp.check_output([sys.executable,'-c',code,f],text=True).strip()
    assert invoke(original)==invoke(copy)==observed
    executed[copy]=(invoke,observed,previous)
    subjects.append((copy,'installed input with added dead prefix'))
records = []
with (dst/'cases').open('w') as manifest:
    for i,(source,kind) in enumerate(subjects):
        case = dst/str(i)
        case.mkdir()
        file = case/'engine'
        shutil.copy2(source,file)
        file.chmod(0o755)
        os.utime(file,(1000000000,1000000000))
        log = dst/f'{i}.args'
        script = 'source "$1/predicate.sh"; source "$1/hook.sh"; prefix="$2"; eval "${fixupOutputHooks[0]}"'
        hook = sp.run(['bash','-c',script,'sh',stage,case],capture_output=True,text=True,
                      env=dict(os.environ,PATH=str(tool)+':'+os.environ['PATH'],TRACE=str(log),PATCH=str(native)))
        args=log.read_text().splitlines()
        assert args[:2]==['--shrink-rpath',str(file)] and hook.returncode==0
        def dynamic(f):
            t=sp.check_output(['readelf','--wide','--dynamic',f],text=True)
            return [(a,b) for a,b in re.findall(r'\((NEEDED|SONAME|RUNPATH|RPATH)\)[^\n]*?\[([^\n\]]*)\]',t)]
        start,end=dynamic(source),dynamic(file)
        source_hash=hashlib.sha256(source.read_bytes()).hexdigest()
        out_hash=hashlib.sha256(file.read_bytes()).hexdigest()
        record=dict(i=i,group=kind,input=str(source) if kind=='installed' else source.relative_to(stage).as_posix(),
                    source_sha256=source_hash,output_sha256=out_hash,original=start,emitted=end,
                    child=int(args[-1].split()[1]),hook=hook.returncode,stderr=hook.stderr.strip(),
                    bytes_changed=out_hash!=source_hash,mtime_changed=file.stat().st_mtime!=1000000000)
        if source in executed:
            invoke,observed,previous=executed[source]
            assert invoke(file)==observed
            assert record['bytes_changed'] and [v for t,v in end if t=='RUNPATH']==[previous]
            record['observed_before_and_after']=observed
        records.append(record)
        manifest.write(f'{source}\t{file}\n')
        print(i,kind,source.name, 'roles',','.join(t for t,_ in start),'child',record['child'],'change',record['bytes_changed'])
(dst/'observations.json').write_text(json.dumps(records,indent=2)+'\n')
