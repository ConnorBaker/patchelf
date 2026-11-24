"""Run auditwheel's genuine repair, the actual two public certificates, and a relocated import."""
import argparse
import hashlib
import importlib.metadata
import json
import os
import platform
import runpy
import shutil
import subprocess as sp
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
from elftools.elf.elffile import ELFFile

HERE=Path(__file__).resolve().parent
ROOT=next(x for x in HERE.parents if (x/'editor/proofs/Slot.lean').exists())
BASE=runpy.run_path(str(HERE.parent/'replay.py'))
OLD='librelocanswer.so.1'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()

def make(d,single,resident):
    create=BASE['build_wheel']; call=create.__globals__['command']
    donor=d/'uninstalled-external-provider-directory'
    (d/'versions').write_text('RELOC_1 { global: relocanswer; local: *; };\n')
    def compile(argv,**kw):
        if argv[0]=='cc' and '-Wl,-soname,'+OLD in argv:
            argv=[*argv,'-Wl,--version-script='+str(d/'versions'),'-Wl,--build-id=none']
        elif argv[0]=='cc':
            if single:argv=[*argv,'-nostdlib']
            if resident:
                target='librelocanswer-'+sha(donor/OLD)[:8]+'.so.1'
                assembly=d/'alias.s'
                assembly.write_text('.section .rodata\n.globl "{0}"\n.type "{0}", %object\n.size "{0}", 1\n"{0}": .byte 107\n.section .note.GNU-stack,"",%progbits\n'.format(target))
                argv=[*argv,'-x','assembler',str(assembly)]
        return call(argv,**kw)
    create.__globals__['command']=compile
    try: wheel=create(d,donor,platform.machine())
    finally:create.__globals__['command']=call
    return wheel,donor

def inputs(file):
    with file.open('rb') as f:
        elf=ELFFile(f); dyn=elf.get_section_by_name('.dynamic'); pool=elf.get_section_by_name('.dynstr').data()
        tags=list(dyn.iter_tags())
        path,=[(t.entry.d_tag,getattr(t,'rpath',getattr(t,'runpath',None))) for t in tags if t.entry.d_tag in ('DT_RPATH','DT_RUNPATH')]
        ver=elf.get_section_by_name('.gnu.version_r')
        versions={v.name:[a.name for a in aux] for v,aux in ver.iter_versions()} if ver else {}
        return [t.needed for t in tags if t.entry.d_tag=='DT_NEEDED'],path,versions,pool

def pool_extent(file):
    with file.open('rb') as io:
        sec=ELFFile(io).get_section_by_name('.dynstr')
        return [sec['sh_offset'],sec['sh_addr'],sec['sh_size']]

def probe(editor,src,old,new,want,d):
    env=dict(os.environ,ELF=str(src),OLD=old,NEW=new,WANTED_PATH=want,
        PREDICT_NEEDED=str(d/'guess-needed'),PREDICT_PATH=str(d/'guess-path'))
    p=sp.run(['lake','env','lean',HERE/'Admissions.lean'],cwd=editor/'proofs',env=env,capture_output=True,text=True,check=True)
    return p.stdout.strip().splitlines()

def check(d,tool,editor,single,resident):
    d.mkdir();wheel,donor=make(d,single,resident)
    (d/'tools').mkdir();shell=d/'tools/patchelf'
    shell.write_text('#!/bin/sh\n'+"""if [ "$1" = "--replace-needed" ]; then
  for file do :; done
  cp "$file" "$INPUT"
  printf '%s\\n' "$@" > "$TRACE"
fi
exec "$EDITOR_UNDER_TEST" "$@"
""")
    shell.chmod(0o755);src=d/'actual-input.so';trace=d/'args'
    env=dict(os.environ,PATH=str(d/'tools')+':'+os.defpath,EDITOR_UNDER_TEST=str(tool),INPUT=str(src),TRACE=str(trace))
    repair=sp.run([sys.executable,'-m','auditwheel','repair','--plat','manylinux_2_39_'+platform.machine(),'-w',d/'wheelhouse',wheel],env=env,capture_output=True)
    assert repair.returncode==0,repair.stderr
    args=trace.read_text().splitlines()
    _,old,new,force,sett,want=args[:-1]
    assert (old,new,force,sett)==(OLD,'librelocanswer-'+sha(donor/OLD)[:8]+'.so.1','--force-rpath','--set-rpath')
    with ZipFile(wheel) as z:assert z.read('relocprobe/engine.so')==src.read_bytes()
    repaired,=(d/'wheelhouse').glob('*.whl')
    site=d/'site';sp.run([sys.executable,'-m','pip','install','--no-deps','--no-index','--no-compile','--target',site,repaired],
                          check=True,capture_output=True)
    installed=d/'moved';site.rename(installed);out=installed/'relocprobe/engine.so'
    mid=d/'path-first';seq=d/'seq'; normal=d/'plain';needed=d/'needed'
    for a in ([force,sett,want,'--output',mid,src],['--replace-needed',old,new,'--output',seq,mid],
              [sett,want,'--output',normal,src],['--replace-needed',old,new,'--output',needed,src]):
        sp.run([tool,*a],check=True,capture_output=True)
    assert seq.read_bytes()==out.read_bytes()
    rows,tag,ver,pool=inputs(src)
    assert old in rows and 'RELOC_1' in ver[old] and (len(rows)==1)==single and ((new.encode()+b'\0') in pool)==resident
    assert inputs(out)[:3]==([new if n==old else n for n in rows],('DT_RPATH',want),
                             {new if k==old else k:v for k,v in ver.items()})
    values={}
    for label,input_file,dep_file in [('original',src,needed),('actual-before-replace',mid,seq)]:
        condition,dep,path=probe(editor,input_file,old,new,want,d)
        if dep.startswith('dependency-writes'):assert (d/'guess-needed').read_bytes()==dep_file.read_bytes()
        if path=='path-qualified':
            assert (d/'guess-path').read_bytes()==normal.read_bytes() and normal.read_bytes()!=mid.read_bytes()
        values[label]=[condition,dep,path]
    expected=['need-count-or-identity']*2 if not single else (
        ['geometry-and-roles-ok','missing-runpath'] if resident else ['requested-spelling-absent']*2)
    assert [x[0] for x in values.values()]==expected
    assert [(x[1]!='dependency-refused') for x in values.values()]==[single and resident,False]
    assert [(x[2]=='path-qualified') for x in values.values()]==[single,False]
    alternate=out.with_name('alternate.so')
    sp.run([tool,sett,want,'--replace-needed',old,new,'--output',alternate,src],check=True)
    conflict=d/'conflict';conflict.mkdir()
    sp.run(['cc','-fPIC','-shared','-Wl,-soname,'+new,'-Wl,--version-script='+str(d/'versions'),
            '-x','c','-','-o',conflict/new],input=b'int relocanswer(void){return 97;}',check=True)
    def overridden(lib):
        code='import ctypes,sys;print(ctypes.CDLL(sys.argv[1]).answer())'
        return int(sp.check_output([sys.executable,'-c',code,lib],env=dict(os.environ,LD_LIBRARY_PATH=str(conflict))))
    forced,plain=overridden(out),overridden(alternate)
    assert (forced,plain)==(73,97)
    donor.rename(d/'withdrawn-original');assert BASE['load'](installed).stdout=='73\n'
    if resident:
        watch="import ctypes,sys; print(ctypes.c_ubyte.in_dll(ctypes.CDLL(sys.argv[1]),sys.argv[2]).value)"
        assert sp.check_output([sys.executable,'-c',watch,out,new])==b'107\n'
    (installed/'relocprobe.libs'/new).rename(d/'withdrawn-graft');missing=BASE['load'](installed)
    assert missing.returncode and new in missing.stderr
    return dict(argv=args[:-1],needed=rows,version_requirements=ver,source_tag=tag[0],
                source_sha=sha(src),actual_before_replace_sha=sha(mid),final_sha=sha(out),
                qualifiers=values,relocated=73,withdrawal=missing.returncode,library_override=[forced,plain],
                pool_before_after_replace=[pool_extent(mid),pool_extent(seq)],file_before_after_replace=[mid.stat().st_size,seq.stat().st_size])

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('editor',type=Path,help='selected, proof-built editor package root');a.add_argument('output',type=Path)
    args=a.parse_args();editor=args.editor.resolve();tool=editor/'.lake/build/bin/patchelf'
    assert sha(tool)=='ac41ee1e54923b4dd23e1195b546c05592b40045d24bb8d56bf9d3d95d00ed5b'
    assert importlib.metadata.version('auditwheel')=='6.8.2'
    os.environ.pop('LEAN_PATH',None);os.environ.pop('PATCHELF_DEBUG',None)
    with TemporaryDirectory(prefix='auditwheel-versioned-provider-') as stage:
        w=Path(stage);results={}
        for single in (False,True):
            for resident in (False,True):
                label=('single' if single else 'default')+('-resident' if resident else '-fresh')
                results[label]=check(w/label,tool,editor,single,resident);print(label,results[label],flush=True)
    args.output.write_text(json.dumps(results,indent=2)+'\n')
