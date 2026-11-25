"""Compare tagged source qualification and actual first writer on both prior page spellings."""
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
from compare import P, sha

PROBE='''import CallbackPublic
#eval show IO Unit from do
  let some dir ← IO.getEnv "CASES" | throw <| IO.userError "cases"
  for c in ← (System.FilePath.mk dir).readDir do
    let d := c.path
    let src ← IO.FS.readBinFile (d/"original")
    let name := "/lib/" ++ String.ofList (List.replicate 200 'r')
    let force ← (d/"force").pathExists
    let explicit ← (d/"explicit").pathExists
    let size := if explicit then some 65536 else none
    let page := PAGE_ARG
    if let some q := CallbackPublic.qualify src "app" name force page then IO.FS.writeBinFile (d/"offer") q.offer.out
    if let .ok out := Editor.Dynamic.insertName src (if force then 15 else 29) name.toUTF8 size then IO.FS.writeBinFile (d/"early") out
'''

def check(old,new,fixtures,tag,work):
    bins={'tag':tag,'gate':new/'editor/.lake/build/bin/patchelf'}
    sdk=os.environ.get('LEAN_SDK_BIN',str(Path.home()/'.cache/patchelf-research/sdk-recovery-20261120/lean-4.36.0-rc2-linux_aarch64/bin'))
    source=fixtures/'vexe-lld';cases={};subprocess.run(['cc','-O0','-no-pie','-fno-pie','-fuse-ld=bfd','-rdynamic','-Wl,--version-script='+str(fixtures/'vexe.map'),'-o','vexe-bfd',fixtures/'vexe.c'],cwd=work,check=True)
    corpus=work/'cases';corpus.mkdir(); ps,_=P['rows'](source.read_bytes());off=next(o for o,p in ps if p[0]==1 and p[2]==0x930)
    for align in (65536,69632,98304,131072,'bfd'):
        for force in (False,True):
            for explicit in (False,True):
                name=f'{align}-{int(force)}-{int(explicit)}';d=corpus/name;d.mkdir();src=d/'original'
                if align=='bfd':shutil.copy2(work/'vexe-bfd',src)
                else:
                    buf=bytearray(source.read_bytes());struct.pack_into('<Q',buf,off+48,align);src.write_bytes(buf)
                if explicit:(d/'explicit').touch()
                if force:(d/'force').touch()
                cases[name]=dict(source=sha(src))
    for product,build in [('tag',old),('gate',new)]:
        page='explicit' if product=='tag' else '(if explicit then (CallbackPublic.Page.ofString? "65536").getD .omitted else .omitted)'
        p=work/(product+'.lean');p.write_text(PROBE.replace('PAGE_ARG',page));env=os.environ|dict(CASES=str(corpus),PATH=sdk+':'+os.environ['PATH']);subprocess.run(['lake','-d','proofs','env','lean',p],cwd=build/'editor',env=env,check=True)
        for name,row in cases.items():
            d=corpus/name;args=(['--force-rpath'] if (d/'force').exists() else [])+(['--page-size','65536'] if (d/'explicit').exists() else [])+['--set-rpath','/lib/'+'r'*200,'app'];shutil.copy2(d/'original',d/'app');run=subprocess.run([bins[product],*args],cwd=d,capture_output=True);rec=dict(exit=run.returncode,output=sha(d/'app'))
            for k in ('offer','early'):
                f=d/k;rec[k]=sha(f) if f.exists() else None
                if f.exists():assert rec[k]==rec['output'] and rec['exit']==0;f.unlink()
            row[product]=rec
    assert all(r['gate']['early']==r['gate']['output']==r['tag']['output'] for n,r in cases.items() if n.startswith('bfd-'))
    return dict(cases=cases,tag=sha(bins['tag']),candidate=sha(bins['gate']))

if __name__=='__main__':
    with TemporaryDirectory(prefix='patchelf-first-winner-') as t:
        print(json.dumps(check(*(Path(k).resolve() for k in sys.argv[1:]),Path(t)),indent=2))
