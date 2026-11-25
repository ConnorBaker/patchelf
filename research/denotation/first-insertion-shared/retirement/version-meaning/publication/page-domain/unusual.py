"""Vary the alignment of the one LOAD that owns DYNAMIC, and run the original linked reader."""
import json
import math
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
from compare import HERE, P, sha


def check(original,editors,work):
    code=(HERE.parents[6]/'research/denotation/first-runpath/bounded.c').read_text()
    ps,_=P['rows'](original.read_bytes()); tag,= [p for _,p in ps if p[0]==2]; start,owner=next((i,p) for i,p in ps if p[0]==1 and p[2]<=tag[2]<p[2]+p[5]); root=tag[3]
    request=P['version']['h']['REQUEST'];results={}; env=dict(PATH=os.defpath,LANG='C'); target=work/'app'
    for role in ('RUNPATH','RPATH'):
        watch=work/(role+'.so');script=code.replace('case DT_RUNPATH:','case DT_'+role+':')
        subprocess.run(['cc','-Wall','-Werror','-x','c','-shared','-fPIC','-','-o',watch],input=script.encode(),check=True)
    for align in (65536,69632,98304,131072):
        src=work/('source-'+str(align));buf=bytearray(original.read_bytes());struct.pack_into('<Q',buf,start+48,align);src.write_bytes(buf);src.chmod(0o755)
        run=subprocess.run([src],env=env,capture_output=True);assert run.returncode==0 and run.stdout==b'42'
        for force in (False,True):
            role='RPATH' if force else 'RUNPATH';flag=['--force-rpath'] if force else []
            for size in (None,4096,16384,65536):
                q=size or 1;cases={}
                for label,editor in editors.items():
                    shutil.copy2(src,target);r=subprocess.run([editor,*flag,*(['--page-size',str(q)] if size else []),'--set-rpath',request,target],env=env,capture_output=True)
                    if r.returncode:
                        assert r.stderr==b'patchelf: no suitable startup DYNAMIC mapping\n' and sha(src)==sha(target)
                        cases[label]=dict(refused=True);continue
                    program=subprocess.run([target],env=env|dict(LD_PRELOAD=str(work/(role+'.so')),ORIGINAL_DYNAMIC_ROOT=str(root)),capture_output=True)
                    assert program.stdout==b'42' and program.stderr==('bounded path ['+request+']\n').encode(),(align,size,label,program)
                    named=subprocess.run([editor,'--print-rpath',target],env=env,check=True,capture_output=True).stdout;assert named==request.encode()+b'\n'
                    loads,_=P['rows'](target.read_bytes());new=dict(loads)[start];assert new[0]==1 and new[7]==align
                    delta=(new[2]-new[3])-(owner[2]-owner[3]);assert delta%align==0
                    if label=='lcm':assert delta==math.lcm(max(65536,align),q) and delta%q==0
                    cases[label]=dict(sha256=sha(target),size=target.stat().st_size,displacement=delta,output_file_residue=new[2]%align,output_va_residue=new[3]%align)
                if size is None: assert cases['tag']==cases['gate']==cases['lcm']
                if size and align in (65536,131072):assert cases['gate']==cases['lcm']
                results[f'{align}-{role}-{size or "default"}']=dict(input=sha(src),size=src.stat().st_size,original_file_residue=owner[2]%align,original_va_residue=owner[3]%align,outputs=cases)
    return dict(editors={k:sha(f) for k,f in editors.items()},readers=['process stdout 42','named search path','read through compiled DYNAMIC root'],cases=results)

if __name__=='__main__':
    with TemporaryDirectory(prefix='patchelf-joint-alignment-') as w:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),dict(zip(('tag','gate','lcm'),map(lambda f:Path(f).resolve(),sys.argv[2:]))),Path(w)),indent=2))
