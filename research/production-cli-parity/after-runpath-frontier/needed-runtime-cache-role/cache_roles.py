"""Compare the old and role-aware stored-name witnesses with the native replacement command."""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('lean','production','historical-path','successor-path','out'):
        p.add_argument('--'+key,required=True)
    p.add_argument('--helpers',type=Path,default=Path(__file__).resolve().parent.parent/"production-needed-public")
    a=p.parse_args()
    sdk,editor,helpers=Path(a.lean).resolve(),Path(a.production).resolve(),a.helpers.resolve()
    directory=Path(a.out).resolve()
    directory.mkdir(parents=True,exist_ok=True)
    work=Path(tempfile.mkdtemp(prefix='cache roles ',dir=directory))
    def run(cmd,cwd,extra=None,check=True,text=None):
        env={k:v for k,v in os.environ.items() if k in ('HOME','PATH','LC_ALL','LANG')}
        return subprocess.run(list(map(str,cmd)),cwd=cwd,env=env|(extra or {}),capture_output=True,
                              text=True,check=check,input=text,timeout=90)
    reader=(helpers/'hidden_note.py').read_bytes()
    ns={'struct':struct,'sha':digest}
    nodes=[n for n in ast.parse(reader).body if getattr(n,'name','')=='runtime_notes']
    assert len(nodes)==1
    exec(compile(ast.Module(nodes,[]),'registered PT_NOTE reader','exec'),ns)
    observe=ns['runtime_notes']
    witness=helpers/'WitnessRun.lean'
    canonical=b'.note.nixos.ldcache\0'
    hidden=b'.note.nixos.hidden0\0'
    sentinel=b'preexisting destination'
    old,new=b'libalpha.so',b'alpha.so'
    report={}
    for versioned in (False,True):
        family=work/('versioned' if versioned else 'unversioned')
        family.mkdir()
        before,after=family/'before',family/'after'
        before.mkdir();after.mkdir()
        for symbol,value in [('alpha',37),('beta',5)]:
            lib='lib'+symbol+'.so'
            args=['cc','-nostdlib','-fPIC','-shared','-Wl,--build-id=none,-soname,'+lib]
            if versioned:
                version=family/(symbol+'.map')
                version.write_text(f'V_{symbol} {{ global: {symbol}; local: *; }};\n')
                args.append('-Wl,--version-script='+str(version))
            run([*args,'-x','c','-','-o',before/lib],family,text=f'int {symbol}(void){{return {value};}}\n')
            shutil.copy(before/lib,after/('alpha.so' if symbol=='alpha' else lib))
        main=family/'main.c'
        main.write_text('extern int alpha(void),beta(void);int main(void){return (alpha()+beta()==42)?0:1;}\n')
        run(['cc','-Wl,--build-id=none,--section-start,.interp=0x1000','-Wl,-rpath,$ORIGIN',
             main,'-L'+str(before),'-lalpha','-lbeta','-o','source'],family)
        run([editor,'--build-resolution-cache','--output','with-note','source'],family)
        run(['strip','--strip-debug','-o','cached','with-note'],family)
        base=(family/'cached').read_bytes()
        assert base.count(canonical)==1 and len(observe(base))==1
        for renamed in (False,True):
            case=family/('hidden' if renamed else 'canonical')
            case.mkdir()
            source=base.replace(canonical,hidden) if renamed else base
            (case/'input.elf').write_bytes(source);(case/'input.elf').chmod(0o755)
            (case/'old').write_bytes(old);(case/'new').write_bytes(new)
            public_orig=run([editor,'--print-needed','input.elf'],case).stdout.splitlines()
            ver=run(['readelf','--version-info','input.elf'],case).stdout
            assert ('File: libalpha.so' in ver) == versioned
            assert 'libalpha.so' in public_orig and 'libbeta.so' in public_orig
            envbefore={'LD_LIBRARY_PATH':str(before),'LD_BIND_NOW':'1'}
            envafter={'LD_LIBRARY_PATH':str(after),'LD_BIND_NOW':'1'}
            run([case/'input.elf'],case,envbefore)
            row={'input':digest(source),'old_notes':observe(source),'version_owner':versioned}
            for label,search,expect in [('historical',a.historical_path,renamed),('successor',a.successor_path,not versioned)]:
                target=case/label;target.write_bytes(sentinel)
                result=run([sdk,witness],case,{'LEAN_PATH':search,'NEEDED_INPUT':'input.elf',
                    'NEEDED_OLD':'old','NEEDED_NEW':'new','NEEDED_OUTPUT':label},check=False)
                assert (result.returncode==0)==expect,(case,label,result.stdout,result.stderr)
                dest=target.read_bytes()
                row[label]={'status':result.returncode}
                if not expect:
                    assert dest==sentinel
                    row[label].update(sentinel=True,diagnostic=(result.stdout+result.stderr).replace(str(helpers),'$HELPERS').strip())
                else:
                    target.chmod(0o755);run([target],case,envafter)
                    row[label].update(output=digest(dest),notes=observe(dest),native_exit=0)
            run([editor,'--replace-needed',old.decode(),new.decode(),'--output','actual','input.elf'],case)
            target=case/'actual';dst=target.read_bytes()
            run([target],case,envafter)
            assert run([editor,'--print-needed',target],case).stdout.splitlines()==['alpha.so' if n=='libalpha.so' else n for n in public_orig]
            assert ('File: alpha.so' in run(['readelf','--version-info',target],case).stdout)==versioned
            assert observe(dst)==([] if versioned else row['old_notes'])
            if not versioned: assert dst==(case/'successor').read_bytes()
            if versioned and renamed: assert observe((case/'historical').read_bytes())==row['old_notes'] and (case/'historical').read_bytes()!=dst
            assert (case/'input.elf').read_bytes()==source
            row['actual']={'output':digest(dst),'notes':observe(dst),'native_exit':0}
            report[f'{family.name}/{case.name}']=row
    receipt=work/'roles.json'
    receipt.write_text(json.dumps({'tool':digest(editor.read_bytes()),'runner':digest(witness.read_bytes()),
        'reader_source':digest(reader),'cases':report},indent=2)+'\n')
    print(receipt)
if __name__=='__main__':main()
