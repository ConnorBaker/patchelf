"""Check file-boundary diagnostics with and without enabling the environment."""
from pathlib import Path
import os, shutil, subprocess, sys, tempfile


def traces(tool,w):
    def run(args,env):
        return subprocess.run([tool,*args],cwd=w,env=env,capture_output=True)
    clean = {k:v for k,v in os.environ.items() if k!='PATCHELF_DEBUG'}
    logs = {}
    for name,args in [
        ('query',['--print-rpath','input']),('abi',['--print-os-abi','input']),
        ('stack',['--print-execstack','input']),('copy',['--print-rpath','--output','out','input']),
        ('change',['--set-os-abi','FreeBSD','input']),('print-change',['--print-rpath','--set-os-abi','FreeBSD','input']),
        ('same',['--set-rpath','/first','input']),('same-abi',['--set-os-abi','System V','input']),
        ('set-path',['--print-rpath','--set-rpath','/after','--output','out','input']),
        ('bad-write',['--set-os-abi','FreeBSD','--output','.','input']),
        ('later',['--set-os-abi','FreeBSD','input','missing']),
        ('clear',['--clear-symbol-version','__libc_start_main','input']),
        ('clear-copy',['--clear-symbol-version','__libc_start_main','--output','out','input']),
        ('help',['--help','missing'])]:
        records=[]
        for flags,env in [([],clean),(['--debug'],clean),([],clean|{'PATCHELF_DEBUG':''}),([],clean|{'PATCHELF_DEBUG':'0'})]:
            src,dst=w/'input',w/'out'
            shutil.copy(w/'base',src); dst.unlink(missing_ok=True)
            if name.startswith('clear'):
                assert run(['--clear-symbol-version','__libc_start_main','input'],clean).returncode==0
            os.utime(src, ns=(1_000_000_000,1_000_000_000))
            before=src.read_bytes()
            r=run(flags+args,env)
            records.append((r.returncode,r.stdout,r.stderr,src.read_bytes(),dst.read_bytes() if dst.exists() else None, src.stat().st_mtime_ns!=1_000_000_000))
        quiet,loud,empty,zero=records
        assert loud==empty==zero and quiet[:2]==loud[:2] and quiet[3:]==loud[3:]
        code,stdout,stderr,src,dst,rewritten=loud
        assert code==int(name in ('bad-write','later'))
        if name in ('query','print-change','set-path','copy'): assert stdout==b'/first\n'
        if name in ('later','change','print-change'): assert src[7]==9 and before[7]!=9
        if name in ('bad-write','query','copy','same','clear','clear-copy','help'): assert src==before
        if name in ('clear-copy','copy'): assert dst==src
        if name=='bad-write': assert b'writing .\npatchelf:' in stderr
        if name=='later': assert stderr.startswith(b"patching ELF file 'input'\nwriting input\npatching ELF file 'missing'\npatchelf:")
        if name=='help': assert loud==quiet
        logs[name]=stderr
        logs[name+"-write"]=rewritten
    return logs


def main(reference,candidate):
    with tempfile.TemporaryDirectory() as tmp:
        w=Path(tmp)
        subprocess.run(['cc','-x','c','-','-Wl,-rpath,/first','-o',w/'base'],input=b'int main(void){return 0;}',check=True)
        ref,lean=(traces(p,w) for p in (reference,candidate))
    patch=b"patching ELF file 'input'\n"
    for k in ('query','abi','stack','copy','change','print-change','same'): assert ref[k]==lean[k]
    assert lean['query']==b'' and lean['abi']==lean['stack']==lean['same']==patch
    assert lean['copy']==b'not modified, but alwaysWrite=true\nwriting out\n'
    assert lean['change']==patch+b'writing input\n' and lean['print-change']==b'writing input\n'
    assert ref['same-abi']==patch+b'current and requested OS ABIs are equal\n' and lean['same-abi']==patch
    assert b"new rpath is '/after'" in ref['set-path'] and lean['set-path']==b'writing out\n'
    assert ref['clear-write'] and not lean['clear-write']
    assert ref['clear'].endswith(b'writing input\n') and lean['clear']==patch
    assert b'alwaysWrite=true' not in ref['clear-copy'] and b'alwaysWrite=true' in lean['clear-copy']
    print('7 exact stderr cases, 2 ordered failures, 4 distinguishing traces and help; empty and 0 enable diagnostics')


if __name__=='__main__':
    main(*(str(Path(a).resolve()) for a in sys.argv[1:]))
