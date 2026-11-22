"""Exercise the imported, public Main of a source-authenticated Lean prefix on AArch64."""
import ctypes, gzip, hashlib, json, os, runpy, shutil, struct, subprocess, sys, tarfile
from pathlib import Path
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
previous = runpy.run_path(str(Path(__file__).resolve().parent.parent/'replay.py'))
h = previous['digest']
operand = previous['requested']

def run(prefix, sdk, prior):
    ledger = []
    with TemporaryDirectory(prefix='typed-add-controls-') as temp:
        root=Path(temp); home=root/'package'; (home/'bin').mkdir(parents=True); (home/'lib').mkdir()
        provider=home/'lib/long-directory-name'
        subprocess.run(['cc','-shared','-fPIC','-nostdlib','-Wl,--build-id=none','-x','c','-','-o',provider],
                       input=b'int package_observation = 917;',check=True)
        with tarfile.open(previous['ROOT'].parents[1]/'fixtures.tar.gz') as archive:
            base=archive.extractfile('base').read()
        assert h(base)=='0b0cbd82fc88067c8a5f9d53eb74153c625bff280cd46d20e9c779c8170d0ac0'
        entry=root/'MainOnly.lean';entry.write_text('import Patchelf.Main\n')
        env=dict(os.environ,LEAN_PATH=str(prefix))
        def cmd(argv):
            r=subprocess.run(argv,capture_output=True,env=env,timeout=45)
            return dict(code=r.returncode,stdout=r.stdout.decode(errors='replace').replace(temp,'$TMP'),stderr=r.stderr.decode(errors='replace').replace(temp,'$TMP'))
        for pos,width in [(159,1),(160,1),(176,17),(239,1)]:
            b=bytearray(base);b[268]=17;struct.pack_into('<HQQ',b,270,8,0x400198+pos,width)
            for j in range(max(pos,160),min(240,pos+width)):b[0x198+j]=128+j%31
            src=home/'bin/source';src.write_bytes(b);src.chmod(0o755)
            for tag,cli in [('d111',[prior]),('candidate',[sdk/'lean','--run',entry])]:
                dest=home/'bin/result';dest.write_bytes(b'sentinel');dest.chmod(0o755)
                call=cmd(cli+['--add-needed',operand,'--output',dest,src])
                rec=dict(position=pos,width=width,source=h(b),editor=tag,command=call)
                assert src.read_bytes()==b
                if call['code']:
                    assert dest.read_bytes()==b'sentinel'
                else:
                    buf=dest.read_bytes(); v=previous['widths']['table'](buf)
                    rec.update(result=h(buf),size=len(buf),roles=previous['reads'](buf,v),
                               ownerFits=v['fits'],program=v['program'],section=v['section'],
                               exec=cmd([dest]),dso=cmd([sys.executable,'-IS','-c',previous['probe'],dest,str(width)]),
                               validation=cmd([prior,'validate',dest]))
                    expected=bytes(b[0x198+pos:0x198+pos+width]).hex()
                    if tag=='candidate':
                        assert rec['exec']['code']==53 and rec['dso']['stdout'].splitlines()==[expected,'0','917']
                        assert rec['ownerFits'] and rec['validation']['code']==0
                        assert rec['roles']=={k:[[1,operand]]+r for k,r in previous['reads'](b,previous['widths']['table'](b)).items()}
                    relocated=root/'relocated';home.rename(relocated)
                    try:
                        after=relocated/'bin/result';rec['relocated']=cmd([sys.executable,'-IS','-c',previous['probe'],after,str(width)])
                        if tag=='candidate':assert rec['relocated']==rec['dso']
                        hidden=relocated/'lib/hidden';moved=relocated/'lib/long-directory-name';moved.rename(hidden)
                        try:
                            rec['withdrawn']=cmd([sys.executable,'-IS','-c',previous['probe'],after,str(width)])
                            assert rec['withdrawn']['code'] and 'long-directory-name' in rec['withdrawn']['stderr']
                        finally:hidden.rename(moved)
                    finally:relocated.rename(home)
                ledger.append(rec)
    return ledger

if __name__=='__main__':
    prefix,sdk,native=map(Path,sys.argv[1:]);print(json.dumps(run(prefix.resolve(),sdk.resolve(),native.resolve()),indent=2))
