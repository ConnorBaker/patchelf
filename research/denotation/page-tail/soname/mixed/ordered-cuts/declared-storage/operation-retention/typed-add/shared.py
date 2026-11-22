"""Exercise all three edits on the two true, zero-sized-sampled entry programs."""
import ctypes,gzip,hashlib,json,os,runpy,struct,subprocess,sys,tarfile,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent; packet=here.parent;request='$ORIGIN/../lib/long-directory-name'
def test(prefix,lean):
    with tempfile.TemporaryDirectory(prefix='original-span-commands-') as wd:
        root=Path(wd);p=root/'pkg/bin';p.mkdir(parents=True);lib=root/'pkg/lib';lib.mkdir()
        (lib/'long-directory-name').write_bytes(gzip.decompress((packet/'contexts-c623/long-directory-name.gz').read_bytes()))
        source_dir=root/'cases';source_dir.mkdir()
        runpy.run_path(str(packet.parent/'cases.py'))['make'](source_dir)
        b=bytearray((source_dir/'width96').read_bytes());assert b[304]==1;b[304]=0
        sha=lambda b:hashlib.sha256(b).hexdigest()
        assert sha(b)=='48ff8f7ab167f30afcb41399fbd9420c33257c37e067d24005e27263ea42a8e8'
        main=root/'Main.lean';main.write_text('import Patchelf.Main\n')
        def cli(*args):
            r=subprocess.run([lean,'--run',main,*args],env=dict(os.environ,LEAN_PATH=str(prefix)),capture_output=True,timeout=50)
            return [r.returncode,r.stdout.decode().strip(),r.stderr.decode().replace(wd,'$TMP').strip()]
        results=[]
        for variant in ['original','neighbor']:
            if variant=='neighbor':
                off=0x168
                op=struct.unpack_from('<I',b,off)[0];assert (op>>10)&0xfff==2048
                struct.pack_into('<I',b,off,op-(1<<10));b[2047]=71
            src=p/variant;src.write_bytes(b);src.chmod(0o755)
            for action in ['rpath','soname','needed']:
                flag='--add-needed' if action=='needed' else '--set-'+action
                out=p/'out';out.write_bytes(b'sentinel');out.chmod(0o755)
                rec=dict(source=sha(b),case=variant,action=flag,originalExec=subprocess.run([src]).returncode,
                    cli=cli(flag,request,'--output',out,src))
                if rec['cli'][0]:assert out.read_bytes()==b'sentinel'
                else:
                    r=subprocess.run([sys.executable,'-IS','-c',"""import ctypes as c,sys
x=c.CDLL(sys.argv[1]);print(c.c_ubyte.in_dll(x,'sampled').value)
try:print(c.c_int.in_dll(x,'package_observation').value)
except ValueError:print('absent')""",out],capture_output=True)
                    rec.update(output=sha(out.read_bytes()),exec=subprocess.run([out]).returncode,
                         opened=[r.returncode,r.stdout.decode().strip(),r.stderr.decode().strip()],request=cli('--print-'+action,out))
                assert src.read_bytes()==b
                results.append(rec)
        return results
if __name__=='__main__':print(json.dumps(test(*[Path(x).resolve() for x in sys.argv[1:]]),indent=2))
