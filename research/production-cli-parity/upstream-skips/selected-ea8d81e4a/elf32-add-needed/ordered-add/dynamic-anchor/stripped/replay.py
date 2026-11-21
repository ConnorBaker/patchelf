"""Arguments: Git repository, Lean bin, 11d UsefulAdd tier, 11d Main tier, llvm-strip, guest-kit recover.py."""
from pathlib import Path
import gzip, hashlib, io, json, os, shutil, subprocess, sys, tarfile, tempfile

def digest(b):
    return hashlib.sha256(b).hexdigest()
def main():
    repo,sdk,upper,main,strip,recover=map(lambda s:Path(s).absolute(),sys.argv[1:])
    here=Path(__file__).resolve().parent
    root='research/production-cli-parity/upstream-skips/selected-ea8d81e4a/elf32-add-needed/'
    def git(ref,file):
        return subprocess.check_output(['git','-C',repo,'show',f'{ref}:{root}{file}'])
    for ledger in ['main','public']:
        records=json.loads(gzip.decompress(git('3cf37ccc641f752920a0758f8f328822f0408910',f'ordered-add/original/{ledger}.gz')))
        for name,r in records.items():
            for ext,sha in {'.lean':r['source'],**r['facets']}.items():
                paths=[p/(name.replace('.','/')+ext) for p in [upper,main]]
                file=next(x for x in paths if x.exists())
                assert digest(file.read_bytes())==sha,(name,ext)
    assert digest(strip.read_bytes())=='a5446a5dc72ccd390ea9ad7a109fc8515c9174b624e45602e7a705edf7cef7ff'
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)
        (p/'client').write_bytes(gzip.decompress(git('da7ebd5cb22102e3edda1c850f7dc940daa71916','ordered-add/dynamic-anchor/client.gz')))
        with tarfile.open(fileobj=io.BytesIO(git('3cdde85c4','fixtures.tar.gz'))) as ar:
            for n in ('libfoo.so','libbar.so'):
                (p/n).write_bytes(ar.extractfile('lld/'+n).read())
        for opt,file in [('all','stripped'),('debug','debug'),('unneeded','unneeded')]:
            subprocess.run([strip,'--strip-'+opt,'-o',file,'client'],cwd=p,check=True)
        lib='cross-i386/prefix/usr/i686-linux-gnu/lib/'
        subprocess.run([sys.executable,recover,p/'kit','usr/bin/qemu-i386-static',lib+'ld-linux.so.2',lib+'libc.so.6'],check=True)
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[upper,main])), PATH=str(sdk)+os.pathsep+os.environ['PATH'])
        for mod,log in [('Cases','cases'),('Geometry','geometry')]:
            src=shutil.copy(here/(mod+'.lean'),p)
            result=subprocess.check_output([sdk/'lean','-DwarningAsError=true',src],cwd=p,env=env)
            assert result==(here/(log+'.log')).read_bytes(),result
        result=subprocess.check_output([sys.executable,here/'check.py'],cwd=p)
        assert json.loads(result)==json.loads((here/'guest.json').read_bytes())
    print('Verified 11d source and facets, 2 normal writes, original geometry, 36 guest runs.')
if __name__=='__main__':main()
