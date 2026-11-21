"""Pinned proposal finder/lookup/stability on real MIPS files, separate stock guest."""
import argparse,gzip,hashlib,io,json,os,re,subprocess,tarfile,tempfile
from pathlib import Path
PACK='research/production-cli-parity/foreign-official-mips-pages'
def git(r,p):return subprocess.check_output(['git','-C',r,'show',p])
def sha(b):return hashlib.sha256(b).hexdigest()
def descriptor_choices(reader, original, folder):
    source = original.read_bytes()
    hint = b'?$ORIGIN/libs'
    other = b'?$ORIGIN/else'
    def pair(key, value):
        return key + b'\0' + value + b'\0'
    libc = pair(b'libc.so.6', hint)
    foo = pair(b'libfoo.so', hint)
    alternate = pair(b'libc.so.6', other)
    descriptor = libc + foo + b'\0'
    assert source.count(descriptor) == 1
    results = {}
    for name, entries, expected in [
        ('permuted', foo + libc, [hint, hint]),
        ('faithful-first', libc + alternate, [hint, b'MISS']),
        ('different-first', alternate + libc, [other, b'MISS']),
    ]:
        data = source.replace(descriptor, entries + b'\0')
        assert len(data) == len(source)
        dst = folder / name
        dst.write_bytes(data)
        lines = subprocess.check_output([reader, dst, '/tmp/package/libs/']).splitlines()
        assert lines == [b'gate=1', b'libc.so.6 ' + expected[0],
                         b'libfoo.so ' + expected[1], b'libbar.so MISS']
        results[name] = {'sha256': sha(data), 'lookup': [line.decode() for line in lines]}
    assert results['permuted']['sha256'] == '7ba6c1aeb57d8892e717955a6b085525fb817b5b2c39169494e8f32c0dc7609f'
    return results

def checks(a,t):
    path=a.repo/'research/denotation/tests/cache-tag-mode/pinned-sources.tar.gz'
    if path.exists():
        with tarfile.open(path,'r:gz') as z:patch=z.extractfile('ldcache.patch').read()
    else:
        from urllib.request import urlopen
        patch=urlopen('https://raw.githubusercontent.com/NixOS/nixpkgs/77d4a63b9e7da072f348d1fdf10e76178f5e4317/pkgs/development/libraries/glibc/ldcache.patch').read()
    assert sha(patch)=='aebc556cef1c31dd65a7652cc6c69276de7c9df4e7cc8ddbb1a69b76100f7d26'
    lines=patch.decode().splitlines();snippet=lines[30:221]
    assert all(s.startswith('+') for s in snippet)
    (t/'consumer.inc').write_text('\n'.join(s[1:] for s in snippet)+'\n')
    subprocess.run(['cc','-std=c11','-O2','-I',t,Path(__file__).with_name('reader.c'),'-o',t/'reader'],check=True)
    inputs=t/'original';inputs.write_bytes(gzip.decompress(git(a.repo,'c72091d75:'+PACK+'/mode-only/native-799efe3a/fixtures/free.elf.gz')))
    orig=t/'archived';orig.write_bytes(gzip.decompress(git(a.repo,'c72091d75:'+PACK+'/mode-only/native-799efe3a/named-cache.elf.gz')))
    independent=t/'independent';file=t/'edited'
    subprocess.run([a.upstream,'--force-rpath','--set-rpath','$ORIGIN/libs','--output',file,inputs],check=True)
    subprocess.run([a.upstream,'--build-resolution-cache','--output',independent,file],check=True)
    assert sha(orig.read_bytes()).startswith('7977ca7480baa71e') and sha(independent.read_bytes()).startswith('a538a65f33e5a7cf')
    for folder in ['libs','override']:
        (t/folder).mkdir()
        for lib in ['libfoo','libbar']:
            (t/folder/(lib+'.so')).write_bytes(gzip.decompress(git(a.repo,'471decca:'+PACK+'/version-filename-origin/'+lib+'.gz')))
    result={}
    leanFiles=[]
    for source in [orig,independent]:
        for tag in [15,29]:
            dst=t/'app'
            subprocess.run([a.upstream,*(['--force-rpath'] if tag==15 else []),'--set-rpath','$ORIGIN/libs','--output',dst,source],check=True)
            dst.chmod(0o755)
            if a.lean:
                witness=t/(source.name+'-'+str(tag));witness.write_bytes(dst.read_bytes());leanFiles.append(witness)
            state={'input':sha(source.read_bytes()),'output':sha(dst.read_bytes())}
            for expanded in ['/tmp/package/libs/','/nix/store/package/libs/']:
                obs=subprocess.check_output([t/'reader',dst,expanded]).decode().splitlines()
                assert obs==[f'gate={int(tag==15 or expanded.startswith("/nix/store/"))}','libc.so.6 ?$ORIGIN/libs','libfoo.so ?$ORIGIN/libs','libbar.so MISS']
                state[expanded]=obs
            for override in [False,True]:
                env={'LC_ALL':'C'}
                args=[a.qemu,'-L',a.sysroot,'-E','LD_DEBUG=libs']
                if override:args+=['-E','LD_LIBRARY_PATH='+str(t/'override')]
                p=subprocess.run([*args,dst],capture_output=True,env=env)
                debug=p.stderr.decode().replace(str(t),'$ROOT')
                files=re.findall(r'calling init: (\$ROOT/(?:libs|override)/lib(?:foo|bar)\.so)',debug)
                tried=[line.strip().split('trying file=')[-1] for line in debug.splitlines() if 'trying file=$ROOT/' in line and 'glibc-hwcaps' not in line and re.search('/(?:libs|override)/lib(?:foo|bar)\\.so$',line)]
                state['env' if override else 'noenv']={'rc':p.returncode,'init':files,'tried':tried,'stdout':p.stdout.decode()}
                assert p.returncode==(46 if tag==15 or override else 127),(tag,override,debug[-2000:])
                if p.returncode==46:
                    folder='libs' if tag==15 else 'override'
                    assert files==[f'$ROOT/{folder}/libbar.so',f'$ROOT/{folder}/libfoo.so'],files
                else:assert 'libbar.so: cannot open' in debug
            result[f'{source.name}/{tag}']=state
    # Same-width valid alternate hint, with the selected directory renamed.
    # This intentionally invalidates the equal-directory source condition.
    (t/'libs').rename(t/'else')
    different=t/'different'; old=orig.read_bytes()
    assert old.count(b'?$ORIGIN/libs')==2
    different.write_bytes(old.replace(b'?$ORIGIN/libs',b'?$ORIGIN/else'))
    assert (t/'else/libfoo.so').is_file() and not (t/'libs/libfoo.so').exists()
    state={}
    for tag in [15,29]:
        dst=t/'different-out'
        subprocess.run([a.upstream,*(['--force-rpath'] if tag==15 else []),'--set-rpath','$ORIGIN/libs','--output',dst,different],check=True)
        dst.chmod(0o755)
        raw=subprocess.check_output([t/'reader',dst,'/tmp/package/libs/']).decode().splitlines()
        assert raw==[f'gate={int(tag==15)}','libc.so.6 ?$ORIGIN/else','libfoo.so ?$ORIGIN/else','libbar.so MISS']
        stock=subprocess.run([a.qemu,'-L',a.sysroot,dst],env={'LC_ALL':'C'},capture_output=True)
        assert stock.returncode==127 and b'libfoo.so' in stock.stderr
        state[str(tag)]={'actualLookup':raw,'hintedLibfooExists':True,'ownLibfooExists':False,'stockGuest':stock.returncode}
    result['changed-hint']=state
    result['descriptor-choices']=descriptor_choices(t/'reader',orig,t)
    if a.lean:
        lines=subprocess.check_output([a.lean,'-DwarningAsError=true','--run',Path(__file__).with_name('SourceCase.lean'),*leanFiles,different]).decode().splitlines()
        assert all('Except.ok [(65536, 2), (32768, 2), (16384, 2), (8192, 2), (4096, 2)]' in l for l in lines[::2][:-1]) and 'elected mapped descriptor differs' in lines[-2],lines
        result['leanProfile']=lines
    return result
if __name__=='__main__':
    p=argparse.ArgumentParser()
    for k in ['repo','upstream','qemu','sysroot','report']:p.add_argument('--'+k,type=Path,required=True)
    p.add_argument('--lean',type=Path)
    a=p.parse_args()
    with tempfile.TemporaryDirectory() as d:r=checks(a, Path(d))
    a.report.write_text(json.dumps(r,indent=2)+'\n')
