"""Restart actual compiled clients after ADD then REMOVE/REPLACE; no editor build."""
import argparse, hashlib, importlib.util, json, os, shutil, struct, subprocess, sys
from pathlib import Path


def sha(data):
    return hashlib.sha256(data).hexdigest()


def client_names(image, address):
    try:
        return image.names(address)
    except IndexError:
        # The actual C client need not dereference a missing STRTAB if there
        # are no NEEDED rows. The normal case reader requires a STRTAB.
        for _ in range(len(image.data)//8+1):
            tag, _ = struct.unpack('<II', image.mapped(address, 8))
            if tag == 0:
                return []
            if tag == 1:
                raise
            address += 8
        raise


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--native', type=Path, required=True)
    parser.add_argument('--upstream', type=Path, required=True)
    parser.add_argument('--kit', type=Path, required=True)
    parser.add_argument('--data', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--readers', type=Path, required=True, help='directory containing the checked-in case70 fixtures/helpers')
    a = parser.parse_args()
    sys.path.insert(0,str(a.readers))
    spec=importlib.util.spec_from_file_location('anchor',a.readers/'add-needed-anchor.py')
    reader=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reader)
    Image=reader.Image
    a.out.mkdir(parents=True, exist_ok=False)
    libs = a.kit/'cross-i386/prefix/usr/i686-linux-gnu/lib'
    qemu = a.kit/'usr/bin/qemu-i386-static'
    results = {'editors': {n: sha(p.read_bytes()) for n,p in [('c5b',a.native),('upstream',a.upstream)]}, 'files': []}
    for fixture in ['add-needed-anchor','add-needed-anchor-stripped']:
        original = (a.data/fixture).read_bytes()
        instruction = Image(original).mapped(0x08001491, 5)
        assert instruction[0] == 0xba
        anchor = struct.unpack_from('<I', instruction, 1)[0]
        for editor, tool in [('c5b',a.native),('upstream',a.upstream),('upstream-shared',a.upstream)]:
            root = a.out/(fixture+'-'+editor)
            root.mkdir()
            providers = root/'providers'
            providers.mkdir()
            for name in ['libfoo.so','libbar.so']:
                shutil.copy2(a.data/name, providers/name)
            source = root/'original'
            original = ((a.out/(fixture+'-c5b')/'foo-bar').read_bytes()
                        if editor == 'upstream-shared' else (a.data/fixture).read_bytes())
            source.write_bytes(original)
            source.chmod(0o755)
            snapshots = [(source,original)]
            cases = [('original', [], None, [b'libc.so.6']),
                     ('foo', ['--add-needed','libfoo.so'], 'original', [b'libfoo.so',b'libc.so.6']),
                     ('foo-bar', ['--add-needed','libbar.so'], 'foo', [b'libbar.so',b'libfoo.so',b'libc.so.6']),
                     ('remove-foo', ['--remove-needed','libfoo.so'], 'foo-bar', [b'libbar.so',b'libc.so.6']),
                     ('remove-bar', ['--remove-needed','libbar.so'], 'foo-bar', [b'libfoo.so',b'libc.so.6']),
                     ('replace-foo-bar', ['--replace-needed','libfoo.so','libbar.so'], 'foo-bar', [b'libbar.so',b'libbar.so',b'libc.so.6']),
                     ('set-path', ['--set-rpath','$ORIGIN/providers'], 'foo-bar', [b'libbar.so',b'libfoo.so',b'libc.so.6'])]
            if editor == 'upstream-shared':
                cases = [('original', [], None, [b'libbar.so',b'libfoo.so',b'libc.so.6'])] + [
                    (name,args,'original',wanted) for name,args,parent,wanted in cases[3:]]
            for name, args, parent, wanted in cases:
                dest = root/name
                record = {'fixture':fixture,'editor':editor,'operation':name,'expected':[s.decode() for s in wanted]}
                if parent:
                    inp = root/parent
                    proc = subprocess.run([str(tool),*args,'--output',str(dest),str(inp)],capture_output=True,text=True)
                    record['command'] = [*args,'--output',name,parent]
                    record['edit'] = {'status':proc.returncode,'stdout':proc.stdout,'stderr':proc.stderr}
                    assert all(p.read_bytes()==old for p,old in snapshots), 'editor modified earlier input'
                    if proc.returncode:
                        record['destination_absent'] = not dest.exists()
                        assert not dest.exists()
                        results['files'].append(record)
                        continue
                output = dest.read_bytes()
                snapshots.append((dest,output))
                image = Image(output)
                readings = []
                for role, address in [('runtime',next(p[2] for p in image.programs if p[0]==2)),('fixed',anchor)]:
                    try:
                        reading = client_names(image,address)
                        record[role] = [s.decode() for s in reading]
                    except (AssertionError, IndexError, UnicodeError) as error:
                        reading = None
                        record[role+'_error'] = type(error).__name__ + ': ' + str(error)
                    readings.append(reading)
                runtime, fixed = readings
                record.update(sha256=sha(output),size=len(output),both_requested=runtime==wanted and fixed==wanted)
                expected = ('_DYNAMIC'+''.join(' '+s.decode() for s in fixed)+'\nPT_DYNAMIC'+''.join(' '+s.decode() for s in runtime)+'\n'
                            if runtime is not None and fixed is not None else None)
                listing = subprocess.run([str(qemu),str(libs/'ld-linux.so.2'),'--list','--inhibit-cache','--library-path',str(providers)+':'+str(libs),str(dest)],env={'LC_ALL':'C','PATH':os.defpath},capture_output=True,text=True,timeout=10)
                record['loader_list'] = {'status':listing.returncode,'stdout':listing.stdout,'stderr':listing.stderr}
                record['guests'] = []
                for moved in [False,True]:
                    active = root/('relocated-providers' if moved else 'providers')
                    if moved:
                        providers.rename(active)
                    try:
                        for eager in [False,True]:
                            env={'LC_ALL':'C','PATH':os.defpath}
                            if eager: env['LD_BIND_NOW']='1'
                            cmd=[str(qemu),str(libs/'ld-linux.so.2'),'--inhibit-cache','--library-path',str(active)+':'+str(libs),str(dest)]
                            guest=subprocess.run(cmd,env=env,capture_output=True,text=True,timeout=10)
                            record['guests'].append({'moved_providers':moved,'eager':eager,'status':guest.returncode,'stdout':guest.stdout,'stderr':guest.stderr,'matches_static_clients':guest.returncode==0 and guest.stdout==expected,'both_requested':guest.returncode==0 and guest.stdout=='_DYNAMIC'+''.join(' '+s.decode() for s in wanted)+'\nPT_DYNAMIC'+''.join(' '+s.decode() for s in wanted)+'\n'})
                            if expected is not None:
                                assert guest.returncode==0 and guest.stdout==expected, record
                    finally:
                        if moved: active.rename(providers)
                results['files'].append(record)
            assert source.read_bytes()==original
    (a.out/'results.json').write_text(json.dumps(results,indent=2)+'\n')
    print(json.dumps({'files':len(results['files']),'guests':sum(len(r.get('guests',[])) for r in results['files']),'retained_and_requested':sum(r.get('both_requested',False) for r in results['files'])}))


if __name__=='__main__':
    main()
