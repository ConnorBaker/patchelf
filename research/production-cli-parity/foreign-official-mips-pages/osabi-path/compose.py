"""Replay the ordinary one-publication components on the original split-order ELF."""
import os, sys, tempfile, subprocess, pathlib, gzip, struct
here=pathlib.Path(__file__).resolve().parent
ns={'__file__':str(here/'replay.py')}
exec((here/'replay.py').read_text().split('p=argparse.ArgumentParser()')[0],ns)
b=bytearray(gzip.decompress(ns['git']('471decca',ns['root']+'version-filename-origin/source.gz')))
b[772:780]=bytes.fromhex('01000000cd000000')
assert ns['sha'](b)=='763ef130b7408293dd96622479b4fac534c540668dc34c59627f027b0de9b2ea'
with tempfile.TemporaryDirectory(prefix='patchelf-osabi-components-') as tmp:
    d=pathlib.Path(tmp)
    base=ns['prepare']['prepare'](b,'split-order')
    hdr, start, size=ns['prepare']['roots'](base)
    needs=[q for q in range(start,start+size,8) if struct.unpack_from('<I',base,q)[0]==1]
    a,c=needs[:2]; varied=bytearray(base)
    varied[a:a+8],varied[c:c+8]=base[c:c+8],base[a:a+8]
    results=[]
    for key,source in [('split',base),('reverse-needed',varied)]:
        roles=ns['summary'](source)['roles']
        assert (roles['linked']==roles['runtime']) == (key=='split')
        (d/'src').write_bytes(source)
        r=subprocess.run([sys.argv[1],'--run',here/'Compose.lean',d/'src',d/'dst'],text=True,stdout=subprocess.PIPE,env=dict(os.environ,LEAN_PATH=sys.argv[2]))
        if r.returncode:raise SystemExit(r.stdout)
        results.extend([key+' '+line for line in r.stdout.splitlines()])
    result='\n'.join(results)+'\n'
    print(result,end='')
    if '--write-receipt' in sys.argv:(here/'components.txt').write_text(result)
    else:assert result==(here/'components.txt').read_text()
