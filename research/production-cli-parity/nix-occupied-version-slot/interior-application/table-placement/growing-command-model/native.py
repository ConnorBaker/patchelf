"""python3 native.py EXECUTABLE INPUT_DIR OUTPUT_DIR"""
import hashlib,json,os,pathlib,subprocess,sys
binary,inputs,output=map(pathlib.Path,sys.argv[1:])
output.mkdir(exist_ok=True)
def sha(data):return hashlib.sha256(data).hexdigest()
rows=[]
text='/lib/'+'z'*200
for i in range(8):
    source=inputs/f'input-{i}.elf'; raw=source.read_bytes()
    for debug in (False,True):
        path=output/f'{i}-{int(debug)}.elf'; sentinel=b'unpublished'
        path.write_bytes(sentinel)
        env=dict(os.environ);env.pop('PATCHELF_DEBUG',None)
        if debug:env['PATCHELF_DEBUG']='1'
        run=subprocess.run([str(binary),'--set-rpath',text,'--output',str(path),str(source)],env=env,capture_output=True)
        data=path.read_bytes()
        assert source.read_bytes()==raw
        rows.append(dict(source=i,sourceSha=sha(raw),debug=debug,returncode=run.returncode,
                         unchangedDestination=(data==sentinel),length=len(data),outputSha=sha(data),
                         diagnostic=run.stderr.decode(errors='replace').splitlines()[-1:] if run.returncode else []))
print(json.dumps({'executable':sha(binary.read_bytes()),'request':text,'cases':rows},indent=2))
