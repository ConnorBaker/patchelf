"""Replay the ordinary --print-needed boundary on upstream package inputs."""
import hashlib, json, pathlib, struct, subprocess, sys, tempfile
repo, lean, cpp = map(pathlib.Path, sys.argv[1:])
sha = lambda b: hashlib.sha256(b).hexdigest()
results = {'editors': {k: sha(p.read_bytes()) for k,p in [('lean',lean),('cpp',cpp)]}, 'cases': {}}
for suffix in ['i386','amd64','mips','s390','ppc64']:
    ref = '2b4b49d3:tests/endianness/ppc64/main' if suffix == 'ppc64' else '2b4b49d3:tests/no-rpath-prebuild/no-rpath-'+suffix
    orig = subprocess.check_output(['git','-C',repo,'show',ref])
    wide = orig[4] == 2
    order = 'little' if orig[5] == 1 else 'big'
    word = 8 if wide else 4
    stride = 2*word
    def read(b, pos, n): return int.from_bytes(b[pos:pos+n],order)
    def put(b, pos, n, val): b[pos:pos+n] = val.to_bytes(n,order)
    sh = read(orig,40 if wide else 32,word)
    ent = read(orig,58 if wide else 46,2)
    sections = [sh+i*ent for i in range(read(orig,60 if wide else 48,2))]
    d = next(h for h in sections if read(orig,h+4,4)==6)
    loc = 24 if wide else 16
    pos, size = read(orig,d+loc,word), read(orig,d+loc+word,word)
    pool = sections[read(orig,d+loc+2*word,4)]
    poolpos, poolsize = read(orig,pool+loc,word), read(orig,pool+loc+word,word)
    rows = [(read(orig,i,word),read(orig,i+word,word)) for i in range(pos,pos+size-stride+1,stride)]
    stop = next(i for i,(tag,_) in enumerate(rows) if tag==0)
    idx = next(v for k,v in rows[:stop] if k==1)
    spelling = orig[poolpos+idx:].split(b'\0',1)[0]
    assert len(spelling)>1
    result = {'ref':ref,'source':sha(orig),'class':word*8,'order':order,'firstNull':stop,'slots':len(rows),'comparisons':{}}
    def layout(recs,extent=None):
        b=bytearray(orig)
        for i,k,v in recs:
            assert i<len(rows)
            put(b,pos+i*stride,word,k);put(b,pos+i*stride+word,word,v)
        if extent is not None: put(b,d+loc+word,word,extent)
        return bytes(b)
    full=b''.join(orig[poolpos+v:].split(b'\0',1)[0]+b'\n' for k,v in rows[:stop] if k==1)
    cases=[('original',orig,0,full),
           ('explicit-stop-inactive-name',layout([(0,1,idx),(1,0,7),(2,1,idx+1)]),0,spelling+b'\n'),
           ('explicit-stop-inactive-error',layout([(0,1,idx),(1,0,7),(2,1,poolsize)]),0,spelling+b'\n'),
           ('active-error-after-name',layout([(0,1,idx),(1,1,poolsize),(2,0,0)]),1,spelling+b'\n'),
           ('error-first',layout([(0,1,poolsize),(1,1,idx),(2,0,0)]),1,b''),
           ('no-terminator',layout([(0,1,idx),(1,1,idx+1)],2*stride),0,spelling+b'\n'+spelling[1:]+b'\n'),
           ('partial-final-record',layout([(0,1,idx),(1,1,idx+1)],stride+1),0,spelling+b'\n')]
    if stop+1<len(rows):
        cases += [('original-stop-spare-valid',layout([(stop+1,1,idx+1)]),0,full),
                  ('original-stop-spare-invalid',layout([(stop+1,1,poolsize)]),0,full)]
    with tempfile.TemporaryDirectory() as tmp:
        path=pathlib.Path(tmp)/'package'
        for name,b,rc,expected in cases:
            path.write_bytes(b);row={'source':sha(b),'results':{}}
            for editor,tool in [('lean',lean),('cpp',cpp)]:
                call=subprocess.run([tool,'--print-needed',path],capture_output=True)
                row['results'][editor]=[call.returncode,call.stdout.hex(),call.stderr.decode()]
                assert path.read_bytes()==b
            assert row['results']['lean']==row['results']['cpp']
            assert row['results']['lean'][:2]==[rc,expected.hex()]
            assert row['results']['lean'][2]==('patchelf: string table index out of bounds\n' if rc else '')
            row['expected']=[rc,expected.hex()]
            result['comparisons'][name]=row
    results['cases'][suffix]=result
print(json.dumps(results,indent=2))
