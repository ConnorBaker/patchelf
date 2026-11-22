"""Source-derived ADD validation and fresh named model on authenticated 8d616f014."""
from pathlib import Path
import argparse, gzip, hashlib, json, os, runpy, shutil, struct, subprocess, sys, tempfile

HERE=Path(__file__).resolve().parent
NAMED=HERE.parent.parent/'original-roles/named'
RESEARCH=next(p for p in HERE.parents if p.name=='research')
WIRE=next(RESEARCH.rglob('source-schedule/original-dispatch/source-wire/replay.py'))
OWN=['ValidatedAdd','NamedValidation','ValidationCases','NamedTrial','Choices','Cost']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def replay(sdk,lower,work):
    prior=runpy.run_path(str(NAMED/'replay.py'))
    named=work/'named';named.mkdir()
    # Rebuild the source receipt itself and verify the historic matched fixture controls.
    result=prior['run'](sdk,lower,named)
    assert result==json.load(gzip.open(NAMED/'verified.json.gz'))
    dep=runpy.run_path(str(WIRE))
    upper=work/'wire';upper.mkdir()
    dep['materialize'](upper)
    subprocess.run(['patch','-s','-p1','-i',str(HERE/'projected.patch')],cwd=upper,check=True)
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[upper,named,lower])),
             PATH=str(sdk)+os.pathsep+os.environ['PATH'])
    for k in ['LD_PRELOAD','LD_AUDIT','LD_LIBRARY_PATH','PATCHELF_DEBUG']:env.pop(k,None)
    def call(argv,cwd=upper):
        return subprocess.check_output(argv,cwd=cwd,env=env,text=True)
    graph=json.load(gzip.open(HERE.parent/'bindings.json.gz'))['roster']|result['modules']
    names=dep['ORDER']+OWN
    for n in names:
        file=upper/(n+'.lean')
        if n in OWN:shutil.copyfile(HERE/(n+'.lean'),file)
        raw=file.read_bytes(); assert b'set_option maxHeartbeats' not in raw
        call([sdk/'lean','-DwarningAsError=true','-o',n+'.olean',n+'.lean'])
        paths=call([sdk/'lean','--deps',n+'.lean']).splitlines()
        imports=sorted({'.'.join(Path(a).relative_to(b).with_suffix('').parts) for a in paths
                       for b in [upper,named,lower] if Path(a).is_relative_to(b)})
        graph[n]=dict(source=sha(file),physical=len(raw.splitlines()),direct=imports,
                      facets={ext:sha(file.with_suffix(ext)) for ext in ['.olean','.olean.private','.olean.server','.ir']
                              if file.with_suffix(ext).exists()})
    for root in ['ValidatedAdd','NamedValidation']:
        call([sdk/'leanchecker','--fresh',root])
    diagnostic=('import Lean\nopen Lean Elab Command\nrun_elab do\n'
        '  let e ← getEnv\n  let mut c := 0\n  for (n,_) in e.constants.toList do\n'
        '    let some i := e.getModuleIdxFor? n | continue\n'
        '    if ['+','.join('`'+i for i in names)+'].contains e.header.moduleNames[i]! then\n'
        '      let ax ← Lean.collectAxioms n\n      unless ax.all ([``propext,``Quot.sound,``Classical.choice].contains ·) do throwError m!"{n} {ax}"\n'
        '      c := c+1\n  logInfo m!"standard {c}"\n')
    audit={}
    for root in ['ValidatedAdd','NamedValidation','ValidationCases','NamedTrial','Choices','Cost']:
        (upper/'Audit.lean').write_text('import '+root+'\n'+diagnostic)
        audit[root]=call([sdk/'lean','-DwarningAsError=true','Audit.lean']).strip()
    (upper/'Joined.lean').write_text('import Patchelf.Main\nimport ValidatedAdd\nimport NamedValidation\n')
    call([sdk/'lean','-DwarningAsError=true','Joined.lean'])
    b=named/'original'
    for old,new in [('source','common'),('third','separate')]:shutil.copy(b/old,b/new)
    original=(b/'common').read_bytes();table=struct.unpack_from('<Q',original,40)[0]
    def u64(section,field):return struct.unpack_from('<Q',original,table+64*section+field)[0]
    overlap=bytearray(original)
    assert u64(12,32)==45
    struct.pack_into('<Q',overlap,table+12*64+32,46);(b/'overlap').write_bytes(overlap)
    sy=bytearray(original);pos=u64(14,24);assert u64(14,32)==73 and pos+80==u64(15,24)
    struct.pack_into('<Q',sy,table+14*64+32,80);sy[pos+73:pos+80]=b'future\0'
    struct.pack_into('<I',sy,u64(2,24)+2*24,75);(b/'symbol').write_bytes(sy)
    rpath=bytearray((b/'aligned').read_bytes());assert rpath[65248]==29;rpath[65248]=15;(b/'rpath').write_bytes(rpath)
    cases='common overlap aligned alias1 alias0 missing separate partial full rpath'.split()
    def run(n,files):return call([sdk/'lean','-DwarningAsError=true','--run',upper/(n+'.lean'),*files],b)
    outcomes={'value cases':run('ValidationCases',cases),'named cases':run('NamedTrial',cases),
              'counterexamples':run('Choices',['common','symbol']),'files':{n:sha(b/n) for n in cases+['symbol']}}
    (upper/'Run.lean').write_text('import Patchelf.Main\n')
    outputs={}
    for n in ['common','overlap','aligned','alias1','separate','partial']:
        path=b/(n+'.actual');path.write_bytes(b'sentinel');stamp=path.stat().st_mtime_ns
        proc=subprocess.run([sdk/'lean','--run',upper/'Run.lean','--add-rpath','x','--output',path,b/n],
                            cwd=b,env=env,capture_output=True,text=True)
        outputs[n]=[proc.returncode,proc.stdout,proc.stderr,sha(path),stamp==path.stat().st_mtime_ns]
    assert (b/'common.actual').read_bytes()==(b/'out54').read_bytes()
    outcomes['ordinary']=outputs
    def cost(*roots):
        touched=set()
        def visit(n):
            if n not in touched:
                touched.add(n)
                for k in graph[n]['direct']:visit(k)
        for n in roots:visit(n)
        return [len(touched),sum(graph[n]['physical'] for n in touched),sum(len(graph[n]['direct']) for n in touched)]
    costs={k:cost(*v) for k,v in {'Main':['Patchelf.Main'],'original receipt':['StoredSource'],
        'wire only':['StoredWire'],'joined validation':['ValidatedAdd'],'named model and original':['NamedValidation'],
        'Main and joined proofs':['Patchelf.Main','ValidatedAdd','NamedValidation'],
        'Main and all controls':['Patchelf.Main',*OWN]}.items()}
    return dict(product=result['product'],namedSource=sha(NAMED/'verified.json.gz'),wireScript=sha(WIRE),
                cost=costs,modules={n:graph[n] for n in names},audit=audit,controls=outcomes)

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('sdk',type=Path);ap.add_argument('product',type=Path)
    ap.add_argument('--receipt',type=Path,help='write a fresh report to this new file');a=ap.parse_args()
    sys.dont_write_bytecode=True
    with tempfile.TemporaryDirectory(prefix='add-validate-replay-') as temp:
        receipt=replay(a.sdk.resolve(),a.product.resolve(),Path(temp))
    if a.receipt:
        with a.receipt.open('xb') as f:f.write(gzip.compress(json.dumps(receipt,sort_keys=True,indent=1).encode(),mtime=0))
    else:assert receipt==json.load(gzip.open(HERE/'verified.json.gz'))
    print(receipt['audit'],receipt['cost'])
