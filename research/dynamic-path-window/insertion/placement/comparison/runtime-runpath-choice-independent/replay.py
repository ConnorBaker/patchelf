"""Use actual Lean CLI entry points in an isolated directory with relative filenames."""
import argparse, ast, hashlib, json, os, shutil, struct, subprocess, sys, tempfile
from pathlib import Path
from elf_refs import decode

parser = argparse.ArgumentParser()
for name in ['lake', 'mathlib', 'imports', 'source', 'bin', 'out']:
    parser.add_argument('--'+name, type=Path, required=True)
a = parser.parse_args()
here = Path(__file__).resolve().parent
comparison = here.parent
out = Path(tempfile.mkdtemp(prefix="runpath review ",dir=a.out.resolve()))
digest = lambda b: hashlib.sha256(b).hexdigest()
env = {k:v for k,v in os.environ.items() if k in {'PATH','HOME','LANG','LC_ALL','TMPDIR'}}
env['LEAN_PATH'] = str(a.imports.resolve())
lake = a.lake.resolve()
env['LEAN_PATH'] = subprocess.check_output([lake,'env','printenv','LEAN_PATH'],env=env,cwd=a.mathlib.resolve(),text=True).strip()
lean = lake.with_name('lean')
main = a.source.resolve()/'RunpathChoiceMain.lean'
stored = comparison/'installed-pool-path/sources/PoolSlotMain.lean'
fresh = comparison/'single-source-newtext/sources/SingleSourceMain.lean'
def cmd(module, *args):
    r = subprocess.run([lean,'-DmaxHeartbeats=200000','-DwarningAsError=true','--run',module,*args],
                       cwd=out, env=env, capture_output=True,text=True,timeout=120)
    assert 'warning:' not in r.stdout+r.stderr
    return r
def meaning(file):
    r = cmd(main,'read',file)
    assert r.returncode==0, r.stderr
    projected = [[[k,bytes(v).hex()] for k,v in rs] for rs in ast.literal_eval(r.stdout)]
    refs = decode((out/file).read_bytes())[1]
    expect = [[r for r in refs if r[0] in (15,29)], [r for r in refs if r[0] not in (15,29)]]
    assert projected==expect,(file,projected,expect)
    return projected
def dynsym3(data):
    off = struct.unpack_from('<Q',data,40)[0]
    stride,count = struct.unpack_from('<HH',data,58)
    sections = [struct.unpack_from('<IIQQQQIIQQ',data,off+i*stride) for i in range(count)]
    section, = [s for s in sections if s[1]==11]
    name = section[4]+3*section[9]
    index = struct.unpack_from('<I',data,name)[0]
    strings = sections[section[6]]
    raw = data[strings[4]:strings[4]+strings[5]]
    return name,index,raw[index:raw.index(0,index)]
files = {'apt':'83ecc278c77ef74feee5eca0de6c94ca9ca657ac1167eda8c1b4a7a888a08e01',
         'true':'a82c1b5fd392d72148d53992a860224ff3753cb2dc8909e9bdd1620e54ee1b88',
         'bluetooth-sendto':'3d5253cf914dc5fc2f750fa91bd21b4dbb9fce71a7c604a1c26443e6bb9b9124'}
for name,sha in files.items():
    src=a.bin.resolve()/name
    assert digest(src.read_bytes())==sha
    shutil.copyfile(src,out/(name+' input.elf'))
apt=bytearray((out/'apt input.elf').read_bytes())
name_field,old_index,_ = dynsym3(apt)
assert (name_field,old_index)==(768,56)
struct.pack_into('<I',apt,name_field,1693)
(out/'alias input.elf').write_bytes(apt)
cases = [('both','apt','libc.so.6',True,True),('empty','apt','',True,True),
         ('tail','apt','$ORIGIN/lib',False,True),('stored','bluetooth-sendto','$ORIGIN/../lib',True,False),
         ('refused','true','$ORIGIN/lib',False,False),('alias','alias','libc.so.6',True,True)]
report = {'cases':{},'observations':{}}
for case,src,text,can_store,can_alloc in cases:
    source=src+' input.elf'
    before=(out/source).read_bytes()
    old=meaning(source)
    assert old[0]==[]
    want=[[[29,text.encode().hex()]],old[1]]
    selected='stored' if can_store else ('fresh' if can_alloc else None)
    rec=dict(source_sha256=digest(before),request_hex=text.encode().hex(),selected=selected,source=old,branches={})
    for label,mod,expected in [('stored',stored,can_store),('fresh',fresh,can_alloc),('choice',main,bool(selected))]:
        dest=case+' '+label+' output.elf'
        args = [source,dest,'runpath',text] if label=='stored' else ([source,dest,text] if label=='fresh' else ['set',source,dest,text])
        r=cmd(mod,*args)
        assert (r.returncode==0)==expected,(case,label,r)
        row=dict(exit=r.returncode,stdout=r.stdout.strip(),stderr=r.stderr.strip())
        if expected:
            emitted=(out/dest).read_bytes()
            obs=meaning(dest)
            assert obs==want
            row.update(output_sha256=digest(emitted),observation=obs)
            if case=='alias':
                offset,i,actual=dynsym3(emitted)
                assert (offset,i)==(768,1693) and actual==(text.encode() if label=='fresh' else b'')
                row['dynsym3']=[i,actual.hex()]
        else:
            assert not (out/dest).exists()
        rec['branches'][label]=row
    if selected:
        assert rec['branches']['choice']['output_sha256']==rec['branches'][selected]['output_sha256']
        assert rec['branches']['choice']['stdout'].endswith('.'+selected)
    if case in ('both','alias'):
        assert rec['branches']['stored']['output_sha256']!=rec['branches']['fresh']['output_sha256']
    assert (out/source).read_bytes()==before
    report['cases'][case]=rec
    print(case,flush=True)
mut=out/'mutations'
subprocess.run([sys.executable,here/'mutations.py',mut,out/'both stored output.elf'],check=True)
for k,r in json.loads((mut/'independent.json').read_text()).items():
    seen=meaning('mutations/'+k+'.elf')
    assert seen==r['projected']
    report['observations'][k]=r
report['sources']={p.name:digest(p.read_bytes()) for p in [main,stored,fresh]}
(out/'replay.json').write_text(json.dumps(report,indent=2)+'\n')
print(out/'replay.json')
