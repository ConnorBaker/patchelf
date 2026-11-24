"""Compare original file windows, startup values, and an actual private provider."""
import argparse
from contextlib import nullcontext
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory, TemporaryFile

sys.dont_write_bytecode = True
from package import HERE, build
ROOT = HERE.parents[4]
BASE = '5badb5b092b76cadb0567cdb87fc52ea9462b493'
NATIVE = '5adb124afdfe1e9b4afbe4175744665dd86005413ddd37c99c78d66be934f916'
sys.path.insert(0, str(ROOT/'editor/tests'))
from comparison import upstream

def sha(f):
    return hashlib.sha256(f.read_bytes()).hexdigest()

def run(args, env=None):
    return subprocess.check_output(args, env=env)

def live(f, n, bind):
    return json.loads(run([sys.executable, HERE/'guest.py', f, str(n), bind]))

def prepare(d, args):
    lib = args.library
    if lib is None:
        with TemporaryFile() as archive:
            subprocess.run(['git','archive',BASE,'editor'],cwd=ROOT,stdout=archive,check=True)
            archive.seek(0)
            subprocess.run(['tar','xf','-'],cwd=d,stdin=archive,check=True)
        subprocess.run(['lake','build','patchelf'],cwd=d/'editor',check=True,stdout=sys.stderr)
        lib = d/'editor/.lake/build/lib/lean'
    compact = lib.parents[1]/'bin/patchelf'
    assert sha(compact)==NATIVE
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[d,lib])))
    for f in [args.reback, HERE/'Order.lean']:
        shutil.copyfile(f, d/f.name)
        subprocess.run(['lean','-DwarningAsError=true','-o',f.stem+'.olean', f.name],cwd=d,env=env,check=True)
    (d/'Audit.lean').write_text('import Order\n#print axioms OrderedNeeded.order\n#print axioms OrderedNeeded.retains\n')
    subprocess.run(['lean','-o','Audit.olean','Audit.lean'],cwd=d,env=env,check=True,stdout=sys.stderr)
    subprocess.run(['leanchecker','--fresh','Audit'],cwd=d,env=env,check=True)
    return compact, env

def family(d, compact, cpp, env, competing, first):
    d.mkdir()
    src,pos,n,indices = build(d,competing,first)
    data = src.read_bytes()
    before = live(src,n,'now')
    assert live(src,n,'lazy')==before
    old = bytes.fromhex(before['fixed'])
    assert old==data[pos:pos+n] and struct.unpack('<QQ',old[-16:])==(0,133)
    old_needed = [v for tag,v in before['live'] if tag==1]
    operations = [('soname',14,'libnewname.so.1'),('needed',1,'libextra.so')]
    print('source',d.name,sha(src),pos,n,indices,before['active_va'],before['active_mode'],
          before['compiled_strtab_adjusted'],before['compiled_first'],before['called'],flush=True)
    for (op,tag,name),index in zip(operations,indices):
        query = '--print-'+op
        command = '--set-soname' if tag==14 else '--add-needed'
        refused = d/'literal-flag-destination'
        refused.write_bytes(b'original destination')
        attempt = subprocess.run([compact,'--no-clobber-old-sections',command,name,'--output',refused,src],
                                 capture_output=True)
        assert attempt.returncode and b'unsupported or incomplete option --no-clobber-old-sections' in attempt.stderr
        assert refused.read_bytes()==b'original destination'
        for mode in ('bare-cpp','flag','ordinary','terminal','read-only','writable','copy-head','copy-ordered'):
            out = d/(mode+'-'+op+'.so')
            if mode in ('bare-cpp','flag','ordinary'):
                tool = compact if mode=='ordinary' else cpp
                flags = ['--no-clobber-old-sections'] if mode=='flag' else []
                bare = [command,name,'--output',out,src]
                r = subprocess.run([tool,*flags,*bare],capture_output=True)
                r.check_returncode()
                assert not r.stdout
                published = out.read_bytes()
                assert run([tool,*flags,query,*bare])==run([tool,query,src])
                assert out.read_bytes()==published
            elif mode=='copy-head':
                r = subprocess.run(['lean','--run',HERE/'Turn.lean',src,out,str(tag),str(index),name,'head'],env=env,capture_output=True)
                if r.returncode:
                    assert competing and op=='soname'
                    assert b'DYNAMIC prefix changes a retained reader' in r.stderr and not out.exists()
                    print(mode,op,'refused',flush=True)
                    continue
            elif mode=='copy-ordered':
                run(['lean','--run',HERE/'Turn.lean',src,out,str(tag),str(index),name,'ordered'],env)
            else:
                run(['lean','--run',HERE/'Move.lean',src,out,str(tag),str(index),mode],env)
            o=live(out,n,'now')
            assert o==live(out,n,'lazy')
            assert (o['active_va']==before['active_va'])==(mode in ('ordinary','terminal','copy-head','copy-ordered'))
            current = bytes.fromhex(o.pop('fixed'))
            assert current==out.read_bytes()[pos:pos+n]
            old_tag = current[-16:-8]==old[-16:-8]
            old_operand = current[-8:]==old[-8:]
            kept = mode in ('flag','read-only','writable','copy-head','copy-ordered')
            assert (current==old)==kept
            assert (current[:16]==old[:16])==(kept or mode=='terminal' or (mode=='ordinary' and competing and tag==14))
            if mode=='terminal' or (mode=='ordinary' and competing and tag==14): assert not old_tag and not old_operand
            if kept: assert old_tag and old_operand
            needed = [v for t,v in o['live'] if t==1]
            expected = old_needed if tag==14 else (
                old_needed+[name] if mode=='terminal' else [name]+old_needed)
            assert needed==expected
            assert run([compact,'--print-needed',out]).decode().splitlines()==expected
            assert o['loaded_by_soname']==(tag==14)
            if tag==14: assert run([compact,query,out]).decode().splitlines()==[name]
            answer = (17 if competing else None) if tag==14 else (17 if competing and mode=='terminal' else 61)
            assert o['provider']==answer and o['called']==(answer if competing else None)
            if competing and mode in ('terminal','read-only','writable','copy-head','copy-ordered','flag'):
                assert o['compiled_strtab_adjusted']==(-1 if mode=='copy-head' else int(mode in ('terminal','copy-ordered')))
            if competing and mode=='ordinary':
                assert o['compiled_strtab_adjusted']==(1 if tag==14 else -1)
            if first:
                if mode in ('flag','read-only','writable','terminal'):
                    assert o['compiled_first']==before['compiled_first']
                if mode in ('ordinary','copy-ordered'):
                    assert o['compiled_first']==(index if tag==1 else before['compiled_first'])
                if mode=='copy-head' and tag==1:
                    assert o['compiled_first']==index
            if mode in ('flag','terminal','read-only','writable','copy-head','copy-ordered'):
                assert o['raw_strtab_relative']==(mode=='read-only')
                assert o['active_mode']==('rw-p' if mode in ('flag','writable') else 'r--p')
            check = [mode,op,current[:16]==old[:16],old_tag,old_operand,current==old,o['active_va'],
                     o['raw_strtab_relative'],o['active_mode'],o['compiled_strtab_adjusted'],
                     o['compiled_first'],o['called'],o['loaded_by_soname']]
            print(*check,flush=True)
            if mode=='writable' and op=='soname': shutil.copyfile(out,d/'moved-soname.so')
    assert src.read_bytes()==data
    if competing and not first:
        reject_annotations(d,src,pos,n,indices[1],env)
        # With a resident operand equal to the old NULL operand, the changed tag
        # alone distinguishes the stopped source sequence from the new one.
        equal=d/'equal-null.so'
        new=bytearray(data);struct.pack_into('<Q',new,pos+n-8,indices[0]);equal.write_bytes(new)
        out=d/'equal-null-out.so'
        run(['lean','--run',HERE/'Move.lean',equal,out,'14',str(indices[0]),'terminal'],env)
        actual=bytes.fromhex(live(out,n,'now')['fixed'])
        assert actual[:-16]==new[pos:pos+n-16] and actual[-8:]==new[pos+n-8:pos+n]
        assert actual[-16:-8]!=new[pos+n-16:pos+n-8]

def reject_annotations(d,src,pos,n,index,env):
    b=src.read_bytes()
    # Insert a qualifier just before the first dependency, preserving its name.
    for tag,operand in [(0x6ffffdfd,1),(0x7ffffffd,index),(0x7fffffff,index)]:
        x=bytearray(b)
        x[pos+16:pos+16+n]=b[pos:pos+n]
        struct.pack_into('<QQ',x,pos,tag,operand)
        f=d/'qualified.so'; f.write_bytes(x)
        out=d/'refused';out.write_bytes(b'original destination')
        r=subprocess.run(['lean','--run',HERE/'Turn.lean',f,out,'1',str(index),'libextra.so','ordered'],
                         env=env,capture_output=True)
        assert r.returncode and b'positional flags and filter dependencies' in r.stderr
        assert out.read_bytes()==b'original destination'
        if tag==0x6ffffdfd:
            original_next=struct.unpack_from('<QQ',x,pos+16)
            assert original_next[0]==1 and original_next[1]!=index
            print('POSFLAG_1 would select old dependency operand',original_next[1],'and after permutation',index)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--keep',type=Path,help='retain generated fixtures in a new directory')
    ap.add_argument('--library',type=Path,help='use a built release with its verified native binary')
    ap.add_argument('--reback',type=Path,default=HERE.parent/'reback/Reback.lean',help='Reback.lean from the sibling LOAD-backing comparison')
    args=ap.parse_args()
    if args.keep: args.keep.mkdir(parents=True)
    with (nullcontext(args.keep) if args.keep else TemporaryDirectory()) as tmp:
        d=Path(tmp).resolve()
        compact,env=prepare(d,args)
        cpp=upstream(d)
        for label,comp,first in [('plain',False,False),('compiled',True,False),('first',True,True)]:
            family(d/label,compact,cpp,env,comp,first)

if __name__=='__main__': main()
