"""Run the same operand and four-option query on the storage-policy variants."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
sys.dont_write_bytecode=True
from check import build, observe, ok, parse, section, FLAG

def check(tools):
    with TemporaryDirectory(prefix='patchelf-soname-policies-') as tmp:
        d=Path(tmp);src=d/'original.so';build(src)
        old=src.read_bytes();pool=parse(old)['.dynstr'];dest=d/'edited.so'
        for label,tool in tools:
            for name in ('package_status',''):
                ok(tool,FLAG,'--set-soname',name,'--set-os-abi','Linux','--set-interpreter','/new/ld','--set-rpath','/q','--output',dest,src)
                idx=observe(dest,name)[2];keep=section(dest.read_bytes(),pool)==section(old,pool)
                print(label,'name',repr(name),'original SONAME ordinal returns',idx,'whole original pool',keep)
                assert idx==({'package_status':165,'':0}[name] if label=='reuse' else 297)
                assert keep==(label in ('upstream','separate') or (label=='append' and bool(name)))
def prepare(mode,editor):
    assert mode in ('reuse','append')
    path=editor/'Editor/Dynamic.lean';s=path.read_text()
    move='(keepPool && refs.any fun r => r.role == .dynamic 14 && (request (r.role,r.name)).2 != r.name)'
    assert s.count(move)==1
    s=s.replace(move,'false')
    if mode=='reuse':
        fresh='nameIndex r.index name (keepPool && r.role == .dynamic 14)'
        assert s.count(fresh)==1
        s=s.replace(fresh,'nameIndex r.index name')
    path.write_text(s)
    path=editor/'Main.lean';s=path.read_text()
    capture='if c.keepOld then retired := some'
    assert s.count(capture)==1
    path.write_text(s.replace(capture,'if false then retired := some'))

if __name__=='__main__':
    if sys.argv[1]=='prepare':
        prepare(sys.argv[2],Path(sys.argv[3]))
    else:
        labels=('upstream','reuse','append','separate')
        check(zip(labels,[Path(x).resolve() for x in sys.argv[1:]],strict=True))
