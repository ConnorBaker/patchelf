"""Check the integrated package edit, source-resource implication and predecessor inclusion."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import struct
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = Path(subprocess.check_output(['git', '-C', here, 'rev-parse', '--show-toplevel'], text=True).strip())
release = 'd68ff953a'
old = 'a8fd32b81'
native = '7293f1f546c5ef97438e92c0716a68a9a69aa060442cff5608634c6f19e008c5'
package = Path('/nix/store/zvxyqygyq8wacqgyy2qa7pn19n5iz3pn-patchelf-0.19.2/bin/patchelf')
qemu = '/nix/store/0pdc1hrqm1hiyw25cxjas2mx10sinry8-qemu-for-vm-tests-11.1.2/bin/qemu-x86_64'
strip = '/nix/store/9g7iaik7wkjwlaiyl7ls61pf6q9f98sf-binutils-2.46/bin/strip'
clang = '/nix/store/5awl51qrkkasb1blic7b5pbk8va1d0l4-clang-21.1.8/bin/clang'
ld = '/nix/store/6i3iq0f0rmqjv0pav50hb17y2k4bjbsc-lld-22.1.8/bin/ld.lld'
includes = '/nix/store/9nhrjcichkgxyb5d0sg3ikvxh7aad4ay-glibc-2.44/include'
first_digests = ['70f6a0f6a313dffae512facabdd3721d5405ba60e6167f9dadac40ac55a17a2c',
                 '7bc796b4a21e50ca76f74fab8061db577916a3cbe1be9e8c988db17a2ffed634']
def run(*args, **kw):
    result = subprocess.run(args, capture_output=True, **kw)
    if result.returncode:
        sys.stderr.buffer.write(result.stdout + result.stderr)
        result.check_returncode()
    return result

def git_file(ref, name):
    return run('git', '-C', repo, 'show', ref+':editor/'+name).stdout

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def bind(editor):
    names = run('git','-C',repo,'ls-tree','-r','--name-only',release,'editor').stdout.decode().splitlines()
    for name in names:
        if name.endswith(('.lean','.cpp')) or Path(name).name in ('lean-toolchain','lakefile.toml','lake-manifest.json'):
            assert (editor.parent/name).read_bytes() == git_file(release,name.removeprefix('editor/')), name
    expected=json.loads((here/'receipt.json').read_text())['compiler_facets']
    for root,group in expected.items():
        digest=hashlib.sha256()
        for file in group['files']:
            facet=editor/root/file
            digest.update(file.encode()+b'\0'+hashlib.sha256(facet.read_bytes()).digest())
        assert digest.hexdigest()==group['sha256'],root
    binary=editor/'.lake/build/bin/patchelf'
    assert sha(binary)==native
    return binary

def prove(w,editor,kernel):
    # Reuse the complete original allocator source. No persistent source duplicate.
    src=git_file(old,'Editor/Dynamic.lean').decode()
    prev=src[src.index('def freshPlace ('):src.index('private def Image.placementReads')]
    (w/'Admission.lean').write_text((here/'opens.inc').read_text()+prev.replace('def freshPlace (','def former (')+(here/'admission.inc').read_text())
    # Both wrappers are bound to the exact preceding source and the current actual place by rfl.
    previous=src[src.index('private def place ('):src.index('/-- Only the ELF readers')]
    priorCall='freshPlace src pool v.ps v.ss v.metadata memory spans v.strtab.alignment pageSize (keepSectionResidue := useResidue)'
    assert previous.count(priorCall)==1
    plan=previous.replace('private def place (v : Image)','def plan (allocate : MemorySupport → List Area → Bool → E (Nat × Nat × Writes)) (v : Image)').replace(' (pageSize : Option Nat)','').replace(priorCall,'allocate memory spans useResidue')
    former=previous.replace('private def place (','def formerPlace (').replace('freshPlace','former')
    def projections(body):
        body=body.replace('v.placementReads src','Image.placementReads v src')
        for key in ['load','pool','ps','ss','metadata','strtab']:
            body=body.replace('v.'+key,'(Image.'+key+' v)')
        return body
    (w/'Winner.lean').write_text((here/'winner.inc').read_text().replace('{{plan}}',projections(plan)).replace('{{formerPlace}}',projections(former)))
    # Connect the source lemma to the exact current loop, including its order and errors.
    cur=git_file(release,'Editor/Dynamic.lean').decode()
    loop=cur[cur.index('  for (area,va) in [(Area.mk 0 f.headerSize,base)'):cur.index('  let strAlign :=',cur.index('  for (area,va) in [(Area.mk 0 f.headerSize,base)'))]
    src=(here/'Origin.lean').read_text()+'''
namespace Editor.Dynamic
open Header (Entry Area)
open private require unique mapped E from Editor.Dynamic
def pinnedLoop (f : Header.Format) (ps : Array Entry) (base phtVA : Nat) (pht : Area) : E Unit := do
  let loads := ps.toList.filter (·.kind == 1)
'''+loop+'''
theorem Origin.accepted {f : Header.Format} (h : Origin ps ⟨0,f.headerSize⟩ base first) (l : Origin ps pht va owner) :
    pinnedLoop f ps base va pht = .ok () := by
  simp only [pinnedLoop,List.forIn_cons,List.forIn_nil,mapped,h.fileOnly,h.memoryOnly,l.fileOnly,l.memoryOnly,unique,
    h.initialized,h.fits,h.fileCovered,h.read,h.same,h.pages,l.initialized,l.fits,l.fileCovered,l.read,l.same,l.pages,
    bind,Except.bind,pure,Except.pure] <;> simp [require,pure,Except.pure]
#print axioms Origin.accepted
end Editor.Dynamic
'''
    (w/'Origin.lean').write_text(src)
    shutil.copyfile(here/'Resources.lean',w/'Resources.lean')
    env = dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[w,editor/'.lake/build/lib/lean',editor/'proofs/.lake/packages/batteries/.lake/build/lib/lean'])))
    hashes=json.loads((here/'receipt.json').read_text())['proof_source_digests']
    for file,digest in hashes.items():
        assert sha(w/file)==digest,file
    for module in ('Admission','Origin','Resources','Winner'):
        print(run('lean','-DwarningAsError=true','-o',module+'.olean',module+'.lean',cwd=w,env=env).stdout.decode(),end='')
        if kernel and module in ('Origin','Winner'):
            run('leanchecker','--fresh',module,cwd=w,env=env)
    return env

def packages(w,editor,binary,env):
    sys.path.insert(0,str(editor/'tests'))
    import comparison as c
    import program_headers
    guest=w/'native';guest.mkdir()
    for where,name,value in [('old',c.OLD,17),('new',c.NEW,29)]:
        (guest/where).mkdir()
        c.library(guest/where/name,f'int package_value(void) {{ return {value}; }}',f'-Wl,-soname,{name}')
    program_headers.check(binary,guest,c.run,c.readelf,c.dynamic,c.OLD,c.NEW)
    print('Native PIE and PT_PHDR-absent executable: provider 17→29 and withdrawal')
    observer=w/'observe.so'
    run(clang,'--target=x86_64-linux-gnu','-nostdlib','-shared','-fPIC','-isystem',includes,'-fuse-ld='+ld,here/'guest.c','-o',observer)
    def live(file):
        r=run(qemu,'-E','PACKAGE_EXE='+str(file),'-E','LD_PRELOAD='+str(observer),file,'--version')
        assert r.stdout == b'patchelf 0.19.2\n'
        return r.stderr.decode().strip()
    base=run(binary,'--print-rpath',package).stdout.rstrip(b'\n')
    def path(n): return base+(b':/unused'*n)[:n-len(base)]
    for page,digest in zip((8192,65536),first_digests):
        first=w/str(page)
        run(binary,'--page-size',str(page),'--set-rpath',path(800),'--output',first,package)
        run(qemu,strip,first)
        assert sha(first)==digest
        print(live(first))
        old_bytes=first.read_bytes()
        off=struct.unpack_from('<Q',old_bytes,32)[0]
        stride,count=struct.unpack_from('<HH',old_bytes,54)
        for length in (1600,16000):
            name=w/'target';name.write_bytes(path(length))
            resources=run('lean','--run','Resources.lean',first,name,cwd=w,env=env).stdout.decode().splitlines()
            assert resources[2].startswith('accept(') and resources[3]=='a relocation writes the old or new active program table'
            assert resources[4:]==[resources[2],resources[2]]
            print(*resources,sep='\n')
            result=[]
            for printed in (False,True):
                f=w/('printed' if printed else 'bare');shutil.copy2(first,f)
                r=run(binary,*(['--print-rpath'] if printed else []),'--set-rpath',path(length),f)
                assert r.stdout==(path(800)+b'\n' if printed else b'')
                assert run(binary,'--print-rpath',f).stdout==path(length)+b'\n'
                assert f.read_bytes()[off:off+stride*count]==old_bytes[off:off+stride*count]
                result.append(sha(f))
            assert result[0]==result[1]
            print(page,length,result[0],live(f))

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('editor',type=Path,help='built d68ff953a archive with lake -d proofs build Audit')
    a.add_argument('--kernel',action='store_true',help='also fresh-check both research proof modules and the public Audit')
    a.add_argument('--stock-native',type=Path,help='also verify the actual dcf73c108 binary on the same packages')
    args=a.parse_args();editor=args.editor.resolve()
    binary=bind(editor)
    with tempfile.TemporaryDirectory(prefix='active-pht-replay-') as tmp:
        w=Path(tmp);env=prove(w,editor,args.kernel);packages(w,editor,binary,env)
        if args.stock_native:
            assert sha(args.stock_native)=='291f10ad59bb264f1547c0df057ac55dfcd760dfb35943791dd58d06286b24fa'
            again=w/'stock';again.mkdir()
            shutil.copyfile(w/'Resources.lean',again/'Resources.lean')
            packages(again,editor,args.stock_native.resolve(),env)
    if args.kernel: run('lake','-d','proofs','env','leanchecker','--fresh','Audit',cwd=editor)
