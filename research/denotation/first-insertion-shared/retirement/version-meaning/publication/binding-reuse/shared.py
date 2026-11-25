"""Price the former executable client and keep the package interpreter using the same byte reader."""
import os
from pathlib import Path
import shutil
import subprocess


def check(work, fixtures, historical, models, env):
    here = Path(__file__).resolve().parent
    work.mkdir()
    imports = (here/'Export.lean').read_text()
    # Keep the tag-list parameter for the broader package interpreter. The binding
    # observation uses only the required-single-tag interpretation of that list.
    imports = imports.replace('Format → Array Entry → (Nat → E Nat)', 'Format → Array Entry → (Nat → List Nat) → (Nat → E Nat)')
    imports = imports.replace('  read f ps one pool','  read f ps values one pool').replace(
        'withStrings b fun f ps one pool','withStrings b fun f ps _ one pool')
    (work/'Export.lean').write_text(imports)
    older = models[2].read_text()
    older = older[:older.index('/-- Read a complete file-backed')] + older[older.index('/-- The ordered strong checks'):]
    older = older[:older.index('private def withStrings')] + older[older.index('private def withSearch'):]
    older = older.replace('import Editor.Dynamic','import Export').replace('import Editor.SymbolHash\n','').replace(
                   'open private mapped unique from Editor.Dynamic','open private unique from Editor.Dynamic\nopen private region fetchMapped withStrings from Export')
    (work/'ElfInput.lean').write_text(older)
    prior = historical.read_text()
    shim = 'import ElfInput\n\nabbrev FirstPathDefinition.observe := VersionedExport.observe\n\n'
    adapter = prior[prior.index('def main (args : List String)'):]
    (work/'Definition.lean').write_text(shim+adapter)
    def compile(dir,module,override):
        subprocess.run(['lean','-DwarningAsError=true','-o',module+'.olean',module+'.lean'],cwd=dir,env=override,check=True)
    rooted = env | {'LEAN_PATH':str(work)+os.pathsep+env['LEAN_PATH']}
    for m in ('Export','ElfInput','Definition'): compile(work,m,rooted)
    vanilla = work/'standalone'
    vanilla.mkdir()
    minimal = shim.replace('import ElfInput','import Export')+adapter
    (vanilla/'Definition.lean').write_text(minimal)
    compile(vanilla,'Definition',env|{'LEAN_PATH':str(vanilla)+os.pathsep+env['LEAN_PATH']})
    # Exercise the archived three-file command, including its SysV version-hash collision.
    files = [str(fixtures/f) for f in ('vexe-lld','callback-edited','collision')]
    versions = []
    for directory,override in [(vanilla,env),(work,rooted),(historical.parent,env)]:
        versions.append(subprocess.check_output(['lean','--run','Definition.lean',*files],cwd=directory,env=override,text=True))
    assert len(set(versions)) == 1
    demands = {}
    for label in ('vexe-lld','callback-edited','upstream-edited'):
        obj = fixtures/label
        relocs = subprocess.check_output(['readelf','-Wr',obj],text=True).splitlines()
        row, = [r for r in relocs if 'JUMP_SLOT' in r and 'printf@' in r]
        slot = int(row.split()[0],16)
        args = {'EXPORT_CLIENT':str(obj),'PRINTF_SLOT':str(slot)}
        outputs = [subprocess.check_output(['lean',here/'SharedReads.lean'],cwd=fixtures,env=e|args,text=True)
                   for e in (env,rooted)]
        assert outputs[0] == outputs[1] and '("libc.so.6", "printf", "GLIBC_2.17")' in outputs[0]
        demands[label] = dict(slot=slot,package=outputs[0].strip())
    def size(s): return [len(s.splitlines()),len(s)]
    all_sources = [path.read_bytes() for path in models[:2]]+[(work/(name+'.lean')).read_bytes() for name in ('Export','ElfInput','Definition')]
    return dict(requesters=demands,original_driver=versions[0].splitlines(),broader=sizer(all_sources),standalone_driver=sizer(
        [(here/'Export.lean').read_bytes(),minimal.encode()]),sources={'Export':size(imports.encode()),
        'ElfInput':size(older.encode()),'Definition':size((shim+adapter).encode())})


def sizer(sources):
    return [sum(len(b.splitlines()) for b in sources),sum(map(len,sources))]
