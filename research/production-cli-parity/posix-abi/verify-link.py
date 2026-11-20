"""Check a C-only relink against the actual object paths selected by Lake."""
from pathlib import Path
import hashlib
import json
import shlex
import sys

parent, fixed, combined = [Path(p).resolve() for p in sys.argv[1:]]
def sha(data):
    return hashlib.sha256(data).hexdigest()
def file(path):
    return sha(path.read_bytes())
def digest(mapping):
    return sha(json.dumps(mapping, sort_keys=True, separators=(",", ":")).encode())
def bindings(project):
    build = project/".lake/build"
    command = shlex.split(json.loads((build/"bin/patchelf.trace").read_text())["log"][0]["message"])
    chosen = [Path(s) for s in command if s.endswith((".o.export", "libpatchelf_posix.a"))]
    result = {str(p.relative_to(project)): file(p) for p in chosen}
    assert len(command) > len(result) == len(chosen) > 1
    assert any(p.endswith("GrowEOF.c.o.export") for p in result)
    assert any(p.endswith("libpatchelf_posix.a") for p in result)
    facets = {str(p.relative_to(build)):file(p) for base in [build/"lib/lean", build/"ir"]
              for p in base.rglob("*") if p.is_file() and p.name.endswith(
                  (".olean",".olean.private",".olean.server",".c",".c.o.export"))}
    return result, facets
old, old_facets = bindings(parent)
other, _ = bindings(fixed)
new, new_facets = bindings(combined)
assert old_facets == new_facets
assert old.keys() == new.keys() == other.keys()
changed = [p for p in new if old[p]!=new[p]]
assert changed == [".lake/build/lib/libpatchelf_posix.a"]
native = lambda p: file(p/".lake/build/bin/patchelf")
assert native(parent) != native(combined) == native(fixed)
selected = [changed[0],".lake/build/ir/Patchelf/Elf/GrowEOF.c.o.export"]
print(json.dumps(dict(parent_executable=native(parent), fixed_pre_reduction_executable=native(fixed),
    combined_executable=native(combined), unchanged_compiled_project_facets=len(new_facets),
    unchanged_facets_sha256=digest(new_facets), explicit_project_and_Cli_objects_and_archive=len(new),
    parent_link_bindings_sha256=digest(old),combined_link_bindings_sha256=digest(new),
    pre_reduction_fixed_link_bindings_sha256=digest(other),changed_since_verified_parent=changed,
    selected_bindings={p:dict(parent=old[p],combined=new[p],fixed_pre_reduction=other[p]) for p in selected}),
    indent=2))
