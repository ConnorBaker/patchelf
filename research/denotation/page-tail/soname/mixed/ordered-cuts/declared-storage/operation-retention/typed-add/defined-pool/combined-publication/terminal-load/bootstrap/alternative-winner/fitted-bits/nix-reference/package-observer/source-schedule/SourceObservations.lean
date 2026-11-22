import Patchelf.CLI.Flags
open Patchelf Elf ClassView

/-- Inspect the original file through the readers reached by an ordinary SET. -/
def originalCounts (src : ByteArray) : Except String (List (String × Nat)) := do
  let some s ← pathNameSource src | throw "no source path roles"
  let os ← osPathPayloads src
  let (_,groups) ← relocationViews src View.i386ProgramRoles fun f a t _ =>
    (t,t.records.isEmpty || a % f.word == 0)
  let versions ← PathVersionNeeds.atSource src s
  let imports ← PathVersionNeeds.importsAt src s versions
  let objects ← MappedPathSet.initialObjectsAt src s
  return [("linked_path_roles",s.linked.size),("mapped_path_roles",(s.worlds.map (·.2.length)).sum),
    ("linked_symbol_tables",s.meaning.symbols.1.size),
    ("mapped_symbol_tables",(s.meaning.symbols.2.flatMap (·.2.map Array.size)).sum),
    ("os_payloads",os.size),("relocation_tables",(groups.map Array.size).sum),
    ("linked_version_demands",(versions.1.map List.length).sum),
    ("mapped_version_demands",(versions.2.flatMap (·.2.map List.length)).sum),
    ("import_bindings",(imports.flatMap (·.2.map Array.size)).sum),
    ("linked_object_values",objects.1.length),
    ("mapped_declared_object_values",(objects.2.flatMap (·.2.map (·.1.length))).sum),
    ("mapped_runtime_object_values",(objects.2.flatMap (·.2.map (·.2.length))).sum)]

def main (args : List String) : IO Unit := do
  for path in args do
    let counts ← IO.ofExcept (originalCounts (← IO.FS.readBinFile path))
    for (key,n) in counts do IO.println s!"{key} {n}"
