import PackageBinding
import Editor.Dynamic
import Editor.SearchPath
import Editor.SymbolHash
import Batteries.Tactic.OpenPrivate

/-! A direct AArch64 package view on 4 KiB pages. RUNPATH expansion and provider scope
come from the supplied world. Call-site enrollment supplies the destination of a working
GOT read. This view reads relocation demands, leaving actual code and other relocations
to the caller. The GNU version-chain interpreter reads only the individual mapped fields.
[ELF dynamic tags](https://gabi.xinuos.com/elf/08-dynamic.html) ·
[AArch64 eager PLT relocation](https://github.com/bminor/glibc/blob/glibc-2.39/sysdeps/aarch64/dl-machine.h#L178-L183) -/
namespace PackageBinding.ElfInput
open Editor Header
open private mapped unique from Editor.Dynamic
private abbrev E := Except String

/-- Read a complete file-backed virtual interval in the 4 KiB runtime mapping. -/
private def region (ps : Array Entry) (va size : Nat) : E Area := do
  let (_,off) ← mapped ps ⟨va,size⟩
  unless filePagesWith ps 4096 (fun flags => flags &&& 4 != 0) off va size do throw "unreadable mapped interval"
  return ⟨off,size⟩

/-- Interpret each field demanded by the existing version-chain query at its runtime address. -/
private def fetchMapped (b : ByteArray) (ps : Array Entry) : Acquisition.Query α → E α
  | .done x => pure x
  | .bytes a k => do fetchMapped b ps (k ((← region ps a.pos a.len).bytes b))

/-- The ordered strong checks retain each header's vn_file. vna_other joins a symbol's VERSYM to its demand. -/
private def demands (b pool : ByteArray) (ps : Array Entry) (va count : Nat) := do
  let f := format b
  let rows ← (← fetchMapped b ps (Versions.wordQuery f (2^64) va (2^64-va) count false).run)
  let get := fun addr n => do f.read b (← region ps addr n).pos n
  let mut owner := ByteArray.empty
  let mut result := #[]
  for (file,word,index) in rows do
    let name ← StringPool.lookup pool index
    if file then owner := name else
      let flags ← get (word-4) 2
      let hash := SymbolHash.sysvHash name
      unless !owner.isEmpty && (flags == 0 || flags == 2) && hash != 0 && (← get (word-8) 4) == hash do
        throw "unsupported version requirement"
      result := result.push ((← get (word-2) 2) &&& 0x7fff, flags, owner, name)
  return result.toList

private def readBy {α : Type} [BEq α] (key : Nat → Name → α) (b : ByteArray) (watched : List α) : E Package := do
  let f := format b
  let (_,ps) ← Section.rows b true
  unless f.wide && !f.big && (← f.read b 18 2) == 183 && compatible ps 4096 do throw "outside AArch64 ELF64 profile"
  let dyn ← unique (ps.toList.filter (·.kind == 2)) "ambiguous PT_DYNAMIC"
  let table ← region ps dyn.va dyn.file.len
  unless table == dyn.file do throw "PT_DYNAMIC file and runtime views differ"
  let rows ← Dynamic.wordsIn f (table.bytes b)
  let values := fun (tag : Nat) => rows.filterMap fun (k,x) => if k == tag then some x else none
  let one := fun t => unique (values t) "missing or duplicate dynamic tag"
  let pool := (← region ps (← one 5) (← one 10)).bytes b
  let needed ← (values 1).mapM (StringPool.lookup pool)
  unless needed.all (fun n => !n.isEmpty && !n.data.contains 47) &&
    (values 15).isEmpty && (values 29).length ≤ 1 do throw "outside direct RUNPATH profile"
  let paths ← (values 29).mapM (StringPool.lookup pool)
  let versions ← demands b pool ps (← one 0x6ffffffe) (← one 0x6fffffff)
  unless (← one 11) == 24 && (← one 20) == 7 do throw "unsupported symbol or PLT relocation stride"
  let syms ← one 6
  let vers ← one 0x6ffffff0
  let plt ← region ps (← one 23) (← one 2)
  unless plt.len % 24 == 0 do throw "truncated PLT RELA"
  let mut imports := #[]
  for i in [:plt.len/24] do
    let info ← f.read b (plt.pos+24*i+8) 8
    unless info % 2^32 == 1026 do throw "unsupported PLT relocation"
    let ordinal := info / 2^32
    let sym ← region ps (syms + ordinal*24) 24
    let symbol ← StringPool.lookup pool (← f.read b sym.pos 4)
    let query := key (← f.read b (plt.pos+24*i) 8) symbol
    if watched.contains query then
      unless (← f.read b (plt.pos+24*i+16) 8) == 0 do throw "unsupported nonzero PLT addend"
      unless (← f.read b (sym.pos+4) 4) == 0x12 do throw "expected undefined default global function"
      let slot ← f.read b (← region ps (vers+2*ordinal) 2).pos 2
      let (_,flags,owner,name) ← unique (versions.filter (·.1 == slot)) "unresolved version slot"
      unless slot > 1 && flags == 0 && !name.isEmpty do throw "unsupported import version"
      imports := imports.push (query, Import.mk owner symbol name)
  let observed ← watched.mapM fun n => do
    return (← unique (imports.toList.filter (·.1 == n)) "missing or duplicate watched JUMP_SLOT").2
  return ⟨paths.flatMap (SearchPath.components · true),observed,needed,
    versions.filterMap fun (_,flags,owner,name) => if flags == 0 then some (owner,name) else none⟩
/-- Read a direct RUNPATH package, electing one JUMP_SLOT per watched symbol spelling in observation order. -/
def read := readBy (fun _ symbol => symbol)

/-- Read the imports writing the enrolled GOT virtual addresses, including a change to the selected symbol. -/
def readSlots := readBy (fun address _ => address)

end PackageBinding.ElfInput
