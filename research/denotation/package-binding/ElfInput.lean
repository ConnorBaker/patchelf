import PackageBinding
import Editor.Dynamic
import Editor.SearchPath
import Editor.SymbolHash
import Batteries.Tactic.OpenPrivate

/-! A direct AArch64 package view on 4 KiB pages. Path expansion and provider scope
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
def region (ps : Array Entry) (va size : Nat) : E Area := do
  let (_,off) ← mapped ps ⟨va,size⟩
  unless filePagesWith ps 4096 (fun flags => flags &&& 4 != 0) off va size do throw "unreadable mapped interval"
  return ⟨off,size⟩

/-- Interpret each field demanded by the existing version-chain query at its runtime address. -/
def fetchMapped (b : ByteArray) (ps : Array Entry) : Acquisition.Query α → E α
  | .done x => pure x
  | .bytes a k => do fetchMapped b ps (k ((← region ps a.pos a.len).bytes b))

/-- DT_VERSYM supplies one raw halfword per dynamic-symbol ordinal in this 4 KiB process. -/
def versionWord (b : ByteArray) (f : Format) (ps : Array Entry) (base ordinal : Nat) : E Nat := do
  f.read b (← region ps (base+2*ordinal) 2).pos 2

/-- The ordered strong checks retain each header's vn_file. vna_other joins a symbol's VERSYM to its demand. -/
def demands (b pool : ByteArray) (ps : Array Entry) (va count : Nat) := do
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
      let other ← get (word-2) 2
      result := result.push (other &&& 0x7fff, decide (other ≥ 0x8000), flags, owner, name)
  return result.toList

private abbrev Tags := Nat → List Nat
private abbrev FromStrings (α : Type) := Format → Array Entry → Tags → (Nat → E Nat) → ByteArray → E α

def withStrings (b : ByteArray) (use : FromStrings α) : E α := do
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
  use f ps values one pool

private def withSearch (values : Tags) (pool : ByteArray) (use : List Name → DirectPath → E α) := do
  let needed ← (values 1).mapM (StringPool.lookup pool)
  unless needed.all (fun n => !n.isEmpty && !n.data.contains 47) do throw "expected direct dependency names"
  let runpath := (values 29).getLast?
  let idx := runpath.orElse fun _ => (values 15).getLast?
  let paths ← idx.mapM (StringPool.lookup pool)
  use needed ⟨paths.toList.flatMap (SearchPath.components · true),runpath.isNone⟩

/-- Ordered direct dependencies and their effective GNU path, also for an unversioned requester. -/
def dependencies (b : ByteArray) := withStrings b fun _ _ values _ pool =>
  withSearch values pool fun needed dirs => pure (needed,dirs)

private def offer (values : Tags) (pool : ByteArray) : E (Option Name) :=
  (values 14).getLast?.mapM (StringPool.lookup pool)

/-- glibc records the last active DT_SONAME and reads its operand in DT_STRTAB.
[get-dynamic-info.h](https://github.com/bminor/glibc/blob/glibc-2.39/elf/get-dynamic-info.h#L41-L63)
[dl-load.c](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-load.c#L1824-L1848) -/
def soname (b : ByteArray) := withStrings b fun _ _ values _ pool => offer values pool

private def imports {α : Type} [BEq α] (key : Nat → Name → α) (b : ByteArray) (watched : List α)
    (readWord : Format → Array Entry → Nat → Nat → E Nat) :
    FromStrings Package := fun f ps values one pool => withSearch values pool fun needed dirs => do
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
      let slot := (← readWord f ps vers ordinal) &&& 0x7fff
      let (_,hidden,flags,owner,name) ← unique (versions.filter (·.1 == slot)) "unresolved version slot"
      unless slot > 1 && flags == 0 && !name.isEmpty do throw "unsupported import version"
      imports := imports.push (query, Import.mk owner symbol name hidden)
  let observed ← watched.mapM fun n => do
    return (← unique (imports.toList.filter (·.1 == n)) "missing or duplicate watched JUMP_SLOT").2
  return ⟨dirs,observed,needed,
    versions.filterMap fun (_,_,flags,owner,name) => if flags == 0 then some (owner,name) else none⟩
/-- Read a direct package, electing one JUMP_SLOT per watched symbol spelling in observation order. -/
def read (b : ByteArray) (watched : List Name) := withStrings b (imports (fun _ symbol => symbol) b watched (versionWord b))

/-- Read the imports writing the enrolled GOT virtual addresses, including a change to the selected symbol. -/
def readSlotsWith (b : ByteArray) (watched : List Nat) (readWord : Format → Array Entry → Nat → Nat → E Nat) :=
  withStrings b (imports (fun address _ => address) b watched readWord)

def readSlots (b : ByteArray) (watched : List Nat) := readSlotsWith b watched (versionWord b)

/-- Read a DSO's offer and watched demands from a single mapped DYNAMIC table and pool. -/
def offeringSlots (b : ByteArray) (watched : List Nat) := withStrings b fun f ps values one pool => do
  return (← offer values pool, ← imports (fun address _ => address) b watched (versionWord b) f ps values one pool)

end PackageBinding.ElfInput
