import Editor.Dynamic
import Editor.SymbolHash
import Batteries.Tactic.OpenPrivate

namespace VersionedExport
open Editor Header Acquisition
open private mapped unique from Editor.Dynamic
private abbrev E := Except String

private def region (ps : Array Entry) (va size : Nat) : E Area := do
  let (_,off) ← mapped ps ⟨va,size⟩
  unless filePagesWith ps 4096 (fun flags => flags &&& 4 != 0) off va size do throw "unreadable mapped interval"
  return ⟨off,size⟩

/-- Interpret each field demanded by the existing version-chain query at its runtime address. -/
private def fetchMapped (b : ByteArray) (ps : Array Entry) : Acquisition.Query α → E α
  | .done x => pure x
  | .bytes a k => do fetchMapped b ps (k ((← region ps a.pos a.len).bytes b))

private def withStrings (b : ByteArray)
    (read : Format → Array Entry → (Nat → E Nat) → ByteArray → E α) : E α := do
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
  read f ps one pool

/-- The visible, defined versioned function indexed by a singleton AArch64 GNU hash suffix. -/
def observe (b symbol : ByteArray) : E (ByteArray × ByteArray × Nat × Nat) :=
  withStrings b fun f ps one pool => do
    let get := fun addr width => do f.read b (← region ps addr width).pos width
    unless (← f.read b 16 2) == 2 && (← one 11) == 24 do throw "expected ELF64 executable"
    let g ← one 0x6ffffef5
    let ordinal ← get (g+4) 4
    let size := 16 + 8*(← get (g+8) 4) + 4*((← get g 4)+1)
    unless ordinal < b.size/24 do throw "invalid hash suffix"
    let table := (← region ps g size).bytes b
    let names := (Array.replicate ordinal ByteArray.empty).push symbol
    unless (← SymbolHash.observe f true table names) == .gnu (some ordinal) do
      throw "expected one name indexed by GNU hash"
    let s := (← one 6) + 24*ordinal
    let name ← StringPool.lookup pool (← get s 4)
    let shndx ← get (s+6) 2
    unless name == symbol && (← get (s+4) 2) == 0x12 && 0 < shndx && shndx < 0xff00 do
      throw "expected global default defined function"
    let index ← get ((← one 0x6ffffff0) + 2*ordinal) 2
    unless 1 < index && index < 0x8000 do throw "expected visible version"
    let start ← one 0x6ffffffc
    let walk := Versions.chain f start (2^64) (← one 0x6ffffffd) 20 fun p _ => do
      unless (← field f p 2) == 1 do throw "unexpected VERDEF revision"
      if (← field f (p+4) 2) != index then return []
      let aux ← field f (p+12) 4
      unless aux ≥ 20 && aux % 4 == 0 && (← field f (p+2) 2) == 0 do throw "unsupported VERDEF"
      return [(← field f (p+8) 4, ← field f (p+aux) 4)]
    let [(hash, offset)] ← (← fetchMapped b ps walk.run) | throw "missing or duplicate version index"
    let version ← StringPool.lookup pool offset
    unless !version.isEmpty && SymbolHash.sysvHash version == hash do throw "invalid version hash"
    return (name, version, hash, ← get (s+8) 8)
end VersionedExport
