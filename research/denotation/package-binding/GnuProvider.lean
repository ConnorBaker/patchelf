import ElfInput
import Editor.SymbolRename

open Editor
open private Editor.Dynamic.image Editor.Dynamic.Image.operandTable Editor.Dynamic.Image.pool from Editor.Dynamic

namespace PackageBinding.GnuProvider

structure Definition where
  ordinal : Nat
  word : Nat
  label : ByteArray
  value : Nat

inductive Demand where
  | explicit (version : ByteArray)
  | legacy
  | newest

/-- On strong global, visible, versioned function definitions these are the glibc
    version comparisons and its per-object fallback to a single visible version. -/
def winner (rows : List Definition) (demand : Demand) : Option Definition :=
  match demand with
  | .explicit v => rows.find? (·.label == v)
  | .legacy | .newest =>
    let threshold := match demand with | .legacy => 3 | _ => 2
    (rows.find? (fun r => r.word % 32768 < threshold)).orElse fun _ =>
      match rows.filter (·.word < 32768) with | [r] => some r | _ => none

/-- Recover the provider's actual VERDEF index, hash and primary name. -/
def labels (src : ByteArray) : Except String (List (Nat × ByteArray)) := do
  let f := Header.format src
  let v ← Editor.Dynamic.image src
  let some (s,n) ← (Editor.Dynamic.Image.operandTable v src f 0x6ffffffd 0x6ffffffc 0x6ffffffd).run.run src | throw "missing VERDEF"
  (Versions.chain f s.file.pos s.file.stop n 20 fun base limit => do
    unless (← Acquisition.field f base 2) == 1 do throw "invalid VERDEF revision"
    if (← Acquisition.field f (base+2) 2) &&& 1 != 0 then return []
    let aux ← Acquisition.field f (base+12) 4
    unless aux ≥ 20 && base+aux+4 ≤ limit do throw "invalid primary Verdaux name"
    let label ← liftExcept (StringPool.lookup (Editor.Dynamic.Image.pool v) (← Acquisition.field f (base+aux) 4))
    unless SymbolHash.sysvHash label != 0 && (← Acquisition.field f (base+8) 4) == SymbolHash.sysvHash label do throw "invalid VERDEF hash"
    return [((← Acquisition.field f (base+4) 2) &&& 0x7fff, label)]).run.run src

/-- The existing wire fixed point licenses the original GNU suffix order. -/
def read (src : ByteArray) (watched : List ByteArray) : Except String (List (ByteArray × Definition)) := do
  let f := Header.format src
  unless f.wide && !f.big && (← f.read src 18 2) == 183 do throw "expected little-endian AArch64 ELF64"
  let r ← SymbolRename.read src
  let [.gnu (some first)] := r.indices | throw "expected nonempty GNU-only index"
  let some words := r.versions | throw "expected versioned symbols"
  let vs ← labels src
  let mut proposals := #[]
  for i in [first:r.names.size] do
    let name := r.names[i]!
    if !watched.contains name then continue
    let d := r.descriptors[i]!
    let value ← f.read d 4 8
    let sectionIndex ← f.read d 2 2
    unless (← f.read d 0 1) == 18 && (← f.read d 1 1) % 4 == 0 &&
      0 < sectionIndex && sectionIndex < 0xff00 && value != 0 do throw "outside ordinary strong functions"
    let word ← f.read words (2*i) 2
    let [(k,label)] := vs.filter (·.1 == word%32768) | throw "ambiguous or missing version slot"
    unless k ≥ 2 do throw "outside named provider version slots"
    proposals := proposals.push (name,⟨i,word,label,value⟩)
  return proposals.toList

def named (entries : List (ByteArray × Definition)) (s : ByteArray) :=
  entries.filterMap fun (name,row) => if name == s then some row else none

private def extracted (entries : List (ByteArray × Definition)) (_ : Nat) (s v : Name) :=
  (winner (named entries s) (.explicit v)).map Definition.value

/-- The requester has one dependency reached through one directory and the watched providers
    share their advertised versions. Both files must acquire every demanded function. -/
private def comparePair (p q : Package) (src dst : ByteArray) (σ : Name → Name) := do
  let [owner] := p.needed | throw "expected one direct dependency"
  let [dir] := p.runpath | throw "expected one RUNPATH component"
  let vs ← labels src
  unless vs == (← labels dst) && (← ElfInput.soname src) == some owner &&
      (← ElfInput.soname dst) == some owner && renameSymbols σ p == q do throw "package context differs"
  let watched := (p.imports ++ q.imports).map Import.symbol
  let before ← read src watched
  let after ← read dst watched
  let w : World Nat Nat := {
    before := [], after := [], object := id, scope := (·.map Prod.snd)
    openAt := fun d k => if d == dir && k == owner then some 0 else none
    advertises := fun _ v => vs.any fun (_,label) => v == label
    definition := extracted before }
  let d := extracted after
  letI : Decidable (SymbolCorrespondence w p σ d) := by unfold SymbolCorrespondence; infer_instance
  let certified : Option (PLift (interpret w p = interpret {w with definition := d} (renameSymbols σ p))) :=
    if h : SymbolCorrespondence w p σ d then some ⟨interpret_renameSymbols w p σ d h⟩ else none
  unless certified.isSome do throw "consulted definitions disagree"
  return (interpret w p, interpret {w with definition := d} q)

end PackageBinding.GnuProvider
open PackageBinding PackageBinding.GnuProvider

def main (args : List String) : IO Unit := do
  match args with
  | ["pair", oldClient, newClient, oldProvider, newProvider, old, new, x, y, legacy] =>
    let some sites := [x,y].mapM String.toNat? | throw (IO.userError "invalid original GOT slots")
    let request := fun file => do return ← IO.ofExcept (ElfInput.readSlots (← IO.FS.readBinFile file) sites)
    let (a,b) ← IO.ofExcept (comparePair (← request oldClient) (← request newClient)
      (← IO.FS.readBinFile oldProvider) (← IO.FS.readBinFile newProvider)
      (fun k => if k == old.toUTF8 then new.toUTF8 else k))
    IO.println (repr a)
    IO.println (repr b)
    let .error why := ElfInput.readSlots (← IO.FS.readBinFile legacy) [sites.head!] |
      throw (IO.userError "versionless client entered the direct versioned requester model")
    IO.println why
  | file :: names =>
    let entries ← IO.ofExcept (read (← IO.FS.readBinFile file) (names.map String.toUTF8))
    for n in names do
      let rs := named entries n.toUTF8
      let modes := [Demand.legacy,.newest,.explicit "V1".toUTF8,.explicit "V2".toUTF8]
      IO.println (String.intercalate " " (modes.map fun m => ((winner rs m).map (toString ·.ordinal)).getD "-"))
  | _ => throw (IO.userError "expected a GNU provider and watched spellings")
