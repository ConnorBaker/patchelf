import ElfInput
import Editor.SymbolHash

open Editor Header

namespace PackageBinding.GnuProvider

structure Definition where
  ordinal : Nat
  word : Nat
  label : Option ByteArray
  value : Nat

inductive Demand where
  | explicit (version : ByteArray) (hidden : Bool := true)
  | legacy
  | newest

/-- On strong global, visible, versioned function definitions these are the glibc
    version comparisons and its per-object fallback to a single visible version. -/
def winner (rows : List Definition) (demand : Demand) : Option Definition :=
  match demand with
  | .explicit v hidden => rows.find? fun r => r.label.elim (!hidden && r.word < 32768) (· == v)
  | .legacy | .newest =>
    let threshold := match demand with | .legacy => 3 | _ => 2
    (rows.find? (fun r => r.word % 32768 < threshold)).orElse fun _ =>
      match rows.filter (·.word < 32768) with | [r] => some r | _ => none

/-- Recover the provider's actual VERDEF index, hash and primary name. -/
private def definitions (src : ByteArray) (f : Format) (ps : Array Entry) (pool : ByteArray) (base count : Nat) := do
  (← ElfInput.fetchMapped src ps (Versions.chain f base (2^64) count 20 fun base limit => do
    unless (← Acquisition.field f base 2) == 1 do throw "invalid VERDEF revision"
    if (← Acquisition.field f (base+2) 2) &&& 1 != 0 then return []
    let aux ← Acquisition.field f (base+12) 4
    unless aux ≥ 20 && base+aux+4 ≤ limit do throw "invalid primary Verdaux name"
    let label ← liftExcept (StringPool.lookup pool (← Acquisition.field f (base+aux) 4))
    unless SymbolHash.sysvHash label != 0 && (← Acquisition.field f (base+8) 4) == SymbolHash.sysvHash label do throw "invalid VERDEF hash"
    return [((← Acquisition.field f (base+4) 2) &&& 0x7fff, label)]).run)

def labels (src : ByteArray) : Except String (List (Nat × ByteArray)) :=
  ElfInput.withStrings src fun f ps _ one pool => do definitions src f ps pool (← one 0x6ffffffc) (← one 0x6ffffffd)

/-- The existing wire fixed point licenses the original GNU suffix order. -/
def read (src : ByteArray) (watched : List ByteArray) : Except String (List (ByteArray × Definition)) := ElfInput.withStrings src fun f ps values one pool => do
  let (_,ss) ← Section.rows src false
  let sectionAt := fun kind tag => do
    let [s] := ss.toList.filter (·.kind == kind) | throw "expected one declared table extent"
    let va ← one tag
    unless s.va == va && (← ElfInput.region ps va s.file.len) == s.file do throw "declared runtime bounds differ"
    return s
  let sym ← sectionAt 11 6
  let hash ← sectionAt 0x6ffffff6 0x6ffffef5
  unless (values 4).isEmpty && (← one 11) == 24 && (← f.read src (sym.base+56) 8) == 24 &&
    sym.file.len%24 == 0 && (ss[hash.info]?.map Entry.base) == some sym.base do throw "expected GNU DYNSYM"
  let names ← (Array.range (sym.file.len/24)).mapM fun i => do
    StringPool.lookup pool (← f.read src (sym.file.pos+24*i) 4)
  let .gnu (some first) ← SymbolHash.observe f true (hash.file.bytes src) names | throw "expected nonempty GNU-only index"
  let vers ← one 0x6ffffff0
  let vs ← definitions src f ps pool (← one 0x6ffffffc) (← one 0x6ffffffd)
  let mut proposals := #[]
  for i in [first:names.size] do
    let name := names[i]!
    if !watched.contains name then continue
    let d := sym.file.pos+24*i
    let value ← f.read src (d+8) 8
    let sectionIndex ← f.read src (d+6) 2
    unless (← f.read src (d+4) 1) == 18 && (← f.read src (d+5) 1) % 4 == 0 &&
      0 < sectionIndex && sectionIndex < 0xff00 && value != 0 do throw "outside ordinary strong functions"
    let word ← ElfInput.versionWord src f ps vers i
    let k := word % 32768
    let label ← if k == 1 then pure none else do
      let [(_,v)] := vs.filter (·.1 == k) | throw "ambiguous or missing version slot"
      unless k ≥ 2 do throw "reserved provider version slot"
      pure (some v)
    proposals := proposals.push (name,⟨i,word,label,value⟩)
  return proposals.toList

def named (entries : List (ByteArray × Definition)) (s : ByteArray) :=
  entries.filterMap fun (name,row) => if name == s then some row else none

def definition (entries : List (Name × Definition)) (i : Import) :=
  (winner (named entries i.symbol) (.explicit i.version i.hidden)).map Definition.value

/-- The requester has one dependency reached through one directory and the watched providers
    share their advertised versions. Both files must acquire every demanded function. -/
private def comparePair (p q : Package) (src dst : ByteArray) (σ : Name → Name) := do
  let [owner] := p.needed | throw "expected one direct dependency"
  let [dir] := p.path.dirs | throw "expected one embedded directory"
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
    definition := fun _ => definition before }
  let d := fun (_ : Nat) => definition after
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
