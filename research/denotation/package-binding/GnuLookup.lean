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

private def namedLabels (rows : List (Nat × Option ByteArray)) :=
  rows.filterMap fun (k,n) => n.map (k,·)

def labels (src : ByteArray) : Except String (List (Nat × ByteArray)) :=
  ElfInput.withStrings src fun f ps _ one pool => do return namedLabels (← ElfInput.definitions src f ps pool (← one 0x6ffffffc) (← one 0x6ffffffd))

def ofSlot (s : VersionTransport.Slot) : Option Demand :=
  if s.hash == 0 then some .legacy else s.name.map (.explicit · s.hidden)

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
  let vs := namedLabels (← ElfInput.definitions src f ps pool (← one 0x6ffffffc) (← one 0x6ffffffd))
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

end PackageBinding.GnuProvider
