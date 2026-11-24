import Editor.Dynamic
import Editor.SymbolHash
import Std.Data.HashMap

namespace Editor.SymbolRename

abbrev NameMap := Std.HashMap ByteArray ByteArray
private abbrev E := Except String

def request (renames : NameMap) : Dynamic.Request := fun (r,name) =>
  (r, if r == .symbol then renames.getD name name else name)

/-- Each ordinal retains its complete symbol descriptor after st_name, and its
    version selection. Lookup is checked using the actual hash tables. -/
structure Reading where
  names : Array ByteArray
  descriptors : Array ByteArray
  versions : Option ByteArray
  indices : List SymbolHash.Index
  otherNames : Dynamic.Observations
  deriving DecidableEq

def read (src : ByteArray) : E Reading := do
  let (sym,strings,version,hashes) ← Dynamic.symbolOwners src
  let f := Header.format src
  let width := f.pick 16 24
  let count := sym.file.len/width
  let pool := strings.file.bytes src
  unless (← f.read src (sym.base+f.pick 36 56) f.width) == width && sym.file.len%width == 0 &&
      version.all (fun v => v.file.len == count*2 && (f.read src (v.base+f.pick 36 56) f.width).toOption == some 2) do
    throw "invalid symbol or version stride"
  let mut names := #[]
  let mut descriptors := #[]
  for i in [:count] do
    let p := sym.file.pos+i*width
    names := names.push (← StringPool.lookup pool (← f.read src p 4))
    descriptors := descriptors.push (src.extract (p+4) (p+width))
  let indices ← hashes.mapM fun h => SymbolHash.observe f (h.kind != 5) (h.file.bytes src) names
  return ⟨names,descriptors,version.map (fun v => v.file.bytes src),indices,← Dynamic.observe src⟩

def renamed (r : Reading) (renames : NameMap) : Reading :=
  {r with names := r.names.map (fun n => renames.getD n n), otherNames := r.otherNames.map (request renames)}

private def separated (f : Header.Format) (src wanted : Reading) : E Unit := do
  let mut origins : NameMap := ∅
  let mut versions : Std.HashMap (ByteArray × Nat) Unit := ∅
  for (((name,body),target),i) in ((src.names.zip src.descriptors).zip wanted.names).zipIdx do
    unless (← f.read body (f.pick 10 2) 2) != 0 do continue
    if let some prev := origins[target]? then
      unless prev == name do throw "distinct symbol definitions would acquire the same name"
    origins := origins.insert target name
    if name == target || (← f.read body (f.pick 8 0) 1)/16 == 0 ||
        [1,2].contains ((← f.read body (f.pick 9 1) 1)%4) then continue
    let v ← src.versions.elim (pure 1) fun vs => f.read vs (2*i) 2
    -- The low bits elect a versioned lookup. A clear high bit also
    -- offers the definition to an unversioned lookup.
    for key in (v%32768 :: (if v < 32768 then [32768] else [])) do
      let (already,updated) := versions.containsThenInsert (target,key) ()
      if already then throw "renamed symbol has competing version or default definitions"
      versions := updated

def checked (src : ByteArray) (renames : NameMap) (pageSize : Option Nat) :
    E {out // ∃ old, read src = .ok old ∧ read out = .ok (renamed old renames)} := do
  let ⟨old,source⟩ ← Dynamic.witness (read src)
  let wanted := renamed old renames
  if same : wanted = old then return ⟨src,old,source,source.trans (congrArg Except.ok same.symm)⟩
  unless !renames.contains .empty && wanted.names.all (fun n => !n.data.contains 0) do throw "invalid symbol rename"
  separated (Header.format src) old wanted
  let mid ← Dynamic.edit src (request renames) pageSize
  let (_,_,_,hashes) ← Dynamic.symbolOwners mid
  let writes ← hashes.mapM fun h => do
    let rebuild := if h.kind == 5 then SymbolHash.sysv else SymbolHash.gnu
    return (h,← rebuild (Header.format mid) (h.file.bytes mid) wanted.names)
  let out ← Dynamic.writeHashes mid writes
  let ⟨actual,result⟩ ← Dynamic.witness (read out)
  if h : actual = wanted then return ⟨out,old,source,result.trans (congrArg Except.ok h)⟩
  throw "emitted ELF does not realize requested symbol lookup"

def edit (src : ByteArray) (renames : NameMap) (pageSize : Option Nat := none) : E ByteArray :=
  Subtype.val <$> checked src renames pageSize

theorem edit_reads {src out renames pageSize} (success : edit src renames pageSize = .ok out) :
    ∃ old, read src = .ok old ∧ read out = .ok (renamed old renames) :=
  Dynamic.checkedProperty (checked src renames pageSize) success

theorem edit_unchanged {src old renames pageSize} (source : read src = .ok old)
    (fixed : renamed old renames = old) : edit src renames pageSize = .ok src := by
  simp [edit,checked,Dynamic.witness_ok source,fixed,bind,Except.bind,pure,Except.pure]
  rfl

end Editor.SymbolRename
