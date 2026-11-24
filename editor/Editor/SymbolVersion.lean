import Editor.Dynamic

namespace Editor.SymbolVersion

private abbrev E := Except String
abbrev Reading := Array (ByteArray × Nat)

/-- First named section for each upstream input role. The version belongs to the
    dynamic-symbol ordinal, including undefined imports and hidden versions. -/
def named (src : ByteArray) : E (Header.Entry × Reading) := do
  let t ← Section.rows src false
  let names := (← Section.stringTable src t.2).file.bytes src
  let entry := fun (n : String) => Section.findNamed n.toUTF8 t names
  let str ← entry ".dynstr"
  let sym ← entry ".dynsym"
  let ver ← entry ".gnu.version"
  let f := Header.format src
  unless sym.kind == 11 && str.kind == 3 && ver.kind == 0x6fffffff do throw "invalid symbol version table"
  let rs ← Dynamic.symbolRows src sym str (some ver) fun i _ n => do
    return (n,← f.read src (ver.file.pos+i*2) 2)
  return (ver,rs)

def read (src : ByteArray) : E Reading := Prod.snd <$> named src

def cleared (rs : Reading) (names : List ByteArray) : Reading :=
  rs.map fun (n,v) => (n,if names.contains n then 1 else v)

/-- Encode the halfwords in the same ordinal order as the named dynamic symbols. -/
def encode (f : Header.Format) (rs : Reading) : ByteArray :=
  ⟨rs.flatMap (fun r => (f.encode r.2 2).data)⟩

theorem encode_selected (f : Header.Format) (before after : Reading) (n : ByteArray) (v : Nat)
    (names : List ByteArray) (requested : names.contains n = true) :
    encode f (cleared (before ++ #[(n,v)] ++ after) names) =
      encode f (cleared before names) ++ f.encode 1 2 ++ encode f (cleared after names) := by
  ext1
  simp [encode,cleared,List.contains_iff_mem.mp requested]

private def checked (src : ByteArray) (names : List ByteArray) :
    E {out // ∃ old, read src = .ok old ∧ read out = .ok (cleared old names)} := do
  let ⟨(ver,old),source⟩ ← Dynamic.witness (named src)
  have former : read src = .ok old := by rw [read,source]; rfl
  let want := cleared old names
  if h : want = old then return ⟨src,old,former,former.trans (congrArg Except.ok h.symm)⟩
  let (_,_,runtime,_) ← Dynamic.symbolOwners src
  unless (runtime.map (·.base)) == some ver.base do throw "version read has another runtime owner"
  let f := Header.format src
  let raw := encode f want
  let out ← Dynamic.writeSymbolTables src [(ver,raw)] true
  let ⟨actual,reading⟩ ← Dynamic.witness (read out)
  if h : actual = want then return ⟨out,old,former,reading.trans (congrArg Except.ok h)⟩
  throw "emitted symbol version does not match the request"

def clear (src : ByteArray) (names : List ByteArray) : E ByteArray :=
  if names.isEmpty then .ok src else Subtype.val <$> checked src names

theorem clear_reads {src out names} (nz : names.isEmpty = false) (success : clear src names = .ok out) :
    ∃ old, read src = .ok old ∧ read out = .ok (cleared old names) := by
  apply Dynamic.checkedProperty (checked src names)
  simpa [clear,nz] using success

theorem clear_unchanged {src names ver rs} (original : named src = .ok (ver,rs))
    (fixed : cleared rs names = rs) : clear src names = .ok src := by
  unfold clear
  split
  · rfl
  · simp [checked,Dynamic.witness_ok original,fixed,bind,Except.bind,pure,Except.pure]
    rfl

end Editor.SymbolVersion
