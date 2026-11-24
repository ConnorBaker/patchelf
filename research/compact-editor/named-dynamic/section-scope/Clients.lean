import Guard
open Editor Editor.Header Editor.Section Editor.Dynamic
open private Image namedPair Image.mk Image.ss Image.ps Image.strtab Image.dynamic Image.load Image.has Image.value image sourcePages effectiveRead require unique from Editor.Dynamic
namespace Previous
private abbrev E := Except String
def symbolOwners (src : ByteArray) : E (Entry × Entry × Option Entry × List Entry) := do
  let v ← image src
  let worlds := sourcePages (Image.ps v) (some ((Image.strtab v),(Image.load v).info))
  let sym ← unique ((Image.ss v).toList.filter (·.kind == 11)) "missing or ambiguous DYNSYM"
  require (sym.info == (Image.dynamic v).info && !((Image.ss v).any fun s => s.kind == 2 && s.info == sym.info))
    "unsupported shared symbol-name pool"
  let names := (← Section.stringTable src (Image.ss v)).file.bytes src
  let named := fun (n : String) => (·.map Entry.base) <$> findOriginal? n.toUTF8 (Image.ss v) names
  require ((← named ".dynstr") == some (Image.strtab v).base) "named and runtime string tables differ"
  let mut version := none
  let mut hashes := []
  for (kind,tag,name) in [(11,6,".dynsym"),(5,4,".hash"),(0x6ffffff6,0x6ffffef5,".gnu.hash"),
      (0x6fffffff,0x6ffffff0,".gnu.version"),(0x6ffffffd,0x6ffffffc,""),(0x6ffffffe,0x6ffffffe,"")] do
    let sections := (Image.ss v).toList.filter (·.kind == kind)
    unless name.isEmpty do
      require ((← named name) == sections.head?.map Entry.base) "named and runtime symbol lookup sections differ"
    if sections.isEmpty && !(Image.has v) tag then continue
    let s ← unique sections "missing or ambiguous symbol lookup section"
    require (s.va == (← (Image.value v) tag) && effectiveRead (Image.ps v) worlds s.file.pos s.va s.file.len)
      "runtime symbol lookup has a different origin"
    if [5,0x6ffffff6,0x6fffffff].contains kind then
      require ((Image.ss v)[s.info]?.any (·.base == sym.base)) "symbol lookup uses another symbol table"
      if kind == 0x6fffffff then version := some s else hashes := s :: hashes
  return (sym,(Image.strtab v),version,hashes)

def originalSections (src : ByteArray) : E (List (Area × ByteArray)) := do
  let v ← image src
  let named ← [".dynamic", ".dynstr"].mapM fun name => do
    return (← entryOriginal src name.toUTF8).file
  return ((Image.dynamic v).file :: (Image.strtab v).file :: named).eraseDups.map fun a => (a,a.bytes src)

def named (src : ByteArray) : E (Header.Entry × Editor.SymbolVersion.Reading) := do
  let t ← Section.rows src false
  let names := (← Section.stringTable src t.2).file.bytes src
  let entry := fun (n : String) => findOriginal n.toUTF8 t names
  let str ← entry ".dynstr"
  let sym ← entry ".dynsym"
  let ver ← entry ".gnu.version"
  let f := Header.format src
  unless sym.kind == 11 && str.kind == 3 && ver.kind == 0x6fffffff do throw "invalid symbol version table"
  let rs ← Dynamic.symbolRows src sym str (some ver) fun i _ n => do
    return (n,← f.read src (ver.file.pos+i*2) 2)
  return (ver,rs)

end Previous

namespace Compare
theorem version_same (b : ByteArray) : SymbolVersion.named b = Previous.named b := by
  cases ht : Section.rows b false with
  | error e => simp [SymbolVersion.named,Previous.named,Section.scope,ht,bind,Except.bind]
  | ok t =>
    cases hs : Section.stringTable b t.2 with
    | error e => simp [SymbolVersion.named,Previous.named,Section.scope,ht,Section.inSections,stringTableHead,hs,bind,Except.bind]
    | ok names =>
      simp only [SymbolVersion.named,Previous.named,Section.scope,ht,Section.inSections,stringTableHead,hs,bind,Except.bind,pure,Except.pure,sameLookup]

theorem symbols_same (b : ByteArray) : Dynamic.symbolOwners b = Previous.symbolOwners b := by
  cases h : image b <;> simp [Dynamic.symbolOwners,Previous.symbolOwners,h,bind,Except.bind,pure,Except.pure]
  rename_i v
  cases sym : unique _ "missing or ambiguous DYNSYM" <;> simp
  rename_i sym
  cases early : require _ "unsupported shared symbol-name pool" <;> simp
  cases st : Section.stringTable b (Image.ss v) <;> simp [Section.inSections,stringTableHead,st,bind,Except.bind,pure,Except.pure]
  rfl

theorem original_same (b : ByteArray) : Dynamic.originalSections b = Previous.originalSections b := by
  cases h : image b <;> simp [Dynamic.originalSections,Previous.originalSections,h,bind,Except.bind,pure,Except.pure]
  rename_i v
  have reqd (n) : Previous.entryOriginal b n = (do (← Section.inSections b (Image.ss v)).lookup n) := by
    rw [← (directory b n).2.2,Section.namedEntry,onImage h]
  cases hs : Section.inSections b (Image.ss v) with
  | error e => simp [reqd,hs,bind,Except.bind]
  | ok sc =>
    simp only [reqd,hs,namedPair,bind,Except.bind,pure,Except.pure,String.toUTF8]
    cases hd : Section.Scope.lookup sc ".dynamic".toByteArray <;> cases ht : Section.Scope.lookup sc ".dynstr".toByteArray <;> rfl
end Compare
