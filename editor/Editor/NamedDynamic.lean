import Editor.Section

namespace Editor.Dynamic
open Header (Entry)
private abbrev E := Except String

def require (ok : Bool) (why : String) : E Unit :=
  if ok then pure () else throw why

abbrev WordRow := Nat × Nat

def Named.cellAt (f : Header.Format) (bytes : ByteArray) (i : Nat) : E WordRow := do
  let s := 2*f.width
  let cell := bytes.extract (i*s) ((i+1)*s)
  return (← f.read cell 0 f.width, ← f.read cell f.width f.width)

def scanWords (f : Header.Format) (bytes : ByteArray) : Nat → Nat → List WordRow → (requireNull : Bool := true) → E (List WordRow)
  | 0, _, acc, strict => if strict then .error "unterminated DYNAMIC" else .ok acc.reverse
  | n+1, i, acc, strict => do
    let r ← Named.cellAt f bytes i
    if r.1 == 0 then return (r::acc).reverse
    scanWords f bytes n (i+1) (r::acc) strict

abbrev namedScope := Section.scope
def namedIn (scope : Section.Scope) (s : String) :=
  scope.lookup s.toUTF8 fun _ => s!"cannot find section '{s}'. The input file is most likely statically linked"

def withNamedInput (src : ByteArray) (noBits : Option α)
    (read : Entry → Entry → ByteArray → E α) : E α := do
  let scope ← namedScope src
  let entry ← namedIn scope ".dynamic"
  if entry.kind == 8 then
    if let some result := noBits then return result
  let dyn := entry.file
  let str ← namedIn scope ".dynstr"
  let strings := str.file
  require (strings.stop ≤ src.size) "data offset extends past file end"
  let pool := strings.bytes src
  require (pool[pool.size-1]? == some 0) "string table is not NUL-terminated"
  let f := Header.format src
  require (dyn.stop ≤ src.size) "data offset extends past file end"
  require (dyn.pos % f.width == 0) "section content is not naturally aligned"
  read entry str pool

def Named.neededInput (src : ByteArray) : E (Header.Format × ByteArray × ByteArray) :=
  withNamedInput src none fun dyn _ pool => pure (Header.format src,dyn.file.bytes src,pool)

abbrev queryWords (f : Header.Format) (dyn : ByteArray) :=
  scanWords f dyn (dyn.size / (2*f.width)) 0 [] false

def queryName (pool : ByteArray) (i : Nat) :=
  (StringPool.lookup pool i).mapError fun _ => "string table index out of bounds"

/-- Each NEEDED line has its own lookup. Earlier lines survive a later invalid offset. -/
def nameLines (wanted : Nat) (pool : ByteArray) (words : List WordRow) : List (E ByteArray) :=
  words.filterMap fun (tag,i) => if tag == wanted then
    some (queryName pool i) else none

abbrev neededNames := nameLines 1

def Named.neededLines (src : ByteArray) : E (List (E ByteArray)) := do
  let (f,dyn,pool) ← Named.neededInput src
  return neededNames pool (← queryWords f dyn)

end Editor.Dynamic
