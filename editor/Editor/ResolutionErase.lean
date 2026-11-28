import Editor.ResolutionView

namespace Editor.ResolutionNote
open Header (Area Entry Format Writes emit)

private def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def encode (f : Format) (desc : ByteArray) : ByteArray :=
  f.encode owner.size 4 ++ f.encode desc.size 4 ++ f.encode noteType 4 ++
  owner ++ zeros (aligned owner.size 4-owner.size) ++ desc ++ zeros (aligned desc.size 4-desc.size)

/-- Consumers of a section index include link fields, relocation targets, symbol
    definitions and the member indices of SHT_GROUP/SHT_SYMTAB_SHNDX. -/
private def unreferenced (f : Format) (src : ByteArray) (ss : Array Entry) (index : Nat) : E Bool := do
  if (← f.read src (f.pick 50 62) 2) == index then return false
  for r in ss do
    if (← f.read src (r.base+f.pick 24 40) 4) == index then return false
    let flags ← f.read src (r.base+8) f.width
    if ([4,9].contains r.kind || flags &&& 0x40 != 0) && (← f.read src (r.base+f.pick 28 44) 4) == index then return false
    if [2,11,17,18].contains r.kind then
      let sym := r.kind == 2 || r.kind == 11
      let n := if sym then f.pick 16 24 else 4
      unless r.file.len%n == 0 && (← f.read src (r.base+f.pick 36 56) f.width) == n do return false
      for j in [(if r.kind == 17 then 1 else 0):r.file.len/n] do
        let k := r.file.pos+j*n
        if (← f.read src (if sym then k+f.pick 14 6 else k) (if sym then 2 else 4)) == index then return false
  return true

/-- Keep the original section ordinals. The last cache section can be removed
    outright; a cache in the middle leaves a null section at that ordinal. -/
def erasure (storage : Array Entry → Array Entry → List Area → E (List Area)) (src : ByteArray) : E (Writes × List Area) := do
  let some s ← Section.named? src sectionName | do
    unless (← inspect src).runtime.isEmpty do throw "unnamed runtime resolution note"
    return ([],[])
  let f := Header.format src
  let ((pt,ps),(st,ss)) ← Header.readDirectory src
  unless [Area.mk 0 f.headerSize,pt,st].all (!s.file.overlaps ·) &&
    (← unreferenced f src ss ((s.base-st.pos)/f.stride false)) do throw "cache section has another owner"
  let mut ws : Writes := [(s.file.pos,zeros s.file.len),(s.base,zeros (f.stride false))]
  if s.base+f.stride false == st.stop then ws := (f.pick 48 60,f.encode (ss.size-1) 2) :: ws
  let foreign := (ss.toList.filter (fun t => t.kind != 8 && t.base != s.base)).map (·.file)
  for p in ps do
    if !p.file.overlaps s.file then continue
    if p.kind == 1 then continue
    unless p.kind == 4 && p.file.covers s.file && p.file.stop == s.file.stop && p.file.len == p.extent do
      throw "cache shares another program payload"
    let n := s.file.pos-p.file.pos
    let bytes := s.file.bytes src
    let some d := (scan f bytes 4).1.head? | throw "cache would truncate a foreign note"
    unless encode f d == bytes && (← mappedNotes src ps p).all (fun b =>
      b.extract n b.size == bytes && (scan f (b.extract 0 n) p.alignment).2 == n) do
      throw "cache would truncate a foreign note"
    ws := (if n == 0 then [(p.base,zeros (f.stride true))] else
      [f.putWord p.base (f.rowSize true) n,f.putWord p.base f.memorySize n]) ++ ws
  let obs ← storage ps ss (ws.map fun (pos,raw) => ⟨pos,raw.size⟩)
  unless Header.preserves src (obs++foreign) ws do throw "cache storage has another reader"
  return (ws,obs)

def eraseWith (storage : Array Entry → Array Entry → List Area → E (List Area)) (src : ByteArray) :
    E (ByteArray × List Area) := do
  let (ws,obs) ← erasure storage src
  let out := emit src ws
  unless (← inspect out) == ⟨none,[]⟩ do throw "resolution note survives invalidation"
  return (out,obs)

end Editor.ResolutionNote
