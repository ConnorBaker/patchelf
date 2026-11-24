import PublicScope
open Editor Header Dynamic Section
open private Image Reference Reference.name Reference.toOperand Operand Operand.role Operand.index Operand.offset Operand.width Role.isPath Image.dynamic Image.pool Image.strtab Image.ss image pathRetirement retire require namedPair stringTag from Editor.Dynamic
namespace Previous
def retirement (v : Image) (src : ByteArray) (spans : List Area) (refs : List Reference)
    (request : Request) (keepPool : Bool) : Except String Writes := do
  if !keepPool then return retire v src spans refs request
  if refs.all (fun r => request ((Operand.role (Reference.toOperand r)),(Reference.name r)) == ((Operand.role (Reference.toOperand r)),(Reference.name r))) then return []
  require ((← Previous.entryOriginal src ".dynamic".toUTF8).base == (Image.dynamic v).base &&
    (← Previous.entryOriginal src ".dynstr".toUTF8).base == (Image.strtab v).base) "named old-path owners disagree"
  let paths := refs.filter fun r => (Role.isPath (Operand.role (Reference.toOperand r))) && request ((Operand.role (Reference.toOperand r)),(Reference.name r)) != ((Operand.role (Reference.toOperand r)),(Reference.name r))
  if paths.isEmpty then return []
  let [path] := paths | throw "old-section SET requires one pathname"
  let stop := (Operand.index (Reference.toOperand path))+(Reference.name path).size
  let mut sources : List Area := []
  for (n,k) in [(".dynsym",11),(".gnu.version_d",0x6ffffffd),(".gnu.version_r",0x6ffffffe)] do
    if let some s ← Previous.namedOriginal? src n.toUTF8 then
      require (s.kind == k && (k != 11 || s.info == (Image.dynamic v).info)) "named original string owners disagree"
      if s.info == (Image.dynamic v).info then sources := s.file :: sources
  let mut shared := refs.any (fun r => (Operand.index (Reference.toOperand r))+(Reference.name r).size == stop &&
    sources.any (·.covers ⟨(Operand.offset (Reference.toOperand r)),(Operand.width (Reference.toOperand r))⟩))
  let f := Header.format src
  let stride := 2*f.width
  require ((Image.dynamic v).file.len%stride == 0) "partial physical DYNAMIC row"
  for i in [:(Image.dynamic v).file.len/stride] do
    let pos := (Image.dynamic v).file.pos+i*stride
    if pos+f.width != (Operand.offset (Reference.toOperand path)) && stringTag (← f.read src pos f.width) then
      let off ← f.read src (pos+f.width) f.width
      if off ≤ stop && (StringPool.lookup (Image.pool v) off).toOption.any (fun name => off+name.size == stop) then
        shared := true
  let raw := if shared then (Reference.name path).push 0 else StringPool.fillPath (Reference.name path) (request ((Operand.role (Reference.toOperand path)),(Reference.name path))).2 (Reference.name path).size
  require (Header.preserves src spans [((Image.strtab v).file.pos+(Operand.index (Reference.toOperand path)),raw)]) "original pathname has a retained reader"
  return [((Operand.index (Reference.toOperand path)),raw)]

end Previous
namespace Compare

theorem retirement_same {src v} (h : image src = .ok v) (spans refs request keep) :
    pathRetirement v src spans refs request keep = Previous.retirement v src spans refs request keep := by
  simp only [pathRetirement,Previous.retirement]
  split <;> first | rfl | skip
  split <;> first | rfl | skip
  have reqd (n) : Previous.entryOriginal src n = (do (← Section.inSections src (Image.ss v)).lookup n) := by
    rw [← (directory src n).2.2,Section.namedEntry,onImage h]
  cases hs : Section.inSections src (Image.ss v) with
  | error e => simp only [reqd,hs,bind,Except.bind]
  | ok sc =>
    have opt (n) := optional h hs n
    simp only [reqd,hs,bind,Except.bind,namedPair,← opt]
    cases hd : Scope.lookup sc ".dynamic".toUTF8 <;> cases ht : Scope.lookup sc ".dynstr".toUTF8 <;> rfl
end Compare
