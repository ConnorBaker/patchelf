import Fixture
open Editor Interpreter
namespace PE
private structure Field (src ref : ByteArray) where
  s : Site
  t : Table
  p : Header.Entry
  sel : (site src).toOption = some s
  prog : (rows src true).toOption = some t
  first : (firstInterp t).toOption = some p
  mapped : coherent s t p = true
  perm : available src s t ref = true
  clean : ref.data.contains 0 = false
private def field (src ref : ByteArray) : Option (Field src ref) := do
  let ⟨s, hs⟩ ← (site src).toOption.attach
  let ⟨t, ht⟩ ← (rows src true).toOption.attach
  let ⟨p, hp⟩ ← (firstInterp t).toOption.attach
  if h : coherent s t p = true ∧ available src s t ref = true ∧ ref.data.contains 0 = false then
    return ⟨s,t,p,hs,ht,hp,h.1,h.2.1,h.2.2⟩
  else none
private theorem getOk {α} {x : Except String α} {a : α} : x.toOption = some a ↔ x = .ok a := by
  cases x <;> simp [Except.toOption]
theorem forWidth (src ref path : ByteArray) (ok : (field src ref).isSome)
    (len : path.size = ref.size) (clean : path.data.contains 0 = false) (different : named src ≠ .ok path) :
    ∃ out, set src path = .ok out ∧ Reads out path := by
  let f := (field src ref).get ok
  have use : available src f.s f.t path = true := by simpa only [available,len,clean,f.clean] using f.perm
  have hs := getOk.mp f.sel
  have diff : counted (f.s.entry.file.bytes src) ≠ path := by
    simpa [named,hs,bind,Except.bind,pure,Except.pure] using different
  obtain ⟨out,w,n,pr,k,m,_,_⟩ := changed_equal_width src path f.s f.t f.p hs (getOk.mp f.prog)
    (getOk.mp f.first) f.mapped use diff
  exact ⟨out,w,n,pr,k,m⟩
def reference := "/lib/ld-linux.so.2".toUTF8
private theorem sourceField : (field original reference).isSome := by native_decide
theorem symbolic (p : ByteArray) (s : p.size = reference.size) (c : p.data.contains 0 = false)
    (d : named original ≠ .ok p) : ∃ out, set original p = .ok out ∧ Reads out p :=
  forWidth original reference p sourceField s c d
#print axioms forWidth
#print axioms symbolic
end PE
