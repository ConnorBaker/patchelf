import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private Image Image.relocations Image.has from Editor.Dynamic

/-- The registered relocation reader returns the empty support, at both its call sites. -/
theorem emptyRelocationRead (v : Image) (b : ByteArray) (machine count : Nat)
    (hm : (format b).read b 18 2 = .ok machine)
    (hs : ∀ t ∈ [2,7,8,17,18,20,23,0x6ffffff9,0x6ffffffa], Image.has v t = false)
    (observe : Bool) (worlds : List Nat) (referent : Nat → Except String Area) :
    Image.relocations v b count observe worlds referent = .ok default := by
  simp at hs
  obtain ⟨h2,h7,h8,h17,h18,h20,h23,h9,h10⟩ := hs
  simp [Image.relocations,hm,List.forIn_cons,List.forIn_nil,h2,h7,h8,h17,h18,h20,h23,h9,h10,
    bind,Except.bind,pure,Except.pure]
#print axioms emptyRelocationRead
