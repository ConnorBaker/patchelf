import Backing
open Patchelf Elf ClassView Fields
namespace Fields.Columns
def touches (f : Format) (addr : Nat) (row : Values) :=
  row .kind == 1 && (Span.mk addr f.word).overlaps ⟨row .address,row .memorySize⟩
def permits (f : Format) (addr : Nat) (row : Values) :=
  decide (row .address≤addr) && decide (addr+f.word≤row .address+row .memorySize) && row .flags &&& 2 == 2
private def writable (w addr n : Nat) (touch permit : Nat→Bool) : Bool := Id.run do
  if addr+w>256^w then return false
  let mut owners := 0
  for i in [:n] do
    if touch i then
      if !permit i then return false
      owners := owners+1
  return owners==1
private theorem original (v : View) (src : ByteArray) (addr : Nat) :
    v.writablePointer src addr = writable v.format.word addr v.segments.size
      (fun i => touches v.format addr (v.format.field src v.format.program (v.phBase i)))
      (fun i => permits v.format addr (v.format.field src v.format.program (v.phBase i))) := rfl

private theorem loopEq {α} (n : Nat) (init : α) (a b : Nat → α → Id (ForInStep α))
    (same : ∀ i<n, ∀ s, a i s=b i s) : forIn [:n] init a=forIn [:n] init b := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  apply List.forIn'_congr rfl rfl
  intro i hi s
  exact same i (by simpa using hi) s

private theorem equivalent (w addr n : Nat) (t p t' p' : Nat→Bool)
    (same : ∀ i<n, t i=t' i ∧ (t' i=true → p i=p' i)) :
    writable w addr n t p = writable w addr n t' p' := by
  unfold writable
  split
  · rfl
  · simp only [pure_bind]
    congr 2
    apply loopEq
    intro i hi s
    obtain ⟨tag,allowed⟩ := same i hi
    rw [tag]
    cases h : t' i
    · rfl
    · rw [allowed h]

theorem writable_eq (v : View) (src : ByteArray) (p : PlacementImage) (m : Move) (es : List Assignment)
    (hp : Profile p m es) (g : Geometry v p m es) (em : p.emit=.ok out) (addr : Nat)
    (format : p.format=v.format) (num : (projected v p es).segments.size=v.segments.size)
    (step : ∀ i : Fin v.segments.size, let srcRow := v.format.field src v.format.program (v.phBase i.val)
      touches p.format addr (progs v p es i.val)=touches v.format addr srcRow ∧
      (touches v.format addr srcRow=true → permits p.format addr (progs v p es i.val)=permits v.format addr srcRow)) :
    (projected v p es).writablePointer out addr=v.writablePointer src addr := by
  rw [original,original]
  change writable p.format.word addr _ _ _=_
  rw [num,format]
  apply equivalent
  intro i hi
  have ph := phtFields v p m es hp g em ⟨i,Nat.lt_of_lt_of_eq hi num.symm⟩
  change (projected v p es).format.field out (projected v p es).format.program ((projected v p es).phBase i)=_ at ph
  rw [ph]
  exact step ⟨i,hi⟩
end Fields.Columns
#print axioms Fields.Columns.writable_eq
