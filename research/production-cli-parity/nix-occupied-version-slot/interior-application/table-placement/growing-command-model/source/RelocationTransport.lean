import RelocationWindow
import PlacedQualify
open Patchelf.Elf ClassView StoredNeeded
open Patchelf.Research.MappedWire
namespace FixedOrigin.Relocations
open Version DirectRelocations

def payload (src : ByteArray) (q : Output dst) (a b : View) (pr : Program dst b)
    (rs : DirectRelocations.Rows) (p : Nat × Nat) : Except String (PLift (∀ va n,
      coord rs p.1 = .ok (some va) → required rs p.2 = .ok n → n ≠ 0 →
      a.runtimeBytes none src va n = b.runtimeBytes none dst va n)) := do
  let ⟨opt,chosen⟩ ← marked (coord rs p.1)
  match opt with
  | none => return ⟨by intro va _ hv; simp [chosen] at hv⟩
  | some va =>
    let ⟨n,length⟩ ← marked (required rs p.2)
    if z : n=0 then return ⟨by intro _ _ _ eq ne; exact False.elim (ne ((Except.ok.inj (eq.symm.trans length)).trans z))⟩
    let ⟨old,oldRead⟩ ← marked (a.runtimeBytes none src va n)
    let ⟨s,back⟩ ← marked (b.backingWith q.size (ph b pr.wire) va n)
    let ⟨wire,seen⟩ ← q.window s
    let ⟨same⟩ ← ensure (wire=old) "changed planned relocation records"
    have backed := (pr.backing q va n).trans back
    return ⟨by
      intro va' n' hva hn _
      obtain rfl := Option.some.inj (Except.ok.inj (chosen.symm.trans hva))
      obtain rfl := Except.ok.inj (length.symm.trans hn)
      rw [oldRead]
      simp [View.runtimeBytes,View.runtimeOrigin,backed,seen,same,pure,Except.pure,bind,Except.bind]⟩

/-- Source-derived transport of the actual non-i386 runtime relocation observer.
Only original reads and numeric encoder windows occur in this qualification. -/
def certify (src : ByteArray) (q : Output dst) (a b : View)
    (oldView : view src = .ok a) (newView : view dst = .ok b) :
    Except String (PLift (retainRuntimeRelocations src dst = .ok ())) := do
  let ⟨fmt⟩ ← ensure (a.format=b.format ∧ a.format.wide=true) "relocation profile requires same ELF64 format"
  let pr ← program q b
  let oldExt := a.dynamicExtents src a.pht.pos
  let some e := oldExt[0]? | throw "no original relocation DYNAMIC"
  let ⟨one⟩ ← ensure (oldExt=#[e] ∧ e.len≠0) "not sole original relocation DYNAMIC"
  let newExt := extents b pr.wire
  let some d := newExt[0]? | throw "no planned relocation DYNAMIC"
  let ⟨next⟩ ← ensure (newExt=#[d] ∧ d.len≠0) "not sole planned relocation DYNAMIC"
  let ⟨rs,oldRows⟩ ← marked (a.activeRuntimeRows src e.pos e.len none)
  let length := d.len/b.format.dynamic.size*b.format.dynamic.size
  let ⟨s,back⟩ ← marked (b.backingWith q.size (ph b pr.wire) d.pos length)
  let ⟨ys,newRows⟩ ← rows q b s
  let ⟨same⟩ ← ensure ((tags.all fun k => rs.filter (·.1==k) == ys.filter (·.1==k))=true)
    "changed planned relocation coordinates"
  let ⟨spans⟩ ← VersionSupport.allFacts (payload src q a b pr rs) roles
  let ⟨tables,read⟩ ← marked (a.observeRelocationRows src none rs sample)
  have coords (k) (mem : k ∈ tags) : coord rs k = coord ys k := by
    unfold coord
    rw [eq_of_beq (List.all_eq_true.mp same k mem)]
  have ext := (elections b dst pr.wire pr.fields).2.trans next.1
  have backed : b.backing dst d.pos (d.len/b.format.dynamic.size*b.format.dynamic.size) = .ok s :=
    (pr.backing q d.pos length).trans back
  have active : b.activeRuntimeRows dst d.pos d.len none = .ok ys := by
    simp only [View.activeRuntimeRows,View.runtimeOrigin,backed,newRows,bind,Except.bind,pure,Except.pure]
  have worldOld : a.i386Pages src = none := by simp [View.i386Pages,View.linuxI386,fmt.2,guard]
  have worldNew : b.i386Pages dst = none := by simp [View.i386Pages,View.linuxI386,←fmt.1,fmt.2,guard]
  have equal := Patchelf.Elf.ResolutionCache.Phases.Relocations.observe a b src dst rs fmt.1 (by
    intro va n h
    obtain ⟨p,mem,ha,hn,nz⟩ := h
    exact spans p mem va n ha hn nz)
  have updated := DirectRelocations.observe_eq b dst dst rs ys sample coords (fun _ _ _ => rfl)
  have original := direct a src e rs oldView worldOld one.1 one.2 oldRows read
  have target := direct b dst d ys newView worldNew ext next.2 active
    ((equal.trans updated).symm.trans read)
  return ⟨retain_eq_sample a.format tables original (by simpa only [←fmt.1] using target)⟩
end FixedOrigin.Relocations
#print axioms FixedOrigin.Relocations.certify
