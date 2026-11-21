import FittingCommon
import SplitEquality
open Patchelf.Elf.ClassView.Staged (SlotPlan prepareSlot prepareAt)
open Patchelf.Elf ClassView StoredNeeded Patchelf.Research.Soname

namespace MipsStationary
set_option linter.unusedSimpArgs false
private instance : LawfulBEq ByteArray where
  eq_of_beq := by intro a b h; cases a; cases b; congr; exact eq_of_beq h
  rfl := by intro a; cases a with | mk xs => exact beq_self_eq_true xs

private theorem finish {src req out : ByteArray} {p : SlotPlan} {page : Nat}
    (prepared : prepareSlot src req true none true = .ok (some p))
    (mode : p.mips = true ∧ p.shared = false ∧ p.writable = true ∧
      p.alternatives = false ∧ p.definitions = none ∧ p.tag = 15)
    (seen : mipsFitReads p.view src p.dynamic p.pool p.window = .ok reads)
    (write : DynamicRows.write src [(p.window,rewritePathRange (p.window.bytes src) 0 p.length req)]
      (reads.filter (·.overlaps p.window)) = .ok out)
    (text : requestedCString out p.window.pos req = .ok (visible req))
    (observed : (do let u ← view out; u.stringRoles out) = .ok (requested req p.roles)) :
    Staged.replaceSlot src req true page none true = .ok out := by
  cases hv : view out with
  | error why => simp [hv,bind,Except.bind] at observed
  | ok u =>
    have hr : u.stringRoles out = .ok (requested req p.roles) := by simpa [hv,bind,Except.bind] using observed
    rcases p with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩
    rcases mode with ⟨m,s,w,a,d,t⟩
    dsimp only at *
    simp [Staged.replaceSlot,prepared,m,w,s,a,d,t,seen,write,hv,text,hr,requested,need,bind,Except.bind,pure,Except.pure]

private theorem enter {src req out : ByteArray} (v : View) (rs : Refs) (page : Nat)
    (hv : view src = .ok v) (hr : v.dynamicStrings src = .ok rs)
    (path : rs.any (fun (t,_) => t == 15 || t == 29) = true)
    (slot : replaceSlot src req true page none true = .ok out) :
    setClassPath src req true none page false = .ok out := by
  simp [setClassPath,hv,hr,path,slot,bind,Except.bind,pure,Except.pure]

structure Published (src req : ByteArray) (page : Nat) extends Fit src req where
  slotResult : replaceSlot src req true page none true = .ok (emit src [(slot,patch)])
  publicResult : setClassPath src req true none page false = .ok (emit src [(slot,patch)])

def qualify (src req : ByteArray) (page : Nat) : Except String (Published src req page) := do
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨refs,hr⟩ ← marked (v.dynamicStrings src)
  let ⟨path⟩ ← demand (refs.any (fun (t,_) => t == 15 || t == 29) = true) "source path"
  let ⟨old,oldRead⟩ ← marked (v.stringRoles src)
  let ⟨plan,h⟩ ← marked (prepareAt src req true none true v (fun _ => .ok refs) (fun _ => .ok old))
  let ⟨p,present⟩ ← stored plan
  let ⟨mode⟩ ← demand (p.mips = true ∧ p.shared = false ∧ p.writable = true ∧
      p.alternatives = false ∧ p.definitions.isNone = true ∧ p.tag = 15) "stationary MIPS"
  let ⟨rs,hrs⟩ ← marked (mipsFitReads p.view src p.dynamic p.pool p.window)
  let patch := rewritePathRange (p.window.bytes src) 0 p.length req
  let reads := rs.filter (fun r : Span => r.overlaps p.window)
  let ws := [(p.window,patch)]
  let ⟨valid⟩ ← demand (Licensed src ws reads) "retained source conflict"
  let ⟨area,⟨roles⟩⟩ ← readRoles src req v hv old p.start p.length
  let ⟨span⟩ ← demand (p.window = Span.mk (area.pos+p.start) (p.length+1)) "slot coordinates"
  let ⟨fit⟩ ← demand (req.size ≤ p.length) "fitting width"
  let ⟨sourceRoles⟩ ← demand (old = p.roles) "source role schedule"
  have same : ws = W src area p.start p.length req := by simp only [ws,patch,span,W]
  let out := emit src ws
  have val : p.window.bytes out = patch := emit_word valid (by simp [ws])
  have txt : requestedCString out p.window.pos req = .ok (visible req) := by
    apply counted
    have width : p.window.len = p.length+1 := congrArg Span.len span
    have backed := (valid.1 (p.window,patch) (by simp [ws])).1
    change p.window.pos + p.window.len ≤ src.size at backed
    have extent : p.length < (p.window.bytes src).size := by
      simp only [Span.bytes,ByteArray.size_extract,Nat.min_eq_left backed,width]; omega
    have countedSpan := stored_prefix (p.window.bytes src) req 0 p.length (by simpa using extent) fit
    have projected := congrArg (fun b : ByteArray => b.extract 0 (req.size+1)) val
    simp only [Span.bytes,ByteArray.extract_extract,Nat.add_zero,width,Nat.add_assoc,
      Nat.min_eq_left (show p.window.pos+(req.size+1) ≤ p.window.pos+(p.length+1) by omega)] at projected
    simpa only [Nat.zero_add,Nat.add_assoc] using projected.trans (by simpa only [Nat.zero_add] using countedSpan)
  have observed : (do let u ← view out; u.stringRoles out) = .ok (requested req p.roles) := by
    simpa only [out,same,sourceRoles] using roles
  have orig : (do let u ← view src; u.stringRoles src) = .ok p.roles := by
    rw [hv]
    exact oldRead.trans (congrArg Except.ok sourceRoles)
  have complete : prepareSlot src req true none true = .ok (some p) := by
    simpa [prepareSlot,hv,hr,oldRead,bind,Except.bind] using h.trans (congrArg Except.ok present)
  have endMode := And.intro mode.1 (And.intro mode.2.1 (And.intro mode.2.2.1 (And.intro mode.2.2.2.1 (And.intro (Option.isNone_iff_eq_none.mp mode.2.2.2.2.1) mode.2.2.2.2.2))))
  have slot : replaceSlot src req true page none true = .ok out :=
    (split_equal src req true page none true).symm.trans (finish complete endMode hrs (DynamicRows.write_useful valid) txt observed)
  have normal := enter v refs page hv hr path slot
  return ⟨⟨p.window,patch,reads,p.roles,DynamicRows.write_useful valid,fun _ hr => emit_read valid hr,orig,txt,observed⟩,slot,normal⟩

end MipsStationary
#print axioms MipsStationary.qualify
