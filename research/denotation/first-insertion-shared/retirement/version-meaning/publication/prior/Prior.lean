import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic
open private Image image Image.has Image.active Image.dynamic Image.ps Image.pool
  sourcePages finalWriteAccess hasProgram require moveTable prependBody nameIndex from Editor.Dynamic

namespace Prior
def Refuses (op : Except String α) := ∃ e, op = .error e

private theorem bindRefuses {op : Except String α} {k : α → Except String β}
    (next : ∀ a, Refuses (k a)) : Refuses (op >>= k) := by
  cases op with
  | error e => exact ⟨e,rfl⟩
  | ok v => exact next v

private def access (v : Image) (write : Bool) :=
  let d := Image.dynamic v
  finalWriteAccess (Image.ps v) (sourcePages (Image.ps v) none) d.file.pos ⟨d.va,d.file.len⟩ write

private theorem noMove (v : Image) (b : ByteArray) (payload : ByteArray → ByteArray) (page : Option Nat)
    (kind : (format b).read b 16 2 = .ok 2) (protectedAccess : access v true = false)
    (mixed : access v false = false) (debug : Image.has v 21 = true) (program : hasProgram (Image.ps v) = true) :
    Refuses (moveTable v b page payload false) := by
  unfold access at protectedAccess mixed
  unfold moveTable
  apply bindRefuses; intro runtime
  rw [kind]
  simp [bind,Except.bind,protectedAccess,mixed,debug,program,require]
  repeat first | exact ⟨_,rfl⟩ | split
private def missing (v : Image) (b : ByteArray) :=
  ((Image.active v).length+2)*(2*(format b).width)-(Image.dynamic v).file.len

private theorem noBody (v : Image) (src path : ByteArray) (t : Bool)
    (full : missing v src ≠ 0) (reject : ∀ payload : ByteArray → ByteArray, Refuses (moveTable v src none payload false)) :
    Refuses (prependBody v src 29 [path] none t false) := by
  unfold prependBody
  apply bindRefuses; intro
  apply bindRefuses; intro
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  apply bindRefuses; intro
  simp only [Bool.false_and]
  have one : (([path].mapM (fun name => do return (29, ← nameIndex 0 name false))).run (Image.pool v)) =
      ((nameIndex 0 path false).run (Image.pool v) >>= fun (i,p) => .ok ([(29,i)],p)) := by
    simp only [List.mapM_cons,List.mapM_nil,StateT.run_bind,StateT.run_pure]
    cases h : (nameIndex 0 path).run (Image.pool v) <;> rfl
  rw [one]
  cases named : (nameIndex 0 path false).run (Image.pool v) with
  | error e =>
    simp [bind,Except.bind]
    exact ⟨_,rfl⟩
  | ok a =>
    unfold missing at full
    obtain ⟨why,stops⟩ := reject (fun x => x ++ ⟨Array.replicate (((Image.active v).length+2)*(2*(format src).width)-(Image.dynamic v).file.len) 0⟩)
    simp [bind,Except.bind,full,stops]
    exact ⟨_,rfl⟩
private theorem earlier (src path : ByteArray) {v : Image} (read : image src = .ok v)
    (failed : ∀ t, Refuses (prependBody v src 29 [path] none t false)) : Refuses (insertName src 29 path none) := by
  have bad (t : Bool) : Refuses (prependChecked src 29 [path] none t false) := by
    obtain ⟨why,h⟩ := failed t
    simp only [prependChecked,witness_ok read,bind,Except.bind,h]
    split <;> exact ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := bad false
  obtain ⟨b,hb⟩ := bad true
  simp [insertName,insertNameChecked,ha,hb]
  exact ⟨_,rfl⟩

/-- Full table on a main executable with a debug slot, whose possible mappings
    do not give the prior mover any uniform protection. -/
def fromOriginal (src path : ByteArray) : Option (PLift (Refuses (insertName src 29 path none))) := do
  let ⟨v,hv⟩ ← (witness (image src)).toOption
  let ⟨2,hk⟩ ← (witness ((format src).read src 16 2)).toOption | none
  if h : missing v src ≠ 0 ∧ access v true = false ∧ access v false = false ∧
        Image.has v 21 = true ∧ hasProgram (Image.ps v) = true then
      return ⟨earlier src path hv fun t => noBody v src path t h.1 fun payload =>
        noMove v src payload none hk h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2⟩
  none
end Prior
