import ParentFold
open Patchelf.Elf ClassView StoredNeeded MappedRequirements
namespace VersionSupport.PoolRecords
set_option maxRecDepth 2048
set_option maxHeartbeats 400000

def moveEntry (a b : Image) (e : Entry) : Entry :=
  {e with address := translate a b e.address, reads := e.reads.map (move a b)}

private theorem descriptor_ok (size : n ≤ m) (source : descriptor f first off n = .ok result) :
    descriptor f first off m = .ok result := by
  simp [descriptor,need,bind,Except.bind,pure,Except.pure] at source ⊢
  have bigger : n/16 ≤ m/16 := Nat.div_le_div_right size
  split at source <;> simp_all <;> grind

def ValidEntry (a b : Image) (row : Entry) :=
  (∀ span ∈ row.reads, Backed a b span) ∧ NamesAt a b row.address 4 ∧
    ∀ span ∈ row.reads.tail, NamesAt a b span.pos 8

theorem parent_ok (a b : Image) (fmt : b.view.format = a.view.format)
    (size : a.bytes.size ≤ b.bytes.size)
    (seen : parent a va = .ok (row,next))
    (frame : ValidEntry a b row) :
    parent b (translate a b va) = .ok (moveEntry a b row,next) := by
  unfold parent at seen ⊢
  by_cases safe : (va%4 == 0 && va+16 ≤ 256^a.view.format.word) = true
  · cases raw : a.read va 16 with
    | error => simp [safe,raw,need,bind,Except.bind,pure,Except.pure] at seen
    | ok bytes =>
      cases name : a.pool.lookup (a.view.format.read bytes 4 4) with
      | none => simp [safe,raw,name,need,bind,Except.bind,pure,Except.pure] at seen
      | some n =>
        cases desc : descriptor a.view.format (bytes.extract 0 4) (a.view.format.read bytes 8 4) a.bytes.size with
        | error => simp [safe,raw,name,desc,need,bind,Except.bind,pure,Except.pure] at seen
        | ok pair =>
          obtain ⟨rev,count⟩ := pair
          cases aux : a.aux (va+a.view.format.read bytes 8 4) count with
          | error => simp [safe,raw,name,desc,aux,need,bind,Except.bind,pure,Except.pure] at seen
          | ok res =>
            obtain ⟨cells,rs⟩ := res
            simp [safe,raw,name,desc,aux,need,bind,Except.bind,pure,Except.pure] at seen
            obtain ⟨rfl,rfl⟩ := seen.symm
            obtain ⟨lo,aligned,fits,mapped⟩ := frame.1 ⟨va,16⟩ (by simp)
            have good := mapped.trans raw
            have d := descriptor_ok size desc
            have tail := aux_ok a b fmt aux (fun s hs => ⟨frame.1 s (by simp [hs]),frame.2.2 s hs⟩)
            change a.base ≤ va at lo
            have step : ∀ k, translate a b (va+k) = translate a b va+k := by intro k; unfold translate; omega
            rw [step] at tail
            change (translate a b va)%4 = 0 at aligned
            change translate a b va + 16 ≤ 256^b.view.format.word at fits
            simp [aligned,fmt ▸ fits,good,fmt,frame.2.1 bytes raw n name,d,tail,need,bind,Except.bind,pure,Except.pure,moveEntry,move]
  · simp [safe,need,bind,Except.bind] at seen

theorem parents_ok (a b : Image) (fmt : b.view.format = a.view.format) (size : a.bytes.size ≤ b.bytes.size)
    (lo : a.base ≤ va) (budget : n ≤ m) (seen : parents a n va = .ok es)
    (frame : ∀ e ∈ es, ValidEntry a b e) :
    parents b m (translate a b va) = .ok (es.map (moveEntry a b)) := by
  induction n generalizing m va es with
  | zero => simp [parents] at seen
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [parents] at seen ⊢
      cases read : parent a va with
      | error => simp [read,bind,Except.bind] at seen
      | ok p =>
        obtain ⟨e,next⟩ := p
        simp only [read,bind,Except.bind] at seen
        by_cases done : next == 0
        · simp [done,pure,Except.pure] at seen
          subst es
          have good := parent_ok a b fmt size read (frame e (by simp))
          simp [good,done,bind,Except.bind,pure,Except.pure]
        · simp only [done,Bool.false_eq_true,if_false] at seen
          cases guard : nextOK next with
          | error err => simp [guard,pure,Except.pure] at seen
          | ok _ =>
            cases tail : parents a n (va+next) with
            | error err => simp [guard,tail,pure,Except.pure] at seen
            | ok rest =>
              simp [guard,tail,pure,Except.pure] at seen
              subst es
              have good := parent_ok a b fmt size read (frame e (by simp))
              have ok := ih (by omega : a.base ≤ va+next) (by omega : n ≤ m) tail (fun x hx => frame x (by simp [hx]))
              have step : translate a b (va+next) = translate a b va+next := by unfold translate; omega
              rw [step] at ok
              simp [good,done,guard,ok,bind,Except.bind,pure,Except.pure]

theorem chain_ok (a b : Image) (fmt : b.view.format = a.view.format)
    (size : a.bytes.size ≤ b.bytes.size)
    (source : readDemandChain a.view a.bytes a.pages a.pool a.base = .ok es)
    (frame : ∀ e ∈ es, ValidEntry a b e) :
    readDemandChain b.view b.bytes b.pages b.pool b.base = .ok (es.map (moveEntry a b)) := by
  rw [parent_fold] at source ⊢
  have h := parents_ok a b fmt size (Nat.le_refl _) (Nat.add_le_add_right (Nat.div_le_div_right size) 1) source frame
  simpa [translate] using h
end VersionSupport.PoolRecords
#print axioms VersionSupport.PoolRecords.chain_ok
