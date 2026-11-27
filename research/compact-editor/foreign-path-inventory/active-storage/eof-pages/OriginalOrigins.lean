import ElfTheory.Emit
import Editor.Header

namespace OriginalOrigins
open Editor.Header ElfTheory

/-- Invert the effective, one-byte file reader at each possible affine origin.
    Re-reading the elected page discards shadowed rows and includes aliases. -/
def reached (ps : Array Entry) (q pos : Nat) := ps.toList.any fun p =>
  let va := p.va/q*q + (pos-p.file.pos/q*q)
  (filePage? ps q va (va+1)).any (·.2 == pos)

theorem reached_iff : reached ps q pos ↔ ∃ va flags, filePage? ps q va (va+1) = some (flags,pos) := by
  unfold reached
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,_,got⟩
    generalize p.va/q*q + (pos-p.file.pos/q*q) = va at got
    cases read : filePage? ps q va (va+1) with
    | none => simp [read] at got
    | some pair =>
      rcases pair with ⟨f,k⟩
      simp [read] at got
      exact ⟨va,f,got ▸ read⟩
  · rintro ⟨va,f,read⟩
    obtain ⟨p,hp,body⟩ := Option.bind_eq_some_iff.mp read
    have selected := hp
    rw [pageOwner,Array.findRev?_eq_find?_reverse] at selected
    have lower : p.va/q ≤ va/q := by
      have sel := Array.find?_some selected
      simp only [Bool.and_eq_true,decide_eq_true_eq] at sel
      exact sel.1.2
    have bound := Nat.le_trans (Nat.mul_le_mul_right q lower) (Nat.div_mul_le_self va q)
    have origin : pos = p.file.pos/q*q + (va-p.va/q*q) := by
      obtain ⟨k,obtained,eq⟩ := Option.bind_eq_some_iff.mp body
      cases eq
      simp only [fileOrigin,guard,bind,pure] at obtained
      split at obtained <;> simp_all <;> contradiction
    have back : p.va/q*q + (pos-p.file.pos/q*q) = va := by omega
    exact ⟨p,by simpa using Array.mem_of_find?_eq_some selected,by simp [back,read]⟩

def visible (ps : Array Entry) (pos : Nat) := pageSizes.any fun q => compatible ps q && reached ps q pos

/-- A finite assignment can change an original origin only to its own value.
    The original final partial file page supplies zeroes after EOF. -/
def allowed (ps : Array Entry) (src : ByteArray) (ds : Coordinates.Request Nat UInt8) :=
  ds.all fun (k,v) => k.elim (fun i => src[i]?.getD 0 == v || !visible ps i) (fun _ => true)

def padded (src : ByteArray) (size : Nat) : ByteArray :=
  ⟨Array.ofFn fun i : Fin (max src.size size) => src[i.val]?.getD 0⟩

/-- All original file-origin bytes retain their values, including the part of the
    last file page filled with zero. The caller relates the old and new page owners. -/
theorem retained (src : ByteArray) (size : Nat) (ds : Coordinates.Request Nat UInt8)
    (paid : allowed ps src ds) (world : q ∈ pageSizes) (compatiblePage : compatible ps q)
    (read : filePage? ps q va (va+1) = some (flags,pos)) :
    (Coordinates.emit (padded src size) ds)[pos]?.getD 0 = src[pos]?.getD 0 := by
  have observed : visible ps pos := List.any_eq_true.mpr ⟨q,world,by
    simp [compatiblePage,reached_iff.mpr ⟨va,flags,read⟩]⟩
  let b := padded src size
  have width : b.size = max src.size size := Array.size_ofFn
  by_cases fits : pos < b.size
  · rw [Coordinates.byte_emit b ds pos fits]
    unfold Coordinates.update Option.getD
    split <;> rename_i found
    · obtain ⟨⟨k,v⟩,member,eq⟩ := List.exists_of_findSome?_eq_some found
      have licensed := List.all_eq_true.mp paid (k,v) member
      cases k <;> simp_all [Sum.getLeft?,Sum.elim]
      exact licensed.symm
    · change b[pos]?.getD 0 = src[pos]?.getD 0
      rw [getElem?_pos b pos fits]
      exact Array.getElem_ofFn fits
  · have outside : ¬pos < src.size := by omega
    change (Coordinates.emit b ds)[pos]?.getD 0 = _
    have beyond : ¬pos < (Coordinates.emit b ds).size := by simpa using fits
    rw [getElem?_neg (Coordinates.emit b ds) pos beyond,getElem?_neg src pos outside]

/-- A regular-file byte, partial final page zero, or an unavailable whole file page. -/
def pageValue (src : ByteArray) (q pos : Nat) :=
  if pos < (src.size+q-1)/q*q then some (src[pos]?.getD 0) else none

theorem pageValue_retained (paid : allowed ps src ds) (world : q ∈ pageSizes) (compat : compatible ps q)
    (read : filePage? ps q va (va+1) = some (flags,pos)) (old : pageValue src q pos = some x) (size : Nat) :
    pageValue (Coordinates.emit (padded src size) ds) q pos = some x := by
  unfold pageValue at old ⊢
  split at old <;> try contradiction
  rename_i inside
  have width : src.size ≤ (Coordinates.emit (padded src size) ds).size := by
    rw [Coordinates.size_emit,show (padded src size).size = max src.size size from Array.size_ofFn]
    exact Nat.le_max_left ..
  have wider : src.size+q-1 ≤ (Coordinates.emit (padded src size) ds).size+q-1 := by omega
  have ext := Nat.mul_le_mul_right q (Nat.div_le_div_right (c:=q) wider)
  rw [ite_eq_left (Nat.lt_of_lt_of_le inside ext),retained src size ds paid world compat read]
  exact old

end OriginalOrigins
