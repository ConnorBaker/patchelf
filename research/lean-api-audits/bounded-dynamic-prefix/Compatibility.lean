import Patchelf.Elf.PrintedRunpath
open Patchelf.Elf.ClassView Std
namespace PrefixCompatibility
abbrev Row := Nat × Nat
def oldRows (f : Patchelf.Elf.ClassView.Format) (bs : ByteArray) (span : Span) (requireTerminator := true) : Except String (Array (Nat × Nat)) := do
  let schema := f.dynamic
  let stride := schema.size
  let mut rows := #[]
  unless span.within bs.size && (!requireTerminator || span.len % stride == 0) do throw "invalid dynamic extent"
  for i in [:span.len / stride] do
    let row := f.field bs schema (span.pos + i*stride)
    let tag := row .tag
    if tag == 0 then return rows
    rows := rows.push (tag,row .value)
  if requireTerminator then throw "unterminated dynamic table" else return rows

def oldActive (atRow : Nat → Row) (atIndex : Nat) : Nat → Except String (List Row)
  | 0 => .error "unterminated DYNAMIC"
  | n+1 => let row := atRow atIndex
           if row.1 == 0 then .ok [] else List.cons row <$> oldActive atRow (atIndex+1) n

private def step (read : Nat → Row) (i : Nat) (st : MProd (Option (Array Row)) (Array Row)) :
    Except String (ForInStep (MProd (Option (Array Row)) (Array Row))) :=
  if (read i).1 == 0 then .ok (.done ⟨some st.snd,st.snd⟩) else .ok (.yield ⟨none,st.snd.push (read i)⟩)
private def finish (req : Bool) (st : MProd (Option (Array Row)) (Array Row)) : Except String (Array Row) :=
  match st.fst with
  | none => if req then throw "unterminated dynamic table" else pure st.snd
  | some xs => pure xs
private theorem legacy (read : Nat → Row) (req : Bool) (is : List Nat) (prev : Array Row) :
    (forIn is ⟨none,prev⟩ (step read) >>= finish req) =
    let xs := (is.map read).takeWhile (fun r => r.1 != 0)
    if req && xs.length == is.length then .error "unterminated dynamic table" else .ok (prev ++ xs.toArray) := by
  induction is generalizing prev with
  | nil => cases req <;> rfl
  | cons i is ih =>
    rw [List.forIn_cons]
    by_cases zero : (read i).1 = 0
    · simp [step,zero,finish,Bind.bind,Except.bind,Pure.pure,Except.pure]
    · have nz : (read i).1 != 0 := by simpa using zero
      simp [step,zero,nz,Bind.bind,Except.bind]
      simpa [Bind.bind,Except.bind] using ih (prev.push (read i))

theorem dense_exact (f : Patchelf.Elf.ClassView.Format) (src : ByteArray) (table : Span) (req : Bool) :
    oldRows f src table req = f.rows src table req := by
  let read i := (f.field src f.dynamic (table.pos+i*f.dynamic.size) .tag,
                 f.field src f.dynamic (table.pos+i*f.dynamic.size) .value)
  unfold oldRows Patchelf.Elf.ClassView.Format.rows
  dsimp only
  split <;> rename_i valid
  · simp only [pure_bind]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_one_sub_one,Nat.div_one]
    change (forIn (List.range' 0 (table.len/f.dynamic.size) 1) ⟨none,#[]⟩ (step read) >>= finish req) = _
    rw [legacy]
    let n := table.len/f.dynamic.size
    let xs := dynamicPrefix read 0 n
    have eq : ((List.range' 0 n).map read).takeWhile (fun r => r.1 != 0) = xs.toList := by
      simp [xs,dynamicPrefix,← List.range_eq_toList_rco,List.range_eq_range']
    have bound : xs.size ≤ n := by
      rw [← Array.length_toList,← eq]
      simpa using (List.takeWhile_prefix (l := (List.range' 0 n).map read) (fun r => r.1 != 0)).length_le
    let ls := ((List.range' 0 n).map read).takeWhile (fun r => r.1 != 0)
    change (if req && ls.length == (List.range' 0 n).length then Except.error "unterminated dynamic table" else Except.ok (#[] ++ ls.toArray)) =
      (if !req || decide (xs.size < n) then Except.ok xs else Except.error "unterminated dynamic table")
    have eq' : ls = xs.toList := eq
    rw [eq']
    cases req <;> by_cases h : xs.size = n <;> simp [h,show (xs.size < n) ↔ xs.size ≠ n by omega]
  · rfl
private def spec (read : Nat → Row) (i n : Nat) :=
  ((List.range' i n).map read).takeWhile (fun r => r.1 != 0)
theorem stored_exact (read : Nat → Row) (i n : Nat) :
    oldActive read i n = StoredRunpath.active read i n := by
  have norm (i n) : (dynamicPrefix read i n).toList = spec read i n := by
    rw [dynamicPrefix_toList]; simp [spec,List.range'_eq_map_range,List.map_map,Function.comp_def]
  simp only [StoredRunpath.active]
  rw [← Array.length_toList,norm]
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    by_cases zero : (read i).1 = 0
    · simp [spec,List.range'_succ,oldActive,zero]
    · simp [oldActive,zero,ih,spec,List.range'_succ]
      split <;> rfl
end PrefixCompatibility
#print axioms PrefixCompatibility.dense_exact
#print axioms PrefixCompatibility.stored_exact
