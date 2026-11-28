import RoleRead

namespace PathRole
open ElfTheory Editor.Header Editor.Interpreter

private theorem file_byte {b : ByteArray} (qpos : 0 < q)
    (mapped : filePage? ps q addr (addr+1) = some (flags,off))
    (perm : flags &&& 4 ≠ 0) (fits : off < b.size) :
    initialByte b ps q addr = some b[off] := by
  cases h : pageOwner ps q addr with
  | none => simp [filePage?,h] at mapped
  | some p =>
    cases ho : fileOrigin p q addr (addr+1) with
    | none => simp [filePage?,h,ho] at mapped
    | some o =>
      simp [filePage?,h,ho] at mapped
      obtain ⟨rfl,rfl⟩ := mapped
      have valid : p.file.len ≤ p.extent := by
        by_cases v : p.file.len ≤ p.extent
        · exact v
        · simp [fileOrigin,v,guard,bind,Option.bind] at ho
      have rounded : o < (b.size+q-1)/q*q := by
        have := Nat.mod_add_div (b.size+q-1) q
        rw [Nat.mul_comm q] at this
        have := Nat.mod_lt (b.size+q-1) qpos
        omega
      simp [initialByte,h,perm,valid,ho,rounded,fits,guard,bind,Option.bind]

private theorem held_byte (p : FirstPath.Plan src name) (paid : p.permitted) (mem : a ∈ p.held)
    (inside : a.pos ≤ off ∧ off < a.stop) :
    ∃ h : off < p.output.size, ∃ h' : off < src.size, p.output[off] = src[off] := by
  have bound := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp paid).1 a mem)
  have eq := p.retains paid mem
  change p.output.extract a.pos (a.pos+a.len) = src.extract a.pos (a.pos+a.len) at eq
  have sz := congrArg ByteArray.size eq
  simp only [ByteArray.size_extract] at sz
  change a.pos + a.len ≤ src.size at bound
  change a.pos ≤ off ∧ off < a.pos + a.len at inside
  have outBound : a.pos+a.len ≤ p.output.size := by omega
  obtain ⟨lo,hi⟩ := inside
  refine ⟨by omega,by omega,?_⟩
  simpa [Nat.add_sub_cancel' lo] using (ByteArray.extract_eq_extract_iff_getElem outBound bound).mp eq (off-a.pos) (by omega)

/-- Source-backed bytes from the elected VA through the first NUL compose with
    the existing C-string interpreter. Both the page widths and file origins are
    selected before applying the plan. -/
theorem held_wire (p : FirstPath.Plan src path) {name : ByteArray} (paid : p.permitted) (qpos : 0 < q)
    (origins : ∀ i ∈ List.range' va (name.size+1), ∃ flags off, flags &&& 4 ≠ 0 ∧
      filePage? p.original.root.programs q i (i+1) = some (flags,off) ∧
      ∃ a ∈ p.held, a.pos ≤ off ∧ off < a.stop)
    (wire : (List.range' va (name.size+1)).mapM (initialByte src p.original.root.programs q) =
      some ((name : ByteArray).data.toList ++ [0])) :
    (List.range' va (name.size+1)).mapM (initialByte p.output p.programs q) =
      some (name.data.toList ++ [0]) := by
  let xs := List.range' va (name.size+1)
  have same (i) (hi : i ∈ xs) : initialByte p.output p.programs q i = initialByte src p.original.root.programs q i := by
    obtain ⟨flags,off,perm,old,a,mem,lo,top⟩ := origins i hi
    obtain ⟨fresh,orig,byte⟩ := held_byte p paid mem ⟨lo,top⟩
    rw [file_byte qpos (p.page_read old) perm fresh,file_byte qpos old perm orig,byte]
  have eq := List.mapM_subtype (l := xs.attach) (f := fun i => initialByte p.output p.programs q i.val) (g := initialByte src p.original.root.programs q) same
  simpa [xs] using eq.trans (by simpa [xs] using wire)

/-- Every original file-backed byte through the terminator has a held origin. -/
def covers (p : FirstPath.Plan src path) (q i : Nat) :=
  (filePage? p.original.root.programs q i (i+1)).any fun (flags,off) =>
    flags &&& 4 != 0 && p.held.any (fun a => a.pos ≤ off && off < a.stop)

def subscribed (p : FirstPath.Plan src path) (va : Nat) (name : ByteArray) :=
  let xs := List.range' va (name.size+1)
  (pageSizes.filter (compatible p.programs)).all fun q =>
    xs.all (covers p q) && xs.mapM (initialByte src p.original.root.programs q) == some (name.data.toList ++ [0])

/-- An EOF offer changes one LOAD, so election of the last interpreter is unchanged. -/
theorem lastVA_source (p : FirstPath.Plan src path) :
    lastVA p.programs = lastVA p.original.root.programs := by
  let s := p.loc
  change lastVA s.programs = lastVA p.original.root.programs
  apply Eq.trans _ (congrArg lastVA s.split).symm
  change lastVA (s.pre ++ s.row :: s.post).toArray = lastVA (s.pre ++ s.old :: s.post).toArray
  have changed : s.row.kind = 1 := s.active.1
  simp [lastVA,Array.findRev?_eq_find?_reverse,List.find?_toArray,
    s.active.1, changed]

theorem registered_of_subscribed (p : FirstPath.Plan src path) (paid : p.permitted) (pub : p.Published)
    (elected : lastVA p.original.root.programs = some va) (worlds : (pageSizes.filter (compatible p.programs)) ≠ []) (clean : 0 ∉ name.data)
    (fits : va+name.size < 256^4) (source : subscribed p va name) :
    ∃ f : Removal.Original p.output true, Removal.original? p.output true = some f ∧
      registeredName p.output f.root.programs = some name := by
  obtain ⟨f, matchRoots⟩ := pub
  refine ⟨f, f.selected, ?_⟩
  rw [matchRoots.1,registeredName,lastVA_source p,elected,Option.bind_some]
  apply registered_from_wire worlds clean
  · unfold Format.limit Format.width Format.pick
    split <;> omega
  intro q hq
  have original := Bool.and_eq_true_iff.mp (List.all_eq_true.mp source q hq)
  have pos : 0 < q := by
    have := (List.mem_filter.mp hq).1
    simp [pageSizes] at this
    omega
  apply held_wire p paid pos _ (beq_iff_eq.mp original.2)
  intro i hi
  have covered := List.all_eq_true.mp original.1 i hi
  cases h : filePage? p.original.root.programs q i (i+1) with
  | none => simp [covers,h,Option.any] at covered
  | some x =>
    obtain ⟨r,off⟩ := x
    have both : r &&& 4 ≠ 0 ∧ ∃ a ∈ p.held, a.pos ≤ off ∧ off < a.stop := by
      simpa [covers,h,Option.any,List.any_eq_true] using covered
    exact ⟨r,off,both.1,rfl,both.2⟩
end PathRole
