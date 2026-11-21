import LinkedSupport
open Patchelf Elf ClassView StoredNeeded
namespace ModeVersions

private def Permissions (src : ByteArray) (ws : Words) (v : View) (sec : ClassView.Section) (i : Nat) : Prop :=
  sec.kind = 0x6ffffffe → ∀ (pool : ClassView.Section), v.sections[sec.link]? = some pool →
    let f := v.format
    let n := f.field src f.sectionTable (v.shBase i) .info
    let strings := StringTable.mk (pool.file.bytes src)
    ∃ words trace, (versions f sec.file sec.file.pos n).run src = .ok (words,trace) ∧
      (versions f sec.file sec.file.pos n).run (emit src ws) = .ok (words,trace) ∧
      pool.file.bytes (emit src ws)=pool.file.bytes src ∧ ∀ w ∈ words,
        f.read (emit src ws) w.pos w.len = f.read src w.pos w.len ∧
        (requirementAt f sec.file ⟨true,w,strings,strings⟩).run (emit src ws) =
          (requirementAt f sec.file ⟨true,w,strings,strings⟩).run src

private def enroll (src : ByteArray) (ws : Words) (v : View) (si : ClassView.Section × Nat) :
    Except String (PLift (Permissions src ws v si.1 si.2)) := do
  let (sec,i) := si
  if kind : sec.kind ≠ 0x6ffffffe then return ⟨fun h => False.elim (kind h)⟩
  let ⟨maybe,hp⟩ := (show {x // v.sections[sec.link]?=x} from ⟨_,rfl⟩)
  let some pool := maybe | throw "missing section VERNEED pool"
  let ⟨poolOk⟩ ← keep src ws pool.file
  let f := v.format
  let n := f.field src f.sectionTable (v.shBase i) .info
  let strings := StringTable.mk (pool.file.bytes src)
  let ⟨(words,trace),old,fresh⟩ ← replay src ws (versions f sec.file sec.file.pos n)
  let ⟨rights⟩ ← allReads (P := fun w => f.read (emit src ws) w.pos w.len = f.read src w.pos w.len ∧
      (requirementAt f sec.file ⟨true,w,strings,strings⟩).run (emit src ws) =
        (requirementAt f sec.file ⟨true,w,strings,strings⟩).run src) words fun w _ => do
    let ⟨lic⟩ ← needProof (Licensed src ws [w]) "changed linked provider word"
    let bound := (lic.2 w (List.mem_singleton_self w)).1
    let ⟨_,a,b⟩ ← replay src ws (requirementAt f sec.file ⟨true,w,strings,strings⟩)
    return ⟨w.read_congr (emit_read lic (List.mem_singleton_self w)) bound emit_size f _ _ (by omega) (by omega),
      b.trans a.symm⟩
  return ⟨fun _ pool' eq => by
    have same := Option.some.inj (hp.symm.trans eq)
    subst pool'
    exact ⟨words,trace,old,fresh,poolOk,rights⟩⟩

private theorem mapped {f g : α → Except String β} (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.mapM_cons,h a List.mem_cons_self,ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem filtered {f g : α → Except String (Option β)} (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    xs.filterMapM f = xs.filterMapM g := by
  simpa only [List.unattach_attach] using (List.filterMapM_subtype (l:=xs.attach) (f:=fun x => f x.val) (g:=f) (fun _ _ => rfl) |>.symm) |>.trans
    (List.filterMapM_subtype (l:=xs.attach) (f:=fun x => f x.val) (g:=g) h)

def linked (s : ModeWitness.Source src text tag) (cap : ModeVirtual.Capture s) :
    Except String {z // PathVersionNeeds.sections src s.v=.ok z ∧ PathVersionNeeds.sections (emit src s.ws) s.v=.ok z} := do
  let ⟨z,old⟩ ← readOriginal (PathVersionNeeds.sections src s.v)
  let ⟨rights⟩ ← allReads (P:= fun (si : ClassView.Section × Nat) => Permissions src s.ws s.v si.1 si.2)
    s.v.sections.zipIdx.toList fun si _ => enroll src s.ws s.v si
  return ⟨z,old,by
    apply Eq.trans _ old
    simp only [PathVersionNeeds.sections, PathVersionNeeds.sectionsWith, Array.toList_filterMapM]
    apply filtered
    intro ⟨sec,i⟩ mem
    have bound := (Array.mem_zipIdx (⟨mem⟩ : (sec,i) ∈ s.v.sections.zipIdx)).2.1
    dsimp only
    by_cases kind : sec.kind = 0x6ffffffe
    · cases hp : s.v.sections[sec.link]? with
      | none => simp [kind]
      | some pool =>
        obtain ⟨words,trace,first,second,frame,per⟩ := rights _ mem kind pool hp
        simp only [kind,beq_self_eq_true,bne, Bool.not_true, Bool.false_eq_true,↓reduceIte,
          pure_bind,emit_size,cap.headerSource.sectionFields s.seen i (by simpa using bound),
          first,second,frame]
        apply bind_congr; intro _
        apply bind_congr; intro _
        dsimp only [Bind.bind, Except.bind]
        congr 1
        apply mapped
        intro w member
        rw [(per w member).1,(per w member).2]
    · simp [kind]⟩

end ModeVersions
