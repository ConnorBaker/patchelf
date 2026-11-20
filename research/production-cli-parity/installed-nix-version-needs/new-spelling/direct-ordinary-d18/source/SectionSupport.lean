import Patchelf.Elf.PathVersionNeeds
import Patchelf.Elf.ClassViewFrame
open Patchelf.Elf Patchelf.Elf.ClassView StoredNeeded
namespace VersionSupport

def wordDemand (f : Format) (extent : Span) (strings : StringTable) (src : ByteArray) (word : Span) :
    Except String PathVersionNeeds.Demand := do
  let some provider := strings.lookup (f.read src word.pos word.len) | throw "invalid section VERNEED provider"
  let req ← (StoredNeeded.requirementAt f extent ⟨true,word,strings,strings⟩).run src
  pure (PathVersionNeeds.demand provider (unindexed req.1))

def physical (src : ByteArray) (ws : Words) (s : Span) : Prop := Licensed src ws [s]

theorem scalar {src : ByteArray} {ws : Words} {s : Span} (h : physical src ws s) (f : Format) :
    f.read (emit src ws) s.pos s.len = f.read src s.pos s.len :=
  s.read_congr (emit_read h (by simp)) (h.2 s (by simp)).1 (by simp) f _ _ (by omega) (by omega)

structure WordResource (src : ByteArray) (ws : Words) (f : Format) (s w : Span) (st : StringTable) : Prop where
  provider : physical src ws w
  requirement : ∃ r trace, (StoredNeeded.requirementAt f s ⟨true,w,st,st⟩).run src = .ok (r,trace) ∧ Licensed src ws trace

theorem word_eq {word : Span} (h : WordResource src ws f extent word strings) :
    wordDemand f extent strings (emit src ws) word = wordDemand f extent strings src word := by
  obtain ⟨r,trace,read,license⟩ := h.requirement
  rw [wordDemand,wordDemand,scalar h.provider]
  rw [((StoredNeeded.requirementAt f extent ⟨true,word,strings,strings⟩).replay read (fun _ hs => emit_read license hs)),read]

structure EntryResource (v : View) (src : ByteArray) (ws : Words) (sec : Section) (i : Nat) : Prop where
  count : physical src ws (v.format.sectionTable.locate .info (v.shBase i))
  resources : ∀ pool, v.sections[sec.link]? = some pool →
    physical src ws pool.file ∧ ∃ words trace,
      (versions v.format sec.file sec.file.pos (v.format.field src v.format.sectionTable (v.shBase i) .info)).run src = .ok (words,trace) ∧
      Licensed src ws trace ∧ ∀ w ∈ words, WordResource src ws v.format sec.file w ⟨pool.file.bytes src⟩

private theorem okBind (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl

theorem mappedEq {f g : α → Except String β} (xs : List α) (eq : ∀ a ∈ xs, f a = g a) :
    xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons,eq x (by simp),ih (fun a ha => eq a (by simp [ha]))]

private theorem filterEq {f g : α → Except String (Option β)} (xs : List α) (eq : ∀ a ∈ xs, f a = g a) :
    xs.filterMapM f = xs.filterMapM g := by
  have restricted : (fun x : {a // a ∈ xs} => f x.val) = (fun x => g x.val) := funext fun x => eq x.val x.property
  simpa using congrArg xs.attach.filterMapM restricted

theorem sections_eq (v : View) (src : ByteArray) (ws : Words)
    (qualified : ∀ p ∈ v.sections.zipIdx, p.1.kind = 0x6ffffffe → EntryResource v src ws p.1 p.2) :
    PathVersionNeeds.sections (emit src ws) v = PathVersionNeeds.sections src v := by
  simp only [PathVersionNeeds.sections,PathVersionNeeds.sectionsWith,Array.toList_filterMapM]
  apply filterEq
  intro p hp
  obtain ⟨sec,i⟩ := p
  by_cases kind : sec.kind = 0x6ffffffe
  · obtain ⟨count,res⟩ := qualified (sec,i) (Array.mem_toList_iff.mp hp) kind
    simp only [bne_iff_ne,kind,ne_eq,not_true_eq_false,if_false]
    cases find : v.sections[sec.link]? with
    | none => rfl
    | some pool =>
      obtain ⟨poolOK,words,trace,read,traceOK,wordOK⟩ := res pool find
      have counter := scalar count v.format
      change v.format.field (emit src ws) _ _ _ = v.format.field src _ _ _ at counter
      simp only [emit_size,counter,emit_read (s := pool.file) poolOK (by simp),read,
        (versions _ _ _ _).replay read (fun _ hs => emit_read traceOK hs)]
      have mapped := mappedEq words (fun w hw => word_eq (wordOK w hw))
      unfold wordDemand at mapped
      simp only [okBind] 
      dsimp only at mapped
      exact congrArg (fun (m : Except String (List PathVersionNeeds.Demand)) => do
        pure PUnit.unit
        need (sec.file.within src.size && pool.kind == 3 && pool.file.within src.size) "invalid section VERNEED extent or pool"
        need (v.format.field src v.format.sectionTable (v.shBase i) .info ≤ sec.file.len/16) "section VERNEED count exceeds extent"
        let names ← m
        pure (some names)) mapped
  · simp [kind]
end VersionSupport
#print axioms VersionSupport.sections_eq
