import GroupNine
open Patchelf Elf ClassView StoredNeeded ModeCommand
namespace GroupNine
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
set_option linter.unusedSimpArgs false
abbrev Counted (rs : Array (Nat × ByteArray)) := rs.countP (pathTag ·.1) == 1
private theorem singleFacts (good : single text rs=true) :
    Counted rs=true ∧ setPathRefs tag none rs=setPathRefs tag (some text) rs := by
  have h : (rs.filter (fun r => pathTag r.1)).map Prod.snd=#[text] := by
    exact eq_of_beq good
  constructor
  · have size := congrArg Array.size h
    simpa [Counted,Array.countP_eq_size_filter] using size
  · apply Array.map_congr_left
    rintro ⟨k,n⟩ mem
    by_cases path : pathTag k=true
    · have kept : (k,n)∈rs.filter (fun r => pathTag r.1) := Array.mem_filter.mpr ⟨mem,path⟩
      have ptr := Array.mem_map_of_mem (f:=Prod.snd) kept
      rw [h] at ptr
      have eq : n=text := by simpa using ptr
      simp [setPathRefs,path,eq]
    · simp [setPathRefs,path]

abbrev Observed (src out text : ByteArray) (tag : Nat) := ∃ v w linked old,
  view src=.ok v ∧ view out=.ok w ∧ v.dynamicStrings src=.ok linked ∧ v.mipsRoles src false=.ok old ∧
  (Counted linked && old.all (fun (_,rs) => rs.all (fun (_,refs) => Counted refs)))=true ∧
  w.dynamicStrings out=.ok (setPathRefs tag (some text) linked) ∧
  w.mipsRoles out false=.ok (old.map fun (page,roles) => (page,roles.map fun (debug,refs) =>
    (debug,setPathRefs tag (some text) refs)))

theorem requested (h : ModeCommand.Observations src out text tag) : Observed src out text tag := by
  obtain ⟨v,w,linked,next,old,new_,hv,hw,hl,hn,ho,hf,one,same⟩ := h
  obtain ⟨oneL,oneR⟩ := Bool.and_eq_true_iff.mp one
  obtain ⟨link,role⟩ := Bool.and_eq_true_iff.mp same
  have all := List.all_eq_true.mp oneR
  obtain ⟨count,action⟩ := singleFacts (tag:=tag) oneL
  refine ⟨v,w,linked,old,hv,hw,hl,ho,Bool.and_eq_true_iff.mpr ⟨count,?_⟩,?_,?_⟩
  · apply List.all_eq_true.mpr
    rintro ⟨p,rs⟩ member
    apply List.all_eq_true.mpr
    rintro ⟨d,rows⟩ row
    exact (singleFacts (tag:=tag) (List.all_eq_true.mp (all _ member) _ row)).1
  · rw [hn,eq_of_beq link,action]
  · rw [hf,eq_of_beq role]
    apply congrArg Except.ok
    apply List.map_congr_left
    rintro ⟨p,rs⟩ mem
    apply congrArg (Prod.mk p)
    apply List.map_congr_left
    rintro ⟨d,refs⟩ row
    exact congrArg (Prod.mk d) (singleFacts (tag:=tag) (List.all_eq_true.mp (all _ mem) _ row)).2
end GroupNine
#print axioms GroupNine.requested
