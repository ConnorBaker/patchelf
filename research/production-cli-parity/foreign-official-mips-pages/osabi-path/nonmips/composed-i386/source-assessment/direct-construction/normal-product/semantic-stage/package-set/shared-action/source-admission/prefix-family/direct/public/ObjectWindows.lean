import ObjectGuard
import SectionRights
open Patchelf Elf ClassView StoredNeeded I386Insertion I386Image CLI I386Object
open Lean in
local macro "pv" n:ident : term => pure (mkIdent (mkPrivateNameCore `AcquiredValues (`I386Object ++ n.getId)))
open Lean in
local macro "unfoldPV" n:ident : tactic => do
  let k := mkIdent (mkPrivateNameCore `AcquiredValues (`I386Object ++ n.getId))
  `(tactic| unfold $k)
namespace PrefixFamily

def FileRight (p : Model) (src : ByteArray) (q : Span) :=
  ∃ bound : q.pos+q.len≤p.src.size, Window p.cut p.advance p.move q ∧ ModeVersions.assignedWindow p.src p.ws q bound=q.bytes src

theorem kept_at (g : p.Frame) (h : FileRight p src q) : ∃ x, kept p g src q=.ok x := by
  obtain ⟨b,w,eq⟩ := h
  unfold kept
  simp only [granted (And.intro b w),granted eq,bind,Except.bind]
  exact ⟨_,rfl⟩

def MemoryRight (p : Model) (src : ByteArray) (old pages : List LoadPages) (s : Span) :=
  (shortZero old s=true ∧ shortZero pages s=true) ∨
    (shortZero old s=false ∧ shortZero pages s=false) ∧ ∃ a, pageOrigin old s=some a ∧
      (pageOrigin pages s=some (moved p ⟨a,s.len⟩).pos ∧ a+s.len≤src.size ∧
      (moved p ⟨a,s.len⟩).pos+s.len≤p.size) ∧ FileRight p src ⟨a,s.len⟩

theorem memory_at (f : p.Frame) (g : Geometry p) (h : MemoryRight p src ls g.pages s) :
    ∃ x, memory p f g src v ls s=.ok x := by
  unfold memory
  rcases h with z | ⟨off,a,orig,other,rights⟩
  · simp only [dif_pos z]; exact ⟨_,rfl⟩
  · obtain ⟨x,hx⟩ := kept_at f rights
    have no : ¬(shortZero ls s=true ∧ shortZero g.pages s=true) := by simp [off.1]
    simp only [dif_neg no,granted off,bind,Except.bind,pure,Except.pure]
    split
    · rename_i impossible; rw [orig] at impossible; contradiction
    · rename_i pos chosen; cases Option.some.inj (orig.symm.trans chosen)
      rw [granted other,hx]; exact ⟨_,rfl⟩

theorem values_at (f : p.Frame) (g : Geometry p) (xs : List ObjectLocation)
    (fileRights : ∀ o∈xs, ∀ q, o.file=some q → FileRight p src q)
    (memoryRights : ∀ o∈xs, MemoryRight p src ls g.pages o.memory) :
    ∃ x, (pv values) p f g src v ls xs=.ok x := by
  induction xs with
  | nil => exact ⟨_,rfl⟩
  | cons o xs ih =>
    obtain ⟨x,mem⟩ := memory_at (v:=v) f g (memoryRights o (by simp))
    obtain ⟨y,rest⟩ := ih (fun obj ho => fileRights obj (by simp [ho])) (fun obj ho => memoryRights obj (by simp [ho]))
    have loc : ∃ z, (pv file) p f src o=.ok z := by
      have needed := fileRights o (by simp)
      cases o with | mk name value opt mem =>
        cases opt with
        | none => exact ⟨_,rfl⟩
        | some q =>
          obtain ⟨_,disk⟩ := kept_at f (needed q rfl)
          unfoldPV file; dsimp only
          simp only [disk,bind,Except.bind]; exact ⟨_,rfl⟩
    obtain ⟨_,disk⟩ := loc
    unfoldPV values
    simp only [disk,mem,rest,bind,Except.bind]; exact ⟨_,rfl⟩

structure ObjectWindows (p : Model) (pages : List LoadPages) (src : ByteArray) where
  v : View
  mapped : List LoadPages
  objects : List ObjectLocation
  view : ClassView.view src=.ok v
  pagesRead : v.i386Pages src=some mapped
  original : objectLocations v src=.ok objects
  model : ModelLocations p=.ok (objects.map (movedLocation p))
  headers : ∀ i : Fin p.v.sections.size, p.support p.format.sectionTable (p.v.shBase i)
  bounded : ∀ a∈p.v.sections.zipIdx.toList, a.1.kind=2 ∨ a.1.kind=11 →
    ∀ j : Fin (a.1.file.len/p.format.symbol.size), p.support p.format.symbol (a.1.file.pos+j.val*p.format.symbol.size)
  observed : ∃ vs, objectValues v src mapped objects=.ok vs
  files : ∀ o∈objects, ∀ q,o.file=some q → FileRight p src q
  memory : ∀ o∈objects, MemoryRight p src mapped pages o.memory

theorem objects_at (p : Model) (f : p.Frame) (g : Geometry p) (o : ObjectWindows p g.pages src) :
    ∃ x, acquire src p f g=.ok x := by
  have dir : ∃ x,locations p f=.ok x := by
    unfold locations
    simp only [granted o.headers,granted o.bounded,bind,Except.bind]; exact ⟨_,rfl⟩
  obtain ⟨_,loc⟩ := dir
  obtain ⟨_,fields⟩ := o.observed
  obtain ⟨_,vc⟩ := values_at (v:=o.v) f g o.objects o.files o.memory
  unfold acquire
  simp only [read_ok o.view,bind,Except.bind]
  split
  · rename_i miss; rw [o.pagesRead] at miss; contradiction
  · rename_i ls hl; cases Option.some.inj (o.pagesRead.symm.trans hl)
    simp only [read_ok o.original,read_ok o.model,granted (Eq.refl _),loc,read_ok fields,vc]
    exact ⟨_,rfl⟩
end PrefixFamily
#print axioms PrefixFamily.objects_at
