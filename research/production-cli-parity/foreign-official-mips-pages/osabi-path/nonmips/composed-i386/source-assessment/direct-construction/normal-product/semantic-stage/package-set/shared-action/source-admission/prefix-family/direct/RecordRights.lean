import MappedRights
import Patchelf.Elf.SourceInsertion.PairedRetention
import Patchelf.Elf.SourceInsertion.WindowCache
open Patchelf Elf ClassView I386Image DirectRelocations I386Relocations
namespace PrefixFamily

structure RecordAt (p : Model) (pages : List LoadPages) (addr : Nat) (raw : ByteArray) where
  pos : Nat
  backed : Backed p pages addr raw.size pos
  window : p.Aperture ⟨pos,raw.size⟩
  bytes : p.window ⟨pos,raw.size⟩=raw

theorem mapped_record (p : Model) (f : p.Frame) (g : Geometry p) (r : RecordAt p g.pages addr raw) :
    ∃ x, p.mappedBytes f g addr raw.size=.ok x ∧ x.val=raw := by
  obtain ⟨⟨pos,hb⟩,h,e⟩ := backed_origin p f g r.backed
  change pos=r.pos at e
  subst pos
  obtain ⟨_,_⟩ := hb
  unfold Model.mappedBytes
  simp only [h,bind,Except.bind]
  have win := r.window
  obtain ⟨a,b,c⟩ := win
  simp only [Model.oldWindow] at a b c
  simp (disch := exact ⟨a,b,c⟩) only [granted]
  refine ⟨_,rfl,?_⟩
  simpa only [Model.window,Model.oldWindow,sparse,dif_pos b] using r.bytes

theorem selected_at (pair : Pair) (h : pair.Selected rows) :
    select pair rows=.ok ⟨h⟩ := by
  have all (k : Fin pair.coordinates.length) :
      (coord rows pair.coordinates[k].1).toOption=some pair.coordinates[k].2 := by
    exact congrArg Except.toOption (h pair.coordinates[k] (List.getElem_mem ..))
  unfold select
  simp only [granted all,bind,Except.bind,pure,Except.pure]

theorem req_at (h : coord rows k=.ok (some x)) : required rows k=.ok x := by
  unfold required; rw [h]; rfl

structure Records (p : Model) (pages : List LoadPages) (ext : Span) (rows : Rows) where
  pair : Pair
  selected : pair.Selected rows
  rel : RecordAt p pages pair.rel pair.plain
  plt : RecordAt p pages pair.plt pair.jumps
  format : ext.len≠0 ∧ p.format.word=4 ∧ pair.plain.size≠0 ∧ pair.plain.size%8=0 ∧
    pair.jumps.size≠0 ∧ pair.jumps.size%8=0 ∧ relativeOffsets p.format 17 pair.plain=#[] ∧
    relativeOffsets p.format 17 pair.jumps=#[]
  original : relocationViews p.src View.i386ProgramRoles sample=.ok (p.format,[pair.sampled,pair.sampled])

theorem paired_at (p : Model) (f : p.Frame) (g : Geometry p) (rows : Rows)
    (seen : p.v.activeRuntimeRows p.out g.ext.pos g.ext.len (some g.pages)=.ok rows)
    (r : Records p g.pages g.ext rows) :
    ∃ x, p.pairedReadings f g rows seen=.ok x ∧ x.val=r.pair.sampled := by
  obtain ⟨⟨a,ha⟩,ra,ea⟩ := mapped_record p f g r.rel
  obtain ⟨⟨b,hb⟩,rb,eb⟩ := mapped_record p f g r.plt
  change a=r.pair.plain at ea; change b=r.pair.jumps at eb
  subst a; subst b
  have at17 := req_at (r.selected (17,some r.pair.rel) (by simp [Pair.coordinates]))
  have at23 := req_at (r.selected (23,some r.pair.plt) (by simp [Pair.coordinates]))
  have at18 := req_at (r.selected (18,some r.pair.plain.size) (by simp [Pair.coordinates]))
  have at2 := req_at (r.selected (2,some r.pair.jumps.size) (by simp [Pair.coordinates]))
  unfold Model.pairedReadings
  simp only [at17,at23,at18,at2,ra,rb,bind,Except.bind]
  erw [selected_at _ r.selected]
  simp (disch := exact ⟨rfl,rfl,r.format⟩) only [granted]
  exact ⟨_,rfl,rfl⟩

theorem retained_at (p : Model) (f : p.Frame) (g : Geometry p) (rows : Rows)
    (seen : p.v.activeRuntimeRows p.out g.ext.pos g.ext.len (some g.pages)=.ok rows)
    (r : Records p g.pages g.ext rows) :
    ∃ x, p.relocations f g rows seen=.ok x := by
  have at23 := r.selected (23,some r.pair.plt) (by simp [Pair.coordinates])
  obtain ⟨⟨rs,hr⟩,ok,e⟩ := paired_at p f g rows seen r
  change rs=r.pair.sampled at e; subst rs
  unfold Model.relocations
  simp only [at23,Option.isSome_some,if_true,ok,read_ok r.original,bind,Except.bind]
  have taut (b : Bool) (p : Prop) [Decidable p] :
      (b=false ∧ ¬p ∨ b=true ∨ p) := by cases b <;> by_cases h : p <;> simp [h]
  simp [demand,Pair.sampled,pure,Except.pure,taut]
  exact ⟨⟨paired_fromReads _ _ _ _ _ _ r.original hr (by simp [Pair.sampled,taut])⟩,True.intro⟩
end PrefixFamily
#print axioms PrefixFamily.retained_at
