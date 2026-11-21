import DirectoryRead
import NoteRights
import PublicationResources
open Patchelf Elf ClassView StoredNeeded I386Image
namespace CacheRights
private def key (origin : Span → Span) (a : RuntimeNoteArea) :=
  (a.segment,(origin a.area).pos,(origin a.area).len,a.alignment,a.sharedOrigin)
private def moved (p : Model) (a : Span) : Span := ⟨I386Insertion.physical p.cut p.advance a.pos,a.len⟩
private def indexes (d : Directory) := d.1.sections.map ClassView.Section.name
private def named (ns : ByteArray) (idxs : Array Nat) :=
  idxs.any fun name => (StringTable.mk ns).lookup name == some ".note.nixos.ldcache".toUTF8
private def selected (r : Option α) : Except String {v // r=some v} :=
  match r with | some v => .ok ⟨v,rfl⟩ | none => .error "missing section name table"
private theorem got {e : Except String α} (h : e=.ok x) : getRead e = .ok ⟨x,h⟩ := by cases h; rfl
set_option maxHeartbeats 200000 in
structure Result (input : ByteArray) (p : Model) (g : p.Frame) : Prop where
  original : ∃ ss, (noRuntimeCache input.size).run input=.ok ((),ss)
  emitted : ∃ ss, (noRuntimeCache p.out.size).run p.out=.ok ((),ss)
  sparse : (p.cacheReads input g).isOk=true

def admit (input : ByteArray) (p : Model) (g : p.Frame) :
    Except String (PLift (Result input p g)) := do
  let ⟨(old,initial),base⟩ ← getRead ((tables input.size).run input)
  let ⟨(cur,hs),tab⟩ ← getRead ((tables p.size).readWith p.window)
  let ⟨origNames,hn0⟩ ← selected old.1.sections[old.1.names]?
  let ⟨ns,hns⟩ ← selected cur.1.sections[cur.1.names]?
  let ⟨nameTable⟩ ← demand (cur.1.names=old.1.names ∧ indexes cur=indexes old ∧
    origNames.kind=3 ∧ ns.kind=3 ∧ origNames.file.pos=(p.oldWindow ns.file).pos ∧
    origNames.file.len=ns.file.len ∧ p.window ns.file=origNames.file.bytes input)
    "section-name selectors or their spelling table changed"
  let ⟨absence⟩ ← demand (named (origNames.file.bytes input) (indexes old)=false) "original cache section name"
  let ⟨ls,lsEq⟩ ← getRead (runtimeNoteAreas old.1 input.size old.2.1)
  let ⟨xs,areas⟩ ← getRead (runtimeNoteAreas cur.1 p.size cur.2.1)
  let ⟨roles⟩ ← demand (ls.map (key id) = xs.map (key p.oldWindow) ∧ old.1.format.wide=cur.1.format.wide ∧
    old.1.format.msb=cur.1.format.msb) "NOTE roles changed across file placement"
  let ⟨coverage⟩ ← demand (∀ w ∈ hs ++ ns.file :: xs.map RuntimeNoteArea.area, p.Aperture w) "unbacked source cache window"
  let ⟨seen⟩ ← demand (∀ a ∈ ls, let bs := a.area.bytes input; let now := p.window (moved p a.area)
    now.size=bs.size ∧ now.size=a.area.len ∧ a.alignment≥4 ∧
    headers old.1.format bs now (fun n => (n+a.alignment-1)/a.alignment*a.alignment) 0 (bs.size/12+1)=true)
    "original NOTE header or cache owner unsupported"
  return ⟨by
    have fmt : old.1.format = cur.1.format := by
      cases h : old.1.format with | mk w b =>
        cases k : cur.1.format with | mk x y => simpa [h,k] using roles.2
    have n := nameTable.2.1
    have same := nameTable.2.2.2.2.2.2
    have no : (cur.1.sections.any fun sec => (StringTable.mk (p.window ns.file)).lookup sec.name ==
        some ".note.nixos.ldcache".toUTF8)=false := by
      have z : named (p.window ns.file) (indexes cur) = false := by rwa [same,n]
      simpa only [named,indexes,Array.any_map] using z
    have notes (a : RuntimeNoteArea) (mem : a∈xs) : cacheNotesIn old.1.format a (p.window a.area)=.ok [] := by
      have origin := List.mem_map_of_mem (f:=key p.oldWindow) mem
      rw [← roles.1] at origin
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp origin
      have reach := coverage a.area (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (f:=RuntimeNoteArea.area) mem)))
      simp only [key,id_eq,Prod.mk.injEq] at eq
      have place : moved p b.area = a.area := by
        have x := (congrArg (I386Insertion.physical p.cut p.advance) eq.2.1).trans reach.1
        exact (congrArg (fun i => Span.mk i b.area.len) x).trans
          (congrArg (Span.mk a.area.pos) eq.2.2.1)
      have data := seen b hb
      simp only [place,eq.2.2.1,eq.2.2.2.1] at data
      exact notesEmpty _ _ _ _ data.1 data.2.1 data.2.2.1 data.2.2.2
    rw [fmt] at notes
    have seenQ := success cur p.window p.size tab hns nameTable.2.2.2.1 no areas notes
    have oldNotes (b : RuntimeNoteArea) (hb : b∈ls) : cacheNotesIn old.1.format b (b.area.bytes input)=.ok [] := by
      obtain ⟨size,fit,align,fields⟩ := seen b hb
      exact notesEmpty _ _ _ _ rfl (size.symm.trans fit) align (originalHeaders _ _ _ _ _ _ fields)
    have oldName : (old.1.sections.any fun sec => (StringTable.mk (origNames.file.bytes input)).lookup sec.name ==
        some ".note.nixos.ldcache".toUTF8)=false := by
      simpa only [named,indexes,Array.any_map] using absence
    have first := success old (·.bytes input) input.size base hn0 nameTable.2.2.1 oldName lsEq oldNotes
    refine ⟨⟨_,first⟩,⟨hs ++ ns.file :: xs.map RuntimeNoteArea.area,?_⟩,?_⟩
    · rw [placed_size _ _ g.install]
      exact (noRuntimeCache p.size).replayWith seenQ (fun w hw => Model.window_eq g (coverage w hw))
    · simp only [Model.cacheReads,got seenQ,Bind.bind,Except.bind,demand,dif_pos coverage]
      rfl⟩
end CacheRights
#print axioms CacheRights.admit
