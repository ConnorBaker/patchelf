import SourceFile
import OriginalSuccess
import TicketInclusion
open Editor Header Dynamic Acquisition FileReading Resident
open private Image Image.ps Image.ss Image.dynamic Image.pool Image.references Image.editReads Image.dynamicObjects Image.objectValues Image.operands Reference Reference.toOperand Reference.name Operand Operand.offset Operand.width Operand.index Operand.role image hasProgram pathRetirement readings observedAt from Editor.Dynamic
open private idx role spelling from Resident
namespace Wheel

private theorem replacement (old new : ByteArray) (r : Reference) :
    let req := replaceNeeded [(old,new)]
    (req (role r,spelling r)).1 = role r ∧
    ((req (role r,spelling r)).2 ≠ spelling r → (req (role r,spelling r)).2 = new) := by
  simp only [replaceNeeded]
  split <;> simp <;> split <;> simp_all

private theorem findChanged {rs : List Reference} {req : Request}
    (roles : ∀ r ∈ rs, (req (role r,spelling r)).1 = role r)
    (diff : (readings rs).map req ≠ readings rs) :
    ∃ r, rs.find? (fun r => (req (role r,spelling r)).2 != spelling r) = some r := by
  apply Option.isSome_iff_exists.mp
  apply Classical.byContradiction
  intro hn
  have missing := Option.not_isSome_iff_eq_none.mp hn
  have no := List.find?_eq_none.mp missing
  apply diff
  simp only [readings,List.map_map]
  apply List.map_congr_left
  intro r hr
  exact Prod.ext (roles r hr) (by simpa [role,spelling] using no r hr)

def Finishes (src : ByteArray) (old new : String) :=
  ∃ before path, observe src = .ok before ∧
    ((before.find? (fun n => n.1 == .dynamic 29)).map Prod.snd) = some path ∧
    tracked before = [(.dynamic 1,old.toUTF8),(.dynamic 29,path),(.versionFile,old.toUTF8)] ∧
    before.map (replaceNeeded [(old.toUTF8,new.toUTF8)]) ≠ before ∧
    (Header.check src).toOption = some () ∧ cacheMarker src = false

set_option maxHeartbeats 2000000 in
theorem oldTicket {src old new x} (accepted : Resident.certifiedWrites src old new = some x) :
    (∃ w, Wheel.ticket src old.toUTF8 new.toUTF8 = some w ∧ w.val = (true,x.val)) ∧ Finishes src old new := by
  unfold Resident.certifiedWrites at accepted
  obtain ⟨e,source,ok⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨⟨support,hs⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨program⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨noPath⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨changed⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨path,foundPath,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨names⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨resource⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨head⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨put⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨diff⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨os,objects⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨obFrame⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨numbers⟩,mapped,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  let view := fun k => Fit.Local.inFile (NeededGeometry.shape e.tables e.f e.dyn e.str e.load e.p e.l (e.q.active k)) src
  let v := view e.q.old
  let fresh := view e.n
  let req := replaceNeeded [(old.toUTF8,new.toUTF8)]
  let ws := e.refs.foldl (writes (format src) req (winner (Image.pool v) req)) []
  change ws = _ at put
  have geo : image (emit src ws) = .ok fresh := by rw [put]; exact e.output
  refine ⟨?_,(⟨_,path,observedAt e.input e.readRefs,foundPath,names,diff,head,resource.1⟩ : Finishes ..)⟩
  have oldNames := Wheel.originalSpellings v src e.readRefs
  have roles (r : Reference) (_ : r ∈ e.refs) := (replacement old.toUTF8 new.toUTF8 r).1
  have edits (r : Reference) (_ : r ∈ e.refs) := (replacement old.toUTF8 new.toUTF8 r).2
  obtain ⟨rep,hit⟩ := findChanged roles diff
  have member := List.mem_of_find?_eq_some hit
  have raw := List.find?_some hit
  change (req (role rep,spelling rep)).2 != spelling rep at raw
  have different := bne_iff_ne.mp raw
  have want := edits rep member different
  obtain ⟨clean,elect,_⟩ := changed rep member different
  change 0 ∉ (req (role rep,spelling rep)).2.data at clean
  change firstStored (Image.pool v) (idx rep) (req (role rep,spelling rep)).2 = some _ at elect
  change (req (role rep,spelling rep)).2 = new.toUTF8 at want
  rw [want] at clean elect
  obtain ⟨choice,same⟩ := chooseOnce member (by rwa [←want,ne_comm]) oldNames ⟨_,elect⟩ clean
  have assigned := assignResident (f := format src) (winner (Image.pool v) req) false (fun _ _ _ => Or.inl rfl) roles changed
  have ops := legacyOperands src ws v fresh e.n e.refs req (e.q.mapNeeded e.n e.only) rfl rfl (Option.isSome_iff_exists.mpr ⟨_,mapped⟩)
  have preds := ResidentDomain.fromOriginal source
  rw [←put] at preds
  apply ticketResident e.input e.readRefs program hit clean roles edits assigned choice hs (okOfSome noPath) resource.1 resource.2 geo preds rfl ops _ objects rfl obFrame
  refine numbers.trans (congrArg Except.ok ?_)
  simp only [List.map_map]; apply List.map_congr_left
  intro r hr
  let n := (StringPool.internAt (Image.pool v) (idx rep) new.toUTF8 clean).index
  change Reference.toOperand (Resident.rewrite (Image.pool v) req r) = Reference.toOperand (requested req n r)
  by_cases h : (req (role r,spelling r)).2 = spelling r
  · simp only [Resident.rewrite,requested,ite_eq_left h]; rfl
  · have target := edits r hr h
    have selected := same r hr (by rwa [←target,ne_comm])
    have win : winner (Image.pool v) req r = n := by
      change (firstStored (Image.pool v) (idx r) (req (role r,spelling r)).2).getD _ = _
      change (req (role r,spelling r)).2 = _ at target
      rw [target,selected]; rfl
    simp only [Resident.rewrite,requested,ite_eq_right h,win]
end Wheel
