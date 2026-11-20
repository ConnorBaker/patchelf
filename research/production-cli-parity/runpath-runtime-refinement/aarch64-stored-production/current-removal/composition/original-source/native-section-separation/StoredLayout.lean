import NativeGeometry
namespace Patchelf.Research.NativeExtents
open Patchelf.Elf ClassView StoredNeeded Research.Soname

private def sourceHeader (src : ByteArray) : Except String {h // Parse.parseHeader src = .ok h} :=
  match Parse.parseHeader src with
  | .error _ => .error "original native header"
  | .ok h => .ok ⟨h,rfl⟩

def qualify (src : ByteArray) (ws : Words) (dynOff : Nat) :
    Except String {h // Parse.parseHeader (emit src ws) = .ok h ∧ Geometry (reopened (emit src ws) h)} := do
  let ⟨h,hEq⟩ ← sourceHeader src
  let sh := originalRows src h
  let some dyn := sh.find? (fun s => s.type == Layout.ShType.SHT_DYNAMIC && s.offset.val == dynOff)
    | throw "native DYNAMIC owner"
  let ⟨owner⟩ ← demand (∀ s ∈ sh, s.type = Layout.ShType.SHT_DYNAMIC →
    s.offset.val = dyn.offset.val ∧ s.size.val = dyn.size.val) "distinct native DYNAMIC views"
  let ⟨frame⟩ ← demand (Licensed src ws (⟨0,64⟩ :: headerSpans h)) "native header support"
  let ⟨growth⟩ ← grew src ws dyn
  let ⟨room⟩ ← demand (Geometry (fileWith src h (sh.map (extended src)))) "extended section overlaps section or header table"
  have tab := sameShdrs h (src := src) (ws := ws) ⟨frame.1,fun s m => frame.2 s (List.mem_cons_of_mem _ m)⟩
  return ← (by
    refine .ok ⟨h,(Parse.header_frame (emit_size ..) (emit_read frame (List.mem_cons_self ..))).trans hEq,?_⟩
    unfold reopened originalRows
    rw [tab]
    apply geometry_map _ _ _ room
    intro s mem
    by_cases hd : s.type = Layout.ShType.SHT_DYNAMIC
    · obtain ⟨base,bound⟩ := owner s mem hd
      apply extended_size _ hd
      simpa only [base,bound] using growth
    · simpa only [extended,if_neg hd] using unaffected s hd (emit_size (src := src) (ws := ws)))

end Patchelf.Research.NativeExtents

namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded Patchelf.Research.NativeExtents

def qualifyingLayout (_s : Source v src text r ss i) :=
  let p := makePlan src r ss
  qualify src (PathIndex.words v.format [(p.site,i)] ++ p.fixed) r.head.dyn.file.pos

theorem source_layout (s : Source v src text r ss i)
    (records : (qualifyingRecords s).isOk = true) (layout : (qualifyingLayout s).isOk = true) :
    ∃ out, setClassPath src text false none page keepOld = .ok out ∧
      InsertPathEffect splitObserve src out (29,text) ∧ retainRuntimeRelocations src out = .ok () ∧
      ∃ h, Parse.parseHeader out = .ok h ∧ Geometry (reopened out h) := by
  obtain ⟨out,run,effect,rel⟩ := source_records s records (page := page) (keepOld := keepOld)
  cases eq : qualifyingLayout s with
  | error why => simp [eq,Except.isOk,Except.toBool] at layout
  | ok yes =>
    have raw := (setClassPath_stored s.viewSource s.preparation s.allocation
      (page := page) (keepOld := keepOld)).1
    refine ⟨out,run,effect,rel,yes.val,?_⟩
    rw [Except.ok.inj (run.symm.trans raw)]
    exact yes.property

end Patchelf.Elf.ClassView.StoredRunpath
#print axioms Patchelf.Elf.ClassView.StoredRunpath.source_layout
