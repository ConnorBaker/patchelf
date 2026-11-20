import NativeFile
namespace Patchelf.Research.NativeExtents
open Patchelf.Elf ClassView StoredNeeded Research.Soname

theorem valid_of_validation (e : ElfFile) (ok : validateElfFile e = .ok ()) : e.IsValid := by
  by_cases hv : e.IsValid
  · exact hv
  simp [validateElfFile,hv] at ok

theorem native_parse {file : ByteArray} {h : ElfHeader} (header : Parse.parseHeader file = .ok h)
    (valid : (reopened file h).IsValid) : parse file = .ok ⟨reopened file h,valid⟩ := by
  simp only [parse,header,Bind.bind,Except.bind]
  change (if hv : (reopened file h).IsValid then _ else _) = _
  rw [dif_pos valid]
  rfl

private def headerOf (src : ByteArray) : Except String {h // Parse.parseHeader src = .ok h} :=
  match Parse.parseHeader src with
  | .error _ => .error "original native header"
  | .ok h => .ok ⟨h,rfl⟩

private def validModel (e : ElfFile) : Except String (PLift (validateElfFile e = .ok ())) :=
  match validateElfFile e with
  | .error why => .error s!"native section model: {why.message}"
  | .ok () => .ok ⟨rfl⟩

/-- The file model reuses the source header, PHT, every unaffected section, and
the requested active row sequence. Its residual value is read from the original
next slot. The only validation run by this qualifier is on that source model. -/
def qualifyFile (src : ByteArray) (ws : Words) (base : Nat) (active : List DynEntry) :
    Except String (PLift (validateBytes (emit src ws) = .ok ())) := do
  let ⟨h,header⟩ ← headerOf src
  let ss := originalRows src h
  let some first := ss.find? (fun s => s.type == Layout.ShType.SHT_DYNAMIC && s.offset.val == base)
    | throw "native DYNAMIC owner"
  let ⟨owner⟩ ← demand (∀ s ∈ ss, s.type = Layout.ShType.SHT_DYNAMIC →
    s.offset.val = first.offset.val ∧ s.size.val = first.size.val) "distinct native DYNAMIC views"
  let ⟨lic⟩ ← demand (Licensed src ws (dataFrame h ss)) "native section or program support"
  let ⟨rows⟩ ← checkRows src ws first active
  let model := fileWith src h (ss.map (modified src active))
  let ⟨accept⟩ ← validModel model
  have same := actualFile h src ws active lic (fun s mem hd => by
    obtain ⟨off,sz⟩ := owner s mem hd
    simpa only [off,sz] using rows)
  have sameHeader := Parse.header_frame (emit_size (src:=src) (ws:=ws))
    (emit_read lic (s:=⟨0,64⟩) (by simp [dataFrame]))
  have val : (reopened (emit src ws) h).IsValid := same ▸ valid_of_validation model accept
  have ok := native_parse (sameHeader.trans header) val
  return ⟨by simp only [validateBytes,ok]; exact same ▸ accept⟩

end Patchelf.Research.NativeExtents
namespace Patchelf.Elf.ClassView.StoredRunpath
open StoredNeeded Patchelf.Research.NativeExtents

def nativeResources (_s : Source v src text r ss i) :=
  let p := makePlan src r ss
  qualifyFile src (PathIndex.words v.format [(p.site,i)] ++ p.fixed) r.head.dyn.file.pos
    (appendRows r.rows i)

theorem source_validated (s : Source v src text r ss i)
    (records : (qualifyingRecords s).isOk = true) (resources : (nativeResources s).isOk = true) :
    ∃ out, setClassPath src text false none page keepOld = .ok out ∧
      InsertPathEffect splitObserve src out (29,text) ∧ retainRuntimeRelocations src out = .ok () ∧
      validateBytes out = .ok () ∧ out.size = src.size := by
  obtain ⟨out,run,effect,rel⟩ := source_records s records (page:=page) (keepOld:=keepOld)
  cases h : nativeResources s with
  | error _ => simp [h,Except.isOk,Except.toBool] at resources
  | ok yes =>
    have raw := (setClassPath_stored s.viewSource s.preparation s.allocation
      (page:=page) (keepOld:=keepOld)).1
    refine ⟨out,run,effect,rel,?_⟩
    rw [Except.ok.inj (run.symm.trans raw)]
    exact ⟨yes.down,emit_size⟩
end Patchelf.Elf.ClassView.StoredRunpath
#print axioms Patchelf.Elf.ClassView.StoredRunpath.source_validated
