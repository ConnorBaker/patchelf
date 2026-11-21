import CertifiedFile

open Patchelf Patchelf.Elf Patchelf.CLI ClassView MappedPathSet StoredNeeded StoredRunpath RetagPackage CanonicalFitting
namespace PackageRpath.Ordinary
open Fitting Publication Action Stored

private theorem okOf {x : Except ε α} (h : x.isOk = true) : ∃ a, x = .ok a := by
  cases x <;> simp_all [Except.isOk,Except.toBool]

/-- The source registrations elect their own tables, names, versioned imports, wire sections
    and candidate permissions. No execution of a validation or observation on the edited
    file is a premise. The original parser and canonical selector relate the two realizations. -/
theorem fromOriginal (parsed : parse src = .ok pe) (sel : Selection)
    (canonical : (select opts src text pe.elf).map Subtype.val = .ok sel)
    (os : Payload.Original src) (r : Rights src [] old linked) (acq : Action.original src = .ok ⟨(),old,linked,r⟩)
    (owned : ownership r text = .ok ()) (one : r.rows.filter Stored.path = [(sel.tag.encodeU64.toNat,sel.lo)])
    (spelling : (StringTable.mk (r.pool.bytes src)).lookup sel.lo = some oldText) (fit : text.size ≤ oldText.size)
    (pool : sel.poolAt = r.pool.pos) (limit : sel.hi = sel.lo+oldText.size)
    (room : r.pool.pos+sel.lo+oldText.size < src.size) (tags : tagWords r.head r.rows = tagPlan sel)
    (tagRoom : sel.tagAt+8 ≤ src.size)
    (tagFrame : Licensed src (tagWords r.head r.rows) [⟨r.pool.pos+sel.lo,oldText.size+1⟩])
    (license : Licensed src (words r text sel.lo oldText.size) (frame r (os.reads ++ extra)))
    (prefixOK : (prefix? src (words r text sel.lo oldText.size) (frame r (os.reads ++ extra))
      r.head (editRows id r.rows).1).isSome)
    (mapped : Windows src r.pool (words r text sel.lo oldText.size) text r.rows)
    (linkedWindows : Windows src r.head.pool.file (words r text sel.lo oldText.size) text r.rows)
    (rights : Ingress.Original src text pe.elf roles true i) (facts : FileFacts src pe roles)
    (retention : (OrdinaryRetained.selected sel src text).isOk = true)
    (wire : (OrdinaryValidity.selected sel src text).isOk = true) :
    ∃ out, Fitting.guarded src text (os.reads ++ extra) = .ok out ∧
      replaceMultiplePathsBytes opts src pe.elf text = .ok (.bytes out.val) ∧
      validateBytes out.val = .ok () ∧ Payload.Observed src out.val ∧
      VersionSupport.VersionReads src out.val roles ∧ Writes src text out.val := by
  obtain ⟨out,guarded,stage,osRead⟩ := Payload.fromSharedSource os parsed sel canonical r acq owned one
    spelling fit rfl pool limit room tags tagRoom tagFrame license prefixOK mapped linkedWindows
  obtain ⟨w,hw⟩ := okOf wire
  obtain ⟨s,hs⟩ := okOf retention
  obtain ⟨cap,checked,changed,_,versions⟩ := s.property
  have same : s.val = roles := Option.some.inj (Except.ok.inj (cap.symm.trans rights.capture))
  rw [same] at checked versions
  obtain ⟨actual,ha⟩ : ∃ a, select opts src text pe.elf = .ok a := by
    cases h : select opts src text pe.elf <;> simp_all [Except.map]
  have eqSel : actual.val = sel := by simpa [ha,Except.map] using canonical
  have image : sel.image opts src text = out.val :=
    eqSel ▸ RunResult.bytes.inj (Except.ok.inj (actual.property.symm.trans stage))
  have valid : validateBytes out.val = .ok () := image ▸ w.down
  have chk : check src roles text true out.val = .ok out.val := image ▸ checked
  exact ⟨out,guarded,stage,valid,osRead,image ▸ versions, commandOfMode parsed rights facts osRead
    (image ▸ changed) chk (firstChoice rights facts stage chk valid)⟩

end PackageRpath.Ordinary
#print axioms PackageRpath.Ordinary.fromOriginal
