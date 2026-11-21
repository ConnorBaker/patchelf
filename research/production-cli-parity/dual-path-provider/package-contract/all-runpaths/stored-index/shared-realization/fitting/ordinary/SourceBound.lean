import Joined

open Patchelf Patchelf.Elf Patchelf.CLI ClassView StoredNeeded StoredRunpath RetagPackage
namespace PackageRpath.Fitting
open Action Stored CanonicalFitting

/-- Original occurrence, storage, ownership and window conditions suffice. The normal selector
    reads the declared original and returns source coordinates with its lower-stage equation. -/
theorem fromSharedSource (parsed : parse src = .ok pe) (s : Selection)
    (canonical : (select opts src w pe.elf).map Subtype.val = .ok s)
    (r : Rights src [] old linked) (acquired : original src = .ok ⟨(),old,linked,r⟩)
    (owned : ownership r w = .ok ()) (one : r.rows.filter path = [(s.tag.encodeU64.toNat,s.lo)])
    (spelling : (StringTable.mk (r.pool.bytes src)).lookup s.lo = some text) (fit : w.size ≤ text.size)
    (force : opts.forceRpath = true) (pool : s.poolAt = r.pool.pos)
    (limit : s.hi = s.lo+text.size) (room : r.pool.pos+s.lo+text.size < src.size)
    (tags : tagWords r.head r.rows = tagPlan s) (tagRoom : s.tagAt+8 ≤ src.size)
    (tagFrame : Licensed src (tagWords r.head r.rows) [⟨r.pool.pos+s.lo,text.size+1⟩])
    (license : Licensed src (words r w s.lo text.size) (frame r keep))
    (prefixOK : (prefix? src (words r w s.lo text.size) (frame r keep) r.head (editRows id r.rows).1).isSome)
    (mappedWindow : Windows src r.pool (words r w s.lo text.size) w r.rows)
    (linkedWindow : Windows src r.head.pool.file (words r w s.lo text.size) w r.rows) :
    ∃ out, parse src = .ok pe ∧ guarded src w keep = .ok out ∧
      out.val = emit src (words r w s.lo text.size) ∧
      replaceMultiplePathsBytes opts src pe.elf w = .ok (.bytes out.val) := by
  obtain ⟨out,success⟩ := fromOriginal r acquired one spelling fit license prefixOK mappedWindow linkedWindow
  have guardOK := (guarded_of_original r acquired owned (keep := keep)).trans success
  have hp := preparedAt r w one spelling fit
  have image : out.val = emit src (words r w s.lo text.size) := by
    simp only [construct,acquired,use,hp,Bind.bind,Except.bind] at success
    split at success <;> cases success <;> rfl
  have normal : replaceMultiplePathsBytes opts src pe.elf w = .ok (.bytes (s.image opts src w)) := by
    cases result : select opts src w pe.elf with
    | error e => simp [result,Except.map] at canonical
    | ok a =>
      have coords : a.val = s := by simpa [result,Except.map] using canonical
      exact coords ▸ a.property
  exact ⟨out,parsed,guardOK,image,normal.trans (by rw [image,← sameImage s r force pool limit room tags tagRoom tagFrame])⟩

#print axioms fromSharedSource
end PackageRpath.Fitting
