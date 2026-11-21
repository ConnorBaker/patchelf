import ReachedJudge
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Projection
open Patchelf.Research MappedPathSet CacheRoles
open Lean in
macro "physicalJudge" : term => return mkIdent ((Name.num `_private.SelectSchedules 0).str "CacheRoleMode" |>.str "atJudge")
namespace CacheRoleMode
theorem admitted (force : Bool) (src text : ByteArray) (xs ys : Words) (v : View)
    (lx : Licensed src xs []) (ly : Licensed src ys [])
    (old : SourceCoordinate src xs v.format a p) (fresh : SourceCoordinate src ys v.format b q)
    (hx : pathRoleStrings p a = .ok x) (hy : pathRoleStrings q b = .ok y)
    (sameCount : fresh.count = old.count)
    (tagValues : ∀ i : Fin old.count, rowAt v.format src ys fresh.table i = SearchRole.retag force (rowAt v.format src xs old.table i))
    (one : ((Array.ofFn fun i : Fin old.count => rowAt v.format src xs old.table i).filter (fun r => pathTag r.1)).size = 1)
    (cells : LiveCells (window src xs old.poolFile) (window src ys fresh.poolFile) text
      (Array.ofFn fun i : Fin old.count => rowAt v.format src xs old.table i))
    (plain : StringTable.findNullFrom text 0 0 = none) (nonempty : text.isEmpty=false) :
    (physicalJudge force src text xs ys v ly a p x b q y old fresh hx hy).isOk=true := by
  rw [site_eq]
  obtain ⟨s,n,h,⟨sl,hs,ha⟩,hp⟩ := old
  obtain ⟨t,m,k,⟨tl,ht,hb⟩,hq⟩ := fresh
  dsimp at sameCount tagValues one cells
  subst m
  subst a
  subst b
  obtain ⟨u,z,ru,rz,success⟩ := reached_fields hs ht tagValues one cells plain nonempty
  simp only [←window_eq lx,←window_eq ly,hp,hq] at ru rz success
  cases Except.ok.inj (ru.symm.trans hx)
  cases Except.ok.inj (rz.symm.trans hy)
  exact success
end CacheRoleMode
#print axioms CacheRoleMode.admitted

theorem CacheRoleMode.expected_some (read : SearchRole.Readable p rows)
    (member : r ∈ rows) (selected : pathStringTag r.1=true) (text : ByteArray) :
    (if pathTag r.1 then some text else (StringTable.mk p).lookup r.2).isSome=true := by
  cases tag : pathTag r.1
  · simpa only [tag,Bool.false_eq_true,if_false] using read r member selected tag
  · simp
