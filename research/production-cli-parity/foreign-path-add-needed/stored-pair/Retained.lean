import EqualPath
import StoredPair
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace Patchelf.CLI.ForeignCompound

private theorem any_of_unique {items : Array α} {p : α → Bool}
    (h : uniqueIndex items p role = .ok i) : items.any p = true := by
  cases q : items.any p with
  | true => rfl
  | false =>
    have e : (items.zipIdx.filterMap fun (x,j) => if p x then some j else none) = #[] := by
      apply Array.filterMap_eq_empty_iff.mpr
      rintro ⟨x,j⟩ mem
      have no := Array.any_eq_false'.mp q x (Array.fst_mem_of_mem_zipIdx mem)
      simp [no]
    unfold uniqueIndex at h
    rw [e] at h
    contradiction

private theorem active (c : Current src text) :
    c.rows.any (fun r => r.1 == 15 || r.1 == 29) = true := by
  have h := c.rowIndex
  cases e : stringRow c.rows ⟨c.pool.file.bytes src⟩ none with
  | ok i => exact any_of_unique e
  | error why => simp [replacementRow,e,throw] at h

theorem bypass (c : Current src text) (name : ByteArray) :
    (storedPathAddition src text [name] true).toOption = none := by
  have old := active c
  let ro : SonameRole := ⟨c.dyn.file,c.rows,c.pool.file⟩
  have stop : need (!(ro.rows.any (fun r => r.1 == 15 || r.1 == 29))) "search path already present" = .error "search path already present" := by
    rw [show ro.rows = c.rows from rfl,old]; rfl
  cases ep : need (!text.isEmpty) "empty path has no insertion" with
  | error e => simp [storedPathAddition,storedPathAddPlan,ep,bind,Except.bind,Except.toOption]
  | ok u =>
    cases ed : need (c.v.i386Pages src).isNone "SONAME storage reuse requires direct runtime mapping" with
    | error e => simp [storedPathAddition,storedPathAddPlan,sonameRoles,ep,c.selected,ed,bind,Except.bind,Except.toOption]
    | ok _ =>
      cases el : need (c.v.sections[c.dyn.link]? == some c.pool) "linked SONAME pool differs" with
      | error e => simp [storedPathAddition,storedPathAddPlan,sonameRoles,ep,c.selected,ed,c.dynamic,c.strings,el,bind,Except.bind,Except.toOption]
      | ok _ =>
        cases er : c.v.directStringRole src "runtime DYNAMIC origin differs" "runtime string coordinate" "missing runtime coordinate" with
        | error e => simp [storedPathAddition,storedPathAddPlan,sonameRoles,ep,c.selected,ed,c.dynamic,c.strings,el,c.rowRead,er,bind,Except.bind,Except.toOption]
        | ok run =>
          have roles : sonameRoles c.v src = .ok [ro,run] := by
            simp [sonameRoles,ed,c.dynamic,c.strings,el,c.rowRead,er,ro,bind,Except.bind,pure,Except.pure]
          cases en : storedRolePlan c.v src name 1 true [ro,run] c.dyn with
          | error e => simp [storedPathAddition,storedPathAddPlan,ep,c.selected,roles,c.dynamic,en,bind,Except.bind,Except.toOption]
          | ok result =>
            simp [storedPathAddition,storedPathAddPlan,ep,c.selected,roles,c.dynamic,en,
              List.forIn_cons,stop,bind,Except.bind,Except.toOption]
end Patchelf.CLI.ForeignCompound
