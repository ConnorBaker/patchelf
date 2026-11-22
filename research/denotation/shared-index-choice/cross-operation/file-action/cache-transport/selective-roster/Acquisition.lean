import Select
import OriginalReader
open Patchelf.Elf.ClassView
namespace SelectRoster

private theorem map_eq (ids : List α) (f g : α → Except String β)
    (eq : ∀ i ∈ ids, f i = g i) : ids.mapM f = ids.mapM g := by
  induction ids with
  | nil => rfl
  | cons hd rest ih =>
    rw [List.mapM_cons,List.mapM_cons,eq hd List.mem_cons_self,ih (fun i h => eq i (List.mem_cons_of_mem _ h))]

theorem acquisition (src : ByteArray) (ids : List ObjectId) (old : PackageObjectReads)
    (accepted : prior src ids = .ok old) : packageObjectReads src ids = .ok old := by
  unfold prior at accepted
  unfold packageObjectReads
  cases hv : view src with
  | error why => simp [hv,bind,Except.bind] at accepted
  | ok v =>
    cases ho : objectLocations v src with
    | error why => simp [hv,ho,bind,Except.bind] at accepted
    | ok os =>
      let get := fun (rs : List ObjectLocation) (id : ObjectId) => (do
        let some obj := rs.find? (fun o => (o.table,o.symbol) == id) | throw "missing enrolled symbol occurrence"
        need (obj.file.all (·.within src.size)) "enrolled object outside file"
        return obj : Except String ObjectLocation)
      have changed := roster ids v src os ho
      let pred := fun (o : ObjectLocation) => ids.contains (o.table,o.symbol)
      change _ = (Except.ok (os.filter pred) : Except String _) at changed
      have same : ids.mapM (get (os.filter pred)) = ids.mapM (get os) := by
        apply map_eq
        intro i mem
        unfold get
        rw [show (os.filter pred).find? (fun o => (o.table,o.symbol)==i) = _ from selected_find ids i mem os]
      simp only [hv,ho,bind,Except.bind] at accepted
      simp only [changed,bind,Except.bind]
      dsimp only [get,bind,Except.bind] at same
      erw [same]
      exact accepted

end SelectRoster
