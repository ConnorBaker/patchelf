import Stored
namespace PackageRpath.Comparison
open Patchelf.Elf ClassView StoredNeeded StoredRunpath RetagPackage PackageRpath.Action PackageRpath.Stored

def place (w : α) (later : Bool) (r : Nat × α) : Nat × α :=
  if path r then (15, if later then r.2 else w) else r

def rowsFor (w : α) : List (Nat × α) → List (Nat × α) × Bool
  | [] => ([],false)
  | r::rs => let (ys,b) := rowsFor w rs; (place w b r :: ys, path r || b)

def plan (r : Rights src [] old linkedOld) (geo : Geometry) (keep : List Span) (current k : Nat) : Plan := Id.run do
  let words := (if current == k then [] else [(geo.value,encode r.head.v.format geo.value.len k)]) ++ geo.tags
  let frame := r.pool :: r.head.pool.file :: r.head.field r.rows.length .tag ::
    (geo.cells.filter (fun s => !(words.any fun w => w.1==s)) ++ r.trace ++ keep)
  return ⟨words,frame,(rowsFor k r.rows).1⟩


theorem sameRows (v : α) (xs : List (Nat × α)) : rowsFor v xs = Stored.rowsFor v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [rowsFor,Stored.rowsFor,editRows,ih]; rfl

theorem samePlan (r : Rights src [] old linked) (geo : Geometry) (keep : List Span) (cur k : Nat) :
    plan r geo keep cur k = Stored.plan r geo keep cur k := by simp only [plan,Stored.plan,sameRows]

theorem sameChoice (r : Rights src [] old linked) (w : ByteArray) (keep : List Span) (cur : Nat) :
    pick (site r) w cur (fun k => decide (Enabled r (plan r (geometry r) keep cur k))) =
      pick (site r) w cur (fun k => decide (Enabled r (Stored.plan r (geometry r) keep cur k))) := by
  simp only [samePlan]

end PackageRpath.Comparison
#print axioms PackageRpath.Comparison.sameChoice
