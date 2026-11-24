import Editor.Dynamic
import Editor.ResolutionSearch
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Editor.Dynamic
open private Image Image.mk Image.active Image.pool Image.names Image.dynamic Image.strtab Image.load Image.ps
  Image.metadata Image.pointer Image.length Image.ss Row Row.tag Row.value image stringTag require namedIn?
  sourcePages effectiveRead from Editor.Dynamic
namespace Check

theorem defaultNames (v : Image) : Image.names v =
    ((Image.active v).filter (fun r => stringTag (Row.tag r))).mapM (fun r => do
      return (Row.tag r,← StringPool.lookup (Image.pool v) (Row.value r))) := rfl

private def oldRows (v : Image) : Image := Image.mk (Image.ss v) (Image.ps v) (Image.metadata v) (Image.strtab v)
  (Image.load v) (Image.dynamic v) (Image.pointer v) (Image.length v)
  ((Image.active v).filter (fun r => Row.tag r != 14)) (Image.pool v)

theorem oneFilter (v : Image) :
    Image.names v (fun t => t != 14 && stringTag t) =
      Image.names (oldRows v) := by
  simp only [Image.names,oldRows,List.filter_filter]
  simp only [Bool.and_comm]

def previous (b : ByteArray) : Except String (Option Names) := do
  let scope ← namedScope b
  let some dyn ← namedIn? scope ".dynamic" | return none
  let some pool ← namedIn? scope ".dynstr" | return none
  let v ← image b
  let worlds := sourcePages (Image.ps v) (some (Image.strtab v,(Image.load v).info))
  require (dyn.base == (Image.dynamic v).base && pool.base == (Image.strtab v).base && [dyn,pool].all
    (fun s => effectiveRead (Image.ps v) worlds s.file.pos s.va s.file.len)) "resolution cache string owners differ"
  return some (← Image.names (oldRows v))

theorem sameCache (b : ByteArray) : namedNames? b = previous b := by
  simp only [namedNames?,previous,oneFilter]
  rfl

end Check

open Editor.ResolutionSearch in
theorem cache_ignores_soname [Monad m] (hint readable : ByteArray → m Bool)
    (ns : List (Nat × ByteArray)) (trace : Option (ByteArray → m Unit)) :
    resolve hint readable (ns.filter (·.1 != 14)) trace = resolve hint readable ns trace := by
  have paths (tag : Nat) (ne : tag ≠ 14) :
      (ns.filter (·.1 != 14)).findRev? (·.1 == tag) = ns.findRev? (·.1 == tag) := by
    simp only [List.findRev?_eq_find?_reverse,← List.filter_reverse,List.find?_filter]
    congr 1
    funext r; by_cases h : r.1 = 14 <;> by_cases t : r.1 = tag <;> simp_all
  let dep := fun (r : Nat × ByteArray) => if r.1 == 1 then some r.2 else none
  have needed : (ns.filter (·.1 != 14)).filterMap dep = ns.filterMap dep := by
    rw [List.filterMap_filter]; congr 1; funext r; by_cases h : r.1 = 14 <;> simp [h,dep]
  unfold resolve
  rw [paths 29 (by decide),paths 15 (by decide)]
  dsimp only [dep] at needed
  rw [needed]
