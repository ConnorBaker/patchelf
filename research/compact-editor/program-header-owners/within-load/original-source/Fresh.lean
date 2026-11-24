import Fits
open Editor Header
open private Image Image.pool Image.strtab Image.ps Image.ss Image.metadata Image.load Image.placementReads
  nameIndex place prependBody image Image.references Dynamic.require from Editor.Dynamic
open private atIndex stored from Editor.StringPool
namespace ExistingLoad

theorem absent_from_scan (pool name : ByteArray)
    (none : ∀ i < pool.size, StringPool.lookup pool i ≠ .ok name) :
    ∀ i, StringPool.lookup pool i ≠ .ok name := by
  intro i
  by_cases h : i < pool.size
  · exact none i h
  · have empty : pool.data.extract i pool.size = #[] := Array.extract_eq_empty_of_le (by omega)
    simp [StringPool.lookup,empty]

theorem new_index (pool name : ByteArray) (clean : 0 ∉ name.data)
    (absent : ∀ i, StringPool.lookup pool i ≠ .ok name) :
    nameIndex 0 name pool = .ok (pool.size,pool ++ name.push 0) := by
  have miss : (atIndex pool name 0 <|> stored pool name) = none := by
    cases eq : (atIndex pool name 0 <|> stored pool name) with
    | none => rfl
    | some hit => exact False.elim (absent hit.val hit.property)
  simp [nameIndex,clean,StringPool.internAt,miss]

theorem staged (src name : ByteArray) (v : Image) (tag : Nat)
    (clean : 0 ∉ name.data) (absent : ∀ i, StringPool.lookup (Image.pool v) i ≠ .ok name)
    (memory : Dynamic.MemorySupport) (spans : List Area)
    (readers : Image.placementReads v src = .ok (memory,spans))
    (space : Space src (Image.ps v) (Image.ss v) (Image.metadata v) (Image.strtab v) (Image.load v)
      ((Image.pool v) ++ name.push 0).size)
    (agree : preserves src spans (assignments v src ((Image.pool v) ++ name.push 0))) (pg : Option Nat) :
    (do
      let (added,pool) ← ([name].mapM fun n => do return (tag,← nameIndex 0 n)).run (Image.pool v)
      return (added,emit src (← place v src pool pg))) =
    .ok ([(tag,(Image.pool v).size)],emit src (assignments v src ((Image.pool v) ++ name.push 0))) := by
  have idx := new_index (Image.pool v) name clean absent
  have p := place_inside v src _ pg memory spans (by simp) space readers agree
  simp [StateT.run,StateT.bind,StateT.pure,List.mapM_cons,idx,p,bind,Except.bind,pure,Except.pure]

end ExistingLoad
