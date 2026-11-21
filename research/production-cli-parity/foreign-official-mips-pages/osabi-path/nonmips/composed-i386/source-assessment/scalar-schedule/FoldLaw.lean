import FoldFields
import WordsLaw
open Patchelf Elf ClassView StoredNeeded
open Patchelf.Research.Growth Patchelf.Research.ProductionInsertion Patchelf.Research.ClassWrites
namespace ScheduleStudy

def collect (tab sizeRow path addr size tag index : Nat) : List (Nat × Slot × Nat) :=
  ((foldStringFields [] (fun xs b s n => .ok ((b,s,n)::xs)) tab sizeRow path addr size tag index).toOption.getD []).reverse

theorem fold_emit (f : Format) (src : ByteArray) (a b p va n t i : Nat)
    (fit : ∀ o ∈ (collect a b p va n t i).map (origin f), Fits o.schema o.base src.size o.slot o.value) :
    foldStringFields src (fun buf => f.put buf f.dynamic) a b p va n t i =
      .ok (emit src (PoolAppend.schedule f 0 0 ((collect a b p va n t i).map (origin f)))) := by
  rw [← fields_emit f src _ fit]
  simp only [collect, foldStringFields, bind, Except.bind, Except.toOption, Option.getD_some]
  simp [applyStringFields, List.reverse_cons, List.foldlM]
  rfl

def main : IO Unit := do
  let f : Format := ⟨false,false⟩
  let src := ByteArray.mk (Array.replicate 8 0)
  let xs := collect 0 0 0 10 12 29 74
  let ws := PoolAppend.schedule f 0 0 (xs.map (origin f))
  let actual ← IO.ofExcept (foldStringFields src (fun b => f.put b f.dynamic) 0 0 0 10 12 29 74)
  unless actual == emit src ws && f.field actual f.dynamic 0 .value == 74 &&
      f.field actual f.dynamic 0 .tag == 29 do throw (IO.userError "chronology")
  if StoredNeeded.Licensed src ws [] then throw (IO.userError "unexpected simultaneous permit")
  IO.println "aliased values 10,12,74: last value 74; coherent simultaneous demands refused"
end ScheduleStudy

def main := ScheduleStudy.main
