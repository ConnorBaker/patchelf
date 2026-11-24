import Editor.Dynamic
import Batteries.Tactic.OpenPrivate
open Editor Editor.Header Editor.Dynamic
open private require mapped unique from Editor.Dynamic
namespace Joint
def f : Format := ⟨true,false⟩
def programs : Array Entry := #[
  ⟨64,1,⟨0,114784⟩,0,114784,5,65536,0⟩,
  ⟨120,1,⟨129624,1456⟩,195160,1464,6,65536,0⟩,
  ⟨176,2,⟨129976,576⟩,195512,576,6,8,0⟩,
  ⟨232,1685382480,⟨105664,1108⟩,105664,1108,4,4,0⟩,
  ⟨288,1685382481,⟨0,0⟩,0,0,6,16,0⟩,
  ⟨344,1685382482,⟨129624,1448⟩,195160,1448,4,1,0⟩]
def unobserved (spans : List Area) :=
  f.read ⟨(f.encode 64 8).data.mapIdx fun j b => if spans.any (·.covers ⟨32+j,1⟩) then b else 0⟩ 0 8 = .ok 0
def clear (s : MemorySupport) (n : Nat) :=
  s.destinations.all fun a => !a.overlaps ⟨64,336⟩ && !a.overlaps ⟨262144,n⟩
def rows (note : Bool) : Nat := if note then 8 else 7
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
def active (src load : ByteArray) (note : Bool) :=
  let old := (Area.mk 64 336).bytes src
  if note then old ++ load ++ emit (zeros 56) [(0,f.encode 4 4),(f.programFlags,f.encode 4 4)]
  else old ++ load
def newLoad (n : Nat) := emit (zeros 56) [(0,f.encode 1 4),(f.programFlags,f.encode 4 4),
  f.putWord 0 (f.rowOffset true) 262144,f.putWord 0 (f.rowAddress true) 262144,f.putWord 0 f.physical 262144,
  f.putWord 0 (f.rowSize true) n,f.putWord 0 f.memorySize n,f.putWord 0 (f.rowAlignment true) 65536]
def plan (src body : ByteArray) (note : Bool) : Writes :=
  let n := rows note*56
  [(32,f.encode 262144 8),(56,f.encode (rows note) 2),
   (src.size,zeros (262144-src.size) ++ (active src (newLoad (n+body.size)) note).copySlice 0 (zeros n) 0 n ++ body)]
set_option linter.unusedSimpArgs false
set_option maxRecDepth 30000
set_option maxHeartbeats 1500000
theorem chosen (note : Bool) (src body : ByteArray) (ss : Array Entry) (md : List Area) (s : MemorySupport) (spans : List Area)
    (fmt : format src = f) (extent : src.size ≤ 196624) (typ : f.read src 16 2 = .ok 3)
    (bits : unobserved spans) (dests : clear s (rows note*56) = true) (room : 262144+(rows note*56+body.size) < f.limit) :
    let n := rows note*56
    freshPlace src body programs ss md s spans (if note then 4 else 1) none (if note then some 4 else none) =
      .ok (262144+n,262144+n,plan src body note) := by
  cases note <;> simp only [plan,rows,Bool.false_eq_true,↓reduceIte,Nat.reduceMul,Nat.reduceAdd] at *
  all_goals
    unfold freshPlace
    simp only [fmt,typ,Option.isSome_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Option.getD_none]
    rw [show pageSizes.reverse.find? (compatible programs) = some 65536 by
      simp only [pageSizes,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.find?_cons,compatible,←Array.all_toList]; decide]
    unfold unobserved at bits
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
    conv => lhs; whnf
    erw [bits]
    have first (n : Nat) : firstFree [] 196624 65536 n = 262144 := by rfl
    simp only [Option.isNone_none,↓reduceIte]
    have start : max (0+src.size) 196624 = 196624 := by simp [Nat.max_eq_right extent]
    erw [start,first]
    have joint : 262144 - src.size ≤ 4194304 := by omega
    simp [joint,show f.width=8 from rfl]
    unfold clear at dests
    erw [dests]
    simp [show f.width=8 from rfl,show f.stride true=56 from rfl,show programs.size=6 from rfl,
      show f.limit=18446744073709551616 from rfl, Nat.add_assoc] at *
    simp only [room,decide_true,Bool.true_and,show programs.toList.filter (·.kind == 6) = [] from rfl]
    simp only [show programs.any (fun a => a.kind == 3) 0 6 = false by change programs.any _ = false; rw [←Array.any_toList]; decide,require,bind,Except.bind,pure,Except.pure, Bool.not_false,Bool.or_true,↓reduceIte]
    conv => lhs; whnf
    have cut : programs.find? (fun a => decide (a.kind=1) && decide (262144<a.va)) = none := by
      rw [←Array.find?_toList]; simp only [programs, List.find?_cons, Array.toList_append]; rfl
    simp [cut,active,zeros,ByteArray.append_assoc]
    exact ⟨rfl,rfl,rfl⟩
end Joint
