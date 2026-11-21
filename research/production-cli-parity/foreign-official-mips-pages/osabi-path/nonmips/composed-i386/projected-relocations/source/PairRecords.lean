import Relocations
open Patchelf Elf ClassView DirectRelocations
namespace I386Relocations

structure Pair where
  rel : Nat
  plt : Nat
  plain : ByteArray
  jumps : ByteArray

def Pair.sampled (p : Pair) : Array (RelocationTable × Bool) :=
  #[(⟨17,17,some 8,none,p.plain,#[]⟩,p.plain.isEmpty || p.rel%4==0),
    (⟨23,17,some 8,none,p.jumps,#[]⟩,p.jumps.isEmpty || p.plt%4==0)]

def Pair.coordinates (p : Pair) : List (Nat × Option Nat) :=
  [(7,none),(17,some p.rel),(18,some p.plain.size),(19,some 8),(0x6ffffffa,none),
   (23,some p.plt),(2,some p.jumps.size),(20,some 17),(36,none)]

def Pair.Selected (p : Pair) (rows : Rows) :=
  ∀ k ∈ p.coordinates, coord rows k.1 = .ok k.2

theorem Pair.tables (p : Pair) (v : View) (bs : ByteArray) (layers : List LoadPages) (rows : Rows)
    (sel : p.Selected rows) (word : v.format.word=4)
    (a : v.runtimeBytes (some layers) bs p.rel p.plain.size=.ok p.plain)
    (b : v.runtimeBytes (some layers) bs p.plt p.jumps.size=.ok p.jumps)
    (sizes : p.plain.size≠0 ∧ p.plain.size%8=0 ∧ p.jumps.size≠0 ∧ p.jumps.size%8=0)
    (s : relativeOffsets v.format 17 p.plain=#[]) (t : relativeOffsets v.format 17 p.jumps=#[]) :
    v.observeRelocationRows bs (some layers) rows sample=.ok p.sampled := by
  have h7 := sel (7,none) (by simp [coordinates])
  have h17 := sel (17,some p.rel) (by simp [coordinates])
  have h18 := sel (18,some p.plain.size) (by simp [coordinates])
  have h19 := sel (19,some 8) (by simp [coordinates])
  have hcnt := sel (0x6ffffffa,none) (by simp [coordinates])
  have h23 := sel (23,some p.plt) (by simp [coordinates])
  have h2 := sel (2,some p.jumps.size) (by simp [coordinates])
  have h20 := sel (20,some 17) (by simp [coordinates])
  have h36 := sel (36,none) (by simp [coordinates])
  unfold View.observeRelocationRows
  dsimp (config := {iota := false}) only
  have key (tag : Nat) :
      View.observeRelocationRows.match_1 (fun _ => Except String (Option Nat))
        (rows.filter (·.1 == tag)) (fun _ => pure none) (fun _ x => pure (some x))
        (fun _ => throw "ambiguous runtime relocation coordinate") = coord rows tag := rfl
  simp (config := {iota := false}) only [key]
  simp [List.forIn_cons,h7,h17,h18,h19,hcnt,h23,h2,h20,h36,word,need,
    sizes.1,sizes.2.1,sizes.2.2.1,sizes.2.2.2,a,b,relativeSites,s,t,sample,sampled,
    bind,Except.bind,pure,Except.pure,Functor.map,Except.map]
end I386Relocations
