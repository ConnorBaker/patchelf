import SymbolFrame
import Patchelf.Elf.SourceInsertion.PairedRetention
open Patchelf.Elf ClassView StoredNeeded MappedVersym I386Image DirectRelocations I386Relocations
namespace ReadProjection
set_option linter.unusedSimpArgs false
private theorem roleDemands (p : Pair) (v : View) (bs : ByteArray) (layers : List LoadPages) (rows : Rows)
    (sel : p.Selected rows) (word : v.format.word=4)
    (a : v.runtimeBytes (some layers) bs p.rel p.plain.size=.ok p.plain)
    (b : v.runtimeBytes (some layers) bs p.plt p.jumps.size=.ok p.jumps)
    (sizes : p.plain.size≠0 ∧ p.plain.size%8=0 ∧ p.jumps.size≠0 ∧ p.jumps.size%8=0)
    (s : relativeOffsets v.format 17 p.plain=#[]) (t : relativeOffsets v.format 17 p.jumps=#[]) :
    v.observeRelocationRows bs (some layers) rows (fun f _ t _ => demandedCount f t)=.ok (p.sampled.map fun t => demandedCount v.format t.1) := by
  have h7 := sel (7,none) (by simp [Pair.coordinates])
  have h17 := sel (17,some p.rel) (by simp [Pair.coordinates])
  have h18 := sel (18,some p.plain.size) (by simp [Pair.coordinates])
  have h19 := sel (19,some 8) (by simp [Pair.coordinates])
  have hcnt := sel (0x6ffffffa,none) (by simp [Pair.coordinates])
  have h23 := sel (23,some p.plt) (by simp [Pair.coordinates])
  have h2 := sel (2,some p.jumps.size) (by simp [Pair.coordinates])
  have h20 := sel (20,some 17) (by simp [Pair.coordinates])
  have h36 := sel (36,none) (by simp [Pair.coordinates])
  unfold View.observeRelocationRows
  dsimp (config := {iota := false}) only
  have key (tag : Nat) :
      View.observeRelocationRows.match_1 (fun _ => Except String (Option Nat))
        (rows.filter (·.1 == tag)) (fun _ => pure none) (fun _ x => pure (some x))
        (fun _ => throw "ambiguous runtime relocation coordinate") = coord rows tag := rfl
  simp (config := {iota := false}) only [key]
  simp [List.forIn_cons,h7,h17,h18,h19,hcnt,h23,h2,h20,h36,word,need,
    sizes.1,sizes.2.1,sizes.2.2.1,sizes.2.2.2,a,b,relativeSites,s,t,sample,Pair.sampled,
    bind,Except.bind,pure,Except.pure,Functor.map,Except.map]
def captureQ (src : ByteArray) (ws : Words) (q : Q α) :
    Except String {v // eval (emit src ws) q=.ok v} := do
  let ⟨(x,reads),h⟩ ← marked (q.run src)
  let ⟨license⟩ ← demand (Licensed src ws reads) "selected source read intersects a changed word"
  have fresh := q.replay h fun _ member => emit_read license member
  return ⟨x,by simp [eval,fresh,Functor.map,Except.map]⟩
def projectedBytes (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (a n : Nat) :
    Except String {b // v.runtimeBytes (some ls) (emit src ws) a n=.ok b} := do
  let ⟨b,ok⟩ ← captureQ src ws (runtimeQ src v ls a n)
  return ⟨b,(eval_runtime emit_size v ls a n).symm.trans ok⟩
def actualDemands (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (rows : Rows) :
    Except String {ds // v.observeRelocationRows (emit src ws) (some ls) rows (fun f _ t _ => demandedCount f t)=.ok ds} := do
  let rel ← required rows 17
  let plt ← required rows 23
  let nr ← required rows 18
  let np ← required rows 2
  let ⟨a,ha⟩ ← projectedBytes src ws v ls rel nr
  let ⟨b,hb⟩ ← projectedBytes src ws v ls plt np
  let pair : Pair := ⟨rel,plt,a,b⟩
  let ⟨coords⟩ ← select pair rows
  let ⟨facts⟩ ← demand (a.size=nr ∧ b.size=np ∧ v.format.word=4 ∧ a.size≠0 ∧
    a.size%8=0 ∧ b.size≠0 ∧ b.size%8=0 ∧ relativeOffsets v.format 17 a=#[] ∧
    relativeOffsets v.format 17 b=#[]) "requires complete ordinary i386 REL and JMPREL"
  let ⟨ha',hb',fw,a0,a8,b0,b8,ra,rb⟩ := facts
  return ⟨_,roleDemands pair v (emit src ws) ls rows coords fw (ha'.symm ▸ ha) (hb'.symm ▸ hb) ⟨a0,a8,b0,b8⟩ ra rb⟩

def projectedSymbol (src : ByteArray) (ws : Words) (v : View) (ls : List LoadPages) (dyn : Nat) (rs : Rows) (pool : ByteArray) :
    Except String {r // observeRows v (emit src ws) ls dyn rs pool=.ok r} := do
  let ⟨d,rd⟩ ← actualDemands src ws v ls rs
  let ⟨h⟩ ← demand (rs.any (·.1 == 0x6ffffef5)=true ∧ rs.any (·.1 == 0x6ffffff0)=true) "requires GNU hash and VERSYM"
  let ⟨r,actual⟩ ← captureQ src ws (symbolQ v src ls dyn rs pool d)
  return ⟨r,(eval_symbol v src _ ls dyn rs pool d emit_size h.1 h.2 rd).symm.trans actual⟩
end ReadProjection
#print axioms ReadProjection.projectedSymbol
