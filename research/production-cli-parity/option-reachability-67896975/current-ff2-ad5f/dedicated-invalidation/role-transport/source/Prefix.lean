import FixedModel
import Patchelf.Elf.SourceInsertion.RowDecoder
import Patchelf.Elf.MappedRequirements
open Patchelf Elf ClassView StoredNeeded I386Image I386Insertion
set_option smartUnfolding false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
namespace CacheRemoval
abbrev Rows := Array (Nat×Nat)
structure Prefix (p : Model) (ls : List LoadPages) (o : Nat) where
  base : Nat
  rows : Rows
  pool : ByteArray
  address : Nat
  length : Nat
  bytes : p.v.runtimeBytes (some ls) p.out address length=Except.ok pool
  dynamic : p.v.mappedDynamic p.out ls o= Except.ok (base,rows)
  poolRead : p.v.mappedPool p.out ls rows= Except.ok (address,pool)

def readPrefix (p : Model) (g : p.Frame) (ls : List LoadPages) (o : Nat) :
    Except String (Prefix p ls o) := do
  let prog := fun i => p.row p.format.program (o+i*p.format.program.size)
  let ⟨ph⟩ ← demand (∀ i : Fin p.v.segments.size, p.support p.format.program (o+i.val*p.format.program.size)) "mapped PHT span"
  have e := electDynamic p.v p.out prog o (fun i hi => rowAt_eq _ _ g.install (ph ⟨i,hi⟩))
  match ext : dynamic p.v prog with
  | #[s] =>
    let f := p.format
    let stride := f.dynamic.size
    let ⟨whole⟩ ← demand (s.len%stride=0) "partial DYNAMIC"
    match backing : pageOrigin ls s with
    | none => throw "no contiguous DYNAMIC"
    | some pos =>
      let ⟨fit⟩ ← demand (pos+s.len≤p.size) "DYNAMIC outside file"
      have bound : p.out.size=p.size := placed_size _ _ g.install
      have within : pos+s.len≤p.out.size := bound ▸ fit
      have mapped : p.v.runtimeOrigin (some ls) p.out s.pos s.len= Except.ok ⟨pos,s.len⟩ := by
        cases s; simp [View.runtimeOrigin,backing,within,need,bind,Except.bind,pure,Except.pure] at *
      let row := fun i => p.row f.dynamic (pos+i*stride)
      let rs := ((Array.range (s.len/stride)).map fun i => (row i .tag,row i .value)).takeWhile (·.1 != 0)
      let ⟨room⟩ ← demand (rs.size<s.len/stride) "no DYNAMIC terminator"
      let ⟨entries⟩ ← demand (∀ i : Fin rs.size, p.support f.dynamic (pos+i.val*stride) ∧ rs[i].1≠0 ∧
        row i .tag=rs[i].1 ∧ row i .value=rs[i].2) "DYNAMIC record schedule"
      let ⟨stop⟩ ← demand (p.support f.dynamic (pos+rs.size*stride) ∧ row rs.size .tag=0) "DYNAMIC stop"
      have parsed := CompactProof.decode_rows f p.out ⟨pos,s.len⟩ rs (by simpa [Span.within] using within) whole room
        (fun i => ⟨(entries i).2.1,((congrFun (rowAt_eq _ _ g.install (entries i).1) .tag).trans (entries i).2.2.1),
          ((congrFun (rowAt_eq _ _ g.install (entries i).1) .value).trans (entries i).2.2.2)⟩)
        ((congrFun (rowAt_eq _ _ g.install stop.1) .tag).trans stop.2)
      have active : p.v.activeRuntimeRows p.out s.pos s.len (some ls)= Except.ok rs := by
        unfold View.activeRuntimeRows
        dsimp only
        rw [show s.len/p.v.format.dynamic.size*p.v.format.dynamic.size=s.len from Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero whole),mapped]
        simpa only [bind_pure] using parsed
      have elected : p.v.mappedDynamic p.out ls o= Except.ok (s.pos,rs) := by
        unfold View.mappedDynamic; rw [e,ext]
        change (do let a ← p.v.activeRuntimeRows p.out s.pos s.len (some ls); pure (s.pos,a))=_
        rw [active]; rfl
      let coord := fun tag => dynamicValue rs tag "runtime string-table coordinate" "missing tag"
      let ⟨addr,addrOk⟩ ← getRead (coord 5)
      let ⟨len,lenOk⟩ ← getRead (coord 10)
      match backingPool : pageOrigin ls ⟨addr,len⟩ with
      | none => throw "no contiguous pool"
      | some at_ =>
        let area : Span := ⟨at_,len⟩
        let ⟨pf⟩ ← demand (at_+len≤p.src.size ∧ Window p.cut p.advance p.move area ∧ physical p.cut p.advance at_=at_) "pool geometry"
        have bp := projected p.src p.ws g.install area pf.1 pf.2.1
        have location : area.bytes p.out=ModeVersions.assignedWindow p.src p.ws area pf.1 := by
          simpa only [area,pf.2.2] using bp
        let ⟨fits⟩ ← demand (at_+len≤p.size) "pool outside file"
        have fits' : at_+len≤p.out.size := bound ▸ fits
        have origin : p.v.runtimeOrigin (some ls) p.out addr len= Except.ok area := by
          simp [View.runtimeOrigin,backingPool,fits',area,need,bind,Except.bind,pure,Except.pure]
        have pool : p.v.runtimeBytes (some ls) p.out addr len= Except.ok (ModeVersions.assignedWindow p.src p.ws area pf.1) := by
          unfold View.runtimeBytes; rw [origin]; exact congrArg Except.ok location
        return ⟨s.pos,rs,ModeVersions.assignedWindow p.src p.ws area pf.1,addr,len,pool,elected,by
          unfold View.mappedPool
          simp only [coord] at addrOk lenOk
          dsimp only
          rw [addrOk]; simp only [bind,Except.bind]
          rw [lenOk]; simp only [bind,Except.bind]
          rw [pool]; rfl⟩
  | _ => throw "expected one DYNAMIC"
end CacheRemoval
