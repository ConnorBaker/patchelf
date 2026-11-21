import Source
open Patchelf Elf ClassView I386Image StoredNeeded
namespace Patchelf.Elf.ClassView.MappedPathSet.PoolSource

def symbolRead (out : ByteArray) (i : Nat) := do
  let v ← view out
  let sec ← v.sections[i]?.elim (.error "missing DYNSYM") .ok
  let pool ← v.sections[sec.link]?.elim (.error "missing DYNSYM link") .ok
  need (sec.kind == 11 && pool.kind == 3) "expected linked DYNSYM and STRTAB"
  StoredRunpath.names v.format (sec.file.bytes out) (pool.file.bytes out)

def Start.symbol (s : Start src raw force) (i : Nat) :
    E { ns : Array (Option ByteArray) // symbolRead src i=.ok ns ∧ symbolRead (image s.plan src) i=.ok ns } := do
  let p := s.plan
  let m := p.model src s.source.view.format
  let ⟨sec,hs⟩ ← getRead (m.v.sections[i]?.elim (.error "missing DYNSYM") .ok)
  let ⟨pool,hp⟩ ← getRead (m.v.sections[sec.link]?.elim (.error "missing DYNSYM link") .ok)
  let ⟨keep⟩ ← demand (sec.kind=11 ∧ pool.kind=3 ∧ pool.file=p.area ∧ Licensed src p.words [sec.file])
    "linked symbol coordinates or source table rights"
  let ⟨ns,seen⟩ ← getRead (StoredRunpath.names m.v.format (sec.file.bytes src) p.base.pool)
  let ⟨old,original⟩ ← getRead (symbolRead src i)
  let ⟨same⟩ ← demand (old=ns) "original symbol role differs"
  return ⟨ns,original.trans (congrArg Except.ok same),by
    rw [←show m.out=image p src from model_out,symbolRead,m.parsed s.frame]; dsimp only [bind,Except.bind]
    rw [hs]; dsimp only [bind,Except.bind]; rw [hp]; dsimp only [bind,Except.bind]
    simp only [keep.1,keep.2.1,beq_self_eq_true,Bool.and_self,need,ite_true]
    rw [keep.2.2.1,show m.out=image p src from model_out]
    exact s.first.symbols keep.2.2.2 seen⟩
end Patchelf.Elf.ClassView.MappedPathSet.PoolSource
