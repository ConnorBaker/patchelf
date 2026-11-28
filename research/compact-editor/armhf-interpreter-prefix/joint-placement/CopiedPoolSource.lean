import Batteries.Tactic.OpenPrivate
import ElfTheory.FirstPathPublication
import ElfPairExtent

namespace FirstPathAudit
open ElfTheory Editor Editor.Header
open private projection rebind from ElfTheory.FirstPathSource

theorem width (p : FirstPath.Plan src path) (pub : p.Published)
    (bounded : p.pool.file.stop ≤ src.size) (one : NeededRead.values p.original.rows 10 = [n]) :
    ∃ f : Removal.Original p.output true, Removal.original? p.output true = some f ∧
      f.root.programs[p.ordinal]? = some p.loc.row ∧
      NeededRead.values f.rows 10 = [p.loc.row.file.stop-p.pos] ∧
      p.loc.row.file.stop = p.pos+p.payload.size ∧
      f.root.programs.toList.filter (·.kind == 3) = p.original.root.programs.toList.filter (·.kind == 3) := by
  obtain ⟨f,programs,_,_,_,_,_,_,rows,_⟩ := pub
  have fits : p.pool.file.pos+p.pool.file.len ≤ src.size := bounded
  have pay : p.payload.size = p.pool.file.len+path.size+1 := by
    simp [FirstPath.Plan.payload,Area.bytes,Area.stop,ByteArray.size_extract,Nat.min_eq_left fits,Nat.add_assoc]
  have endPos : p.loc.row.file.stop = p.pos+p.payload.size := by
    have positive := p.loc.active.2
    have grown := p.loc.grows
    change p.loc.old.file.pos + (p.pos+(p.pool.file.len+path.size+1)-p.loc.old.file.pos) = _
    rw [pay]
    omega
  obtain ⟨xs,t,shape,_⟩ := Dynamic.scanned p.original.scan
  have lens := projection shape p.va p.payload.size p.pool.file.len p.term 10 (by decide)
  refine ⟨f,f.selected,?_,?_,endPos,?_⟩
  · rw [programs]
    apply (congrArg (fun i : Nat => p.programs[i]?) p.loc.ordinal.symm).trans
    change (p.loc.pre ++ p.loc.row :: p.loc.post).toArray[p.loc.pre.length]? = some p.loc.row
    simp
  · rw [rows,endPos]
    simpa [FirstPath.Plan.after,one,rebind] using lens
  · rw [programs]
    let s := p.loc
    apply Eq.trans _ (congrArg (fun arr : Array Entry => arr.toList.filter (·.kind == 3)) s.split).symm
    change ((s.pre ++ s.row :: s.post).toArray.toList.filter _) = ((s.pre ++ s.old :: s.post).toArray.toList.filter _)
    have changed : s.row.kind = 1 := s.active.1
    simp [s.active.1,changed]

#print axioms width
end FirstPathAudit

open ElfTheory Editor Editor.Header

def main (args : List String) : IO Unit := do
  let path := "/foo:/bar:/xxxxxxxxxxxxxxx".toUTF8
  let interp := "/lib/ld-linux-aarch64.so.1".toUTF8
  if let ["--old-pair",src,out] := args then
    let some result := ElfPairExtent.edit? (← IO.FS.readBinFile src) path interp
      | throw (IO.userError "original paired constructor refused")
    IO.FS.writeBinFile out result
    return
  for file in args do
    let src ← IO.FS.readBinFile file
    let a := FirstPath.choose? src path
    let b := ElfPairExtent.build? src path interp
    IO.println s!"{file} singleton={a.isSome} compound={b.isSome}"
    if !file.endsWith "no-rpath-mipsel" then continue
    let some p := a | throw (IO.userError "MIPSel original refused")
    let some c := b | throw (IO.userError "MIPSel pair refused")
    let out := emit src c.writes
    let ps := c.plan.programs
    let some f := Removal.original? out true | throw (IO.userError "pair did not reopen")
    let idx := p.ordinal
    IO.println s!"source LOAD[{idx}] originalstop={p.loc.old.file.stop}; singleton pool={p.payload.size} begins={p.pos} loadStop={p.loc.row.file.stop}; pair pool={c.plan.pool.size} begins={src.size+c.plan.before.size} loadStop={ps[idx]?.map (·.file.stop)} namedRead={NeededRead.values f.rows 10} inspectedStop={f.root.programs[idx]?.map (·.file.stop)} interpN={(interp.push 0).size}"
    let g := p.original.root
    let delta := (p.original.rows.length-1)*(2*g.f.width)
    let lo := g.runtime.va+delta
    let pos := g.named.file.pos+delta
    for j in [0,1] do
      let extra := FirstPath.choose? src path [⟨lo+j,1⟩]
      IO.println s!"sub at VA {lo+j} file {pos+j} old={src[pos+j]?} new={out[pos+j]?} firstPath={extra.isSome}"
