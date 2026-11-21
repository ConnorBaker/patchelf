import OriginalDomain
import Production
open Patchelf Elf ClassView Fields Patchelf.Research.Growth
private def attached (x : Except String α) : Except String {v // x=.ok v} :=
  match x with | .ok v => .ok ⟨v,rfl⟩ | .error e => .error e
def main (argv : List String) : IO Unit := do
  let [input,request,destination] := argv | throw (IO.userError "source request output")
  let original ← IO.FS.readBinFile input
  let text := request.toUTF8
  let ⟨v,hv⟩ ← IO.ofExcept (attached (view original))
  let ⟨b,cleaned⟩ ← IO.ofExcept (attached (mipsPathSource v original false))
  let o ← IO.ofExcept (elect b)
  let refs ← IO.ofExcept (o.v.dynamicStrings b)
  let ⟨h⟩ ← IO.ofExcept (qualify o b text refs 4096)
  have _literalBranch := publicPlacement original b text o 4096 hv cleaned h
  have eligible := materialized o b text refs 4096 h
  let ⟨.placed plan finish,elected⟩ ← IO.ofExcept (attached (prepareInsertion b text 15 false none 4096 false true none false false true)) |
    throw (IO.userError "no growing pool")
  let ⟨raw,emitted⟩ ← IO.ofExcept (attached plan.emit)
  have _sizeAndPool : raw.size=b.size+advance o.v b (o.area b text) 4096 ∧
      (o.move b text).file.bytes raw = o.pool.file.bytes b ++ text.push 0 := by
    obtain ⟨p,_,f,out,start,_,rendered,_,size,pool,_⟩ := eligible
    rw [elected] at start; cases start
    rw [emitted] at rendered; cases rendered
    exact ⟨size,pool⟩
  let final ← IO.ofExcept (finish raw)
  let actual ← IO.ofExcept (setClassPath original text true none 4096 false)
  unless actual==raw && final==raw do throw (IO.userError "literal output differs from qualified image")
  IO.FS.writeBinFile destination actual
  IO.println (o.ds,o.di,o.load,o.pathRow,o.tableRow,o.sizeRow,plan.cut,plan.advance,plan.operations.writes.size,raw.size)
