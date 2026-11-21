import OriginalDomain
import PreparedSource
open Patchelf Elf ClassView Fields Patchelf.Research.Growth
def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "source executable")
  let src ← IO.FS.readBinFile input
  let o ← IO.ofExcept (elect src)
  let refs ← IO.ofExcept (o.v.dynamicStrings src)
  let text := "/nonexistent:$ORIGIN/libs".toUTF8
  let ⟨facts⟩ ← IO.ofExcept (qualify o src text refs 4096)
  have eligible := Patchelf.Research.Growth.prepared o src text refs 4096 facts
  let request := prepareInsertion src text 15 false none 4096 false true none false false true
  have _succeeded : request.isOk := by
    obtain ⟨w,f,chosen,_⟩ := eligible
    change (prepareInsertion src text 15 false none 4096 false true none false false true).isOk = true
    rw [chosen]; rfl

  let m := o.move src text
  let a := o.area src text
  IO.println (o.ds,o.di,o.load,o.pathRow,o.tableRow,o.sizeRow,m.file.pos,m.addr,a.len,advance o.v src a 4096)
  let syms ← IO.ofExcept (o.v.section src ".symtab")
  let f := o.v.format
  let schema := f.symbol
  let some ix := (List.range (syms.file.len/schema.size)).find? (fun i => f.field src schema (syms.file.pos+i*schema.size) .link==o.ds) |
    throw (IO.userError "source section symbol absent")
  let pos := syms.file.pos+ix*schema.size
  let bad ← IO.ofExcept (f.put src schema pos .value (o.pool.addr+1))
  let ob ← IO.ofExcept (elect bad)
  let rb ← IO.ofExcept (ob.v.dynamicStrings bad)
  let .error "symbols" := qualify ob bad text rb 4096 | throw (IO.userError "changed section referent licensed")
  let .error "unhandled symbolic reference to moved storage" := prepareInsertion bad text 15 false none 4096 false true none false false true |
    throw (IO.userError "changed section referent passed actual placement")
  IO.println ("withdrawn static pool referent",ix,pos,rb==refs)
