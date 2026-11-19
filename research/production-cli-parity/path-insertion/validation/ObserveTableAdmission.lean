import TableAdmission
import Operational

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Research.SourceStage
open Patchelf.Research.TypedTables

deriving instance DecidableEq for ElfIdent
deriving instance DecidableEq for ElfHeader
deriving instance DecidableEq for SectionHeader

def main (args : List String) : IO Unit := do
  let [file,request] := args | throw (IO.userError "expected INPUT REQUEST")
  let src ← IO.FS.readBinFile file
  let .ok h := Parse.parseHeader src | throw (IO.userError "ordinary header")
  let v ← IO.ofExcept (view src)
  let dyn ← IO.ofExcept (v.section src ".dynamic")
  let pool ← IO.ofExcept (v.section src ".dynstr")
  let ds ← IO.ofExcept (uniqueIndex v.sections (· == pool) "dynamic string pool")
  let di ← IO.ofExcept (uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC")
  let refs ← IO.ofExcept (v.dynamicStrings src)
  let seed : Input := ⟨v,dyn,pool,ds,di,0,0,0,refs⟩
  let #[load] := v.segments.zipIdx.filterMap (fun (s,i) =>
    let addr := seed.prog src i .address
    if s.kind == 1 && pool.addr ≥ addr && pool.addr+pool.file.len ≤ addr+s.file.len &&
        s.file.pos+pool.addr == pool.file.pos+addr then some i else none)
    | throw (IO.userError "ambiguous backing")
  let tagAt := fun i => v.format.field src v.format.dynamic (dyn.file.pos+i*v.format.dynamic.size) .tag
  let strtab ← IO.ofExcept (uniqueIndex (seed.ids src) (fun i => tagAt i == 5) "DT_STRTAB")
  let strsz ← IO.ofExcept (uniqueIndex (seed.ids src) (fun i => tagAt i == 10) "DT_STRSZ")
  let a : Input := {seed with load,strtab,strsz}
  let text := request.toUTF8
  let p := a.placement src text 29
  let payload := a.payload src text
  let good := admits v p src payload h
  let badCopy := admits v {p with off := 0} src payload h
  let badWord := admits v {p with dynamic := ⟨v.phBase load+33,dyn.file.len⟩,stop := 0} src payload h
  unless good && !badCopy && !badWord do throw (IO.userError "unexpected table admission")
  let bytes ← IO.ofExcept (setClassPath src text false none 4096 false)
  let ph := Decode.decodePhdrs src h.phoff.val h.phnum.toNat
  let sh := Decode.decodeShdrs src h.shoff.val h.shnum.toNat
  let header := (Parse.parseHeader bytes).toOption == some h
  let programs := Decode.decodePhdrs bytes h.phoff.val h.phnum.toNat == ph.mapIdx (phAfter p)
  let sections := Decode.decodeShdrs bytes h.shoff.val h.shnum.toNat == sh.mapIdx (shAfter p)
  unless header && programs && sections do throw (IO.userError "ordinary table decoder mismatch")
  IO.println s!"source={good} headerCopy={badCopy} partialLoadWord={badWord} header={header} programs={programs} sections={sections} phnum={ph.size} shnum={sh.size} pool={p.ds} load={p.load} pos={p.off} size={p.poolSize}"
