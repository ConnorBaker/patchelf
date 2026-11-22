import DefaultPlacement
open Patchelf.Elf Patchelf.CLI
namespace Patchelf.CLI.OrderedCut
def previousRowImage (e : ElfFile) (rows : Array DynEntry) (idx : Option Nat)
    (row : DynEntry) (pool : Option StringTable) : ElfFile :=
  let result := idx.elim (#[row] ++ rows) fun i => rows.set! i row
  let target := Adapter.applyOpt e e.dynamicIdx (some result) .dynamic
  Adapter.applyOpt target e.dynstrIdx pool .strtab

open ClassView in
def previousSoname (opts : Options) (st : FlagFileState) (raw : ByteArray) (identity : Bool) : FlagRun Unit := do
  let src := st.bytes
  let e := st.parsed.elf
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "missing native SONAME roles")
  let some pool := e.dynstr | throw (IO.userError "cannot find section '.dynstr'")
  let some rows := e.dynamic | throw (IO.userError "cannot find section '.dynamic'")
  let edited := previousRowImage e rows (finalTagIndex rows .soname) ⟨.soname,pool.bytes.size.toUInt64⟩
    (some (pool.appendPathBytes raw).toTable)
  let check := checkSoname src s raw
  let ordinary := if identity then .ok src else
    FileTrailer.restore src e (FileTrailer.split src e) (encodeEditWith opts.pageSize e edited)
  let out ← IO.ofExcept <| (ordinary >>= check) <|> (storedStringRow s.view src raw 14 >>= check) <|>
    (prior opts src e edited s >>= check)
  flagStep (.ok (.bytes out))
  if (← get).bytes != out then discard <| IO.ofExcept (checkSoname src s raw (← get).bytes)

theorem unchangedAction (opts : Options) (st : FlagFileState) (raw : ByteArray) (identity : Bool) :
    setWholeSoname opts st raw identity = previousSoname opts st raw identity := by
  rfl
end Patchelf.CLI.OrderedCut
