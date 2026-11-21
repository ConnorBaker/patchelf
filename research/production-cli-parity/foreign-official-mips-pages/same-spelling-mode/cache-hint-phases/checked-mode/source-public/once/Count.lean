import Once
import ModeFile
open Patchelf.Elf ClassView Patchelf.CLI CacheMode.Once
def measured (reuse : Bool) (a : FlagArgs) (opts : Options) (src text : ByteArray) :
    Except String ByteArray := do
  let ⟨v,hv⟩ ← modeRead (view src)
  let make := fun (label : String) => Thunk.mk fun _ => dbgTrace label fun _ =>
    modeRead (mipsPathMode v src text (if opts.forceRpath then 15 else 29))
  let first := make "evaluate producer"
  let out ← runAt v (fun _ => first.get.map Subtype.val) src text opts.forceRpath none 4096 false
  match cachePublication src out (fun _ => .error "") with
  | .ok b => return b
  | .error why =>
    let later := if reuse then first else make "evaluate offer"
    ((fallback a opts src out text v hv later).map Subtype.val).mapError (fun _ => why)
def observe (args : List String) : IO Unit := do
  let [path,output,force,reuse] := args | throw <| IO.userError "input output force reuse"
  let f := force=="true"
  let text := "$ORIGIN/libs".toUTF8
  let a := ModeCommand.request text output f
  let opts := ModeCommand.options output f
  let src ← IO.FS.readBinFile path
  let result := measured (reuse=="true") a opts src text
  match result with
  | .error e => IO.println s!"error {e}"
  | .ok out =>
    IO.FS.writeBinFile output out
    IO.println s!"ok {out.size}"
def countCases : IO Unit := do
  let some root ← IO.getEnv "ELF_CASE_ROOT" | throw <| IO.userError "ELF_CASE_ROOT missing"
  let some results ← IO.getEnv "ELF_CASE_OUTPUT" | throw <| IO.userError "ELF_CASE_OUTPUT missing"
  for name in ["prepared-cache","convert.new.result","stale","exact","archived","edited-gnu","free"] do
    for f in ["false","true"] do
      for reuse in ["false","true"] do
        let out := s!"{results}/test-{name}-{f}-{reuse}"
        IO.println s!"case {name} {f} {reuse}"
        observe [root++"/"++name,out,f,reuse]
#eval countCases
