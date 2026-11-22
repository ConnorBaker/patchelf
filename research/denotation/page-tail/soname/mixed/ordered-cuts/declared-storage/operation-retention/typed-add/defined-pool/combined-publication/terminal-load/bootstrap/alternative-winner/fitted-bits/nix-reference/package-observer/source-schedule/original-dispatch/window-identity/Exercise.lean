import Integrated
import Supplement
open Patchelf Elf ClassView CLI StoredNeeded

private def meaning (choice : StoredAlternative) (src text tpl : ByteArray) (ss : List Span) :=
  match choice src text tpl ss with
  | none => "decline"
  | some none => "rows"
  | some (some (p,b)) => s!"byte {p.val.val}={b.toNat}"

private def checkedFirst (va : Nat) (mask : UInt8) (key : ByteArray) : StoredAlternative := fun src raw tpl spans =>
  if va < 31 then none else if (checkFileContext {consumers:=SourceWindow.observers va mask key} src tpl).isOk then some none
  else windowChoice va mask key src raw tpl spans

private def shape (src text : ByteArray) : Except String (ByteArray × List Span) := do
  let e ← (parse src).mapError (fun _ => "parse original")
  let some s ← pathNameSource src | throw "missing roles"
  let (ws,frame,spans) ← originalStoredRows src text e.elf s
  return (← DynamicRows.write src ws frame,spans)

def runIdentityCase (args : List String) : IO UInt32 := do
  let [mode,file,dest,op,tx,k,va,m] := args | return 2
  let va := va.toNat!; let mask := m.toNat!.toUInt8; let key := k.toUTF8; let text := tx.toUTF8
  let src ← IO.FS.readBinFile file
  let reg := SourceWindow.observers va mask key
  let choice := if mode == "old" then windowChoice va mask key else if mode == "checked" then checkedFirst va mask key else integratedChoice va mask key
  let (template,ss) ← IO.ofExcept (shape src text)
  let before := SourceWindow.reading va mask src
  let after := SourceWindow.reading va mask template
  let opt := {consumers:=reg : Options}
  IO.println s!"choice={meaning choice src text template ss} src_read={before.isOk} tpl_read={after.isOk} equal={before.toOption == after.toOption} keyPresent={FileByte.contains template.data key.data} checked={(checkFileContext opt src template).isOk}"
  if op == "probe" then return 0
  if op == "other" then
    let zero : ByteArray := ⟨Array.replicate (4096-template.size) 0⟩
    let moved := (template.set! 73 16) ++ zero ++ template
    let wrong := moved.set! (4096+449) 128
    let offset (image : ByteArray) := do
      let (v,ls) ← SourceWindow.mapped image
      return (← v.runtimeOrigin (some ls) image (va-31) 63).pos+31
    IO.println s!"origins {repr (offset src)} {repr (offset moved)} {repr (offset wrong)}"
    IO.println s!"moved={(checkFileContext opt src moved).isOk} changedNeighbor={(checkFileContext opt src wrong).isOk} fixedSlicesEqual={moved.extract 417 480 == wrong.extract 417 480}"
    return 0
  let argv := (if op == "no-clobber" then ["--no-clobber-old-sections"] else [])++["--set-rpath",tx,"--output",dest,file]
  runFlags argv false (fun _ => reg) (fun _ => some choice)

def main (args : List String) : IO UInt32 := runIdentityCase args
