import Editor.Interpreter
import Lean
open Lean Elab Term Meta
elab "hidden% " term:ident " from " mod:ident : term => do
  mkConstWithFreshMVarLevels (mkPrivateNameCore mod.getId term.getId)
open Editor

private abbrev captured (a : Except String α) : Except String {x // a = .ok x} :=
  match a with | .ok x => .ok ⟨x,rfl⟩ | .error e => .error e

private def measured (stage interp : ByteArray) (dyn : Section.Site) (words : List Dynamic.WordRow)
    (i : Nat) (worlds : List Nat) : Except String (ByteArray × Nat) := do
  let ⟨s,hs⟩ ← captured (Interpreter.site stage)
  let ⟨ps,hps⟩ ← captured (Interpreter.rows stage true)
  let ⟨p,hp⟩ ← captured (Interpreter.firstInterp ps)
  let raw := Dynamic.prefixPayload stage dyn.entry words [(29,i)]
  let atFile := dyn.entry.file.pos
  if cj : Interpreter.coherent s ps p then do
    if input : s.entry.file.bytes stage = interp.push 0 ∧ 0 < interp.size ∧ interp.size + 1 ≤ 4096 ∧ 0 ∉ interp.data then do
      if room : atFile + raw.size ≤ stage.size then do
        if free : Header.directoryFree stage atFile raw.size then do
          let rs := [s.names,s.entry.file]
          if sep : rs.all (fun r => decide (r.stop ≤ atFile ∨ atFile + raw.size ≤ r.pos)) then do
            let ⟨_,hperm⟩ ← captured (Dynamic.prefixPermission stage ps.2 dyn.table.2 dyn.entry words [(29,i)] raw (some worlds))
            let both := Interpreter.insert_reads hs hps hp cj input.1 input.2.1 input.2.2.1 input.2.2.2 room free
              (fun r hr => of_decide_eq_true (List.all_eq_true.mp sep r hr)) hperm
            let signed : {b // Interpreter.Reads b interp ∧
                Dynamic.insertPrefix stage ps.2 dyn.table.2 dyn.entry words [(29,i)] (some worlds) = .ok b} :=
              ⟨_,both.2,both.1⟩
            return (signed.val,raw.size)
  throw "staged interpreter or DYNAMIC window outside proven resources"

def main (args : List String) : IO Unit := do
  let [file,ordinary,loader,path] := args | throw (IO.userError "SOURCE ORDINARY_OUTPUT INTERPRETER RUNPATH")
  let src ← IO.FS.readBinFile file
  let interp := loader.toUTF8
  let name := path.toUTF8
  let mid ← IO.ofExcept (Interpreter.set src interp)
  let v ← IO.ofExcept ((hidden% Editor.Dynamic.image from Editor.Dynamic) mid)
  let clean : PLift (0 ∉ name.data) ← if h : 0 ∉ name.data then pure (PLift.up h) else throw (IO.userError "NUL")
  let pool := (hidden% Editor.Dynamic.Image.pool from Editor.Dynamic) v
  let a := StringPool.internAt pool 0 name clean.down
  let writes ← IO.ofExcept ((hidden% Editor.Dynamic.place from Editor.Dynamic) v mid a.bytes (some 4096))
  let staged := Header.emit mid writes
  let progs := (hidden% Editor.Dynamic.Image.ps from Editor.Dynamic) v
  let str := (hidden% Editor.Dynamic.Image.strtab from Editor.Dynamic) v
  let load := (hidden% Editor.Dynamic.Image.load from Editor.Dynamic) v
  let worlds := (hidden% Editor.Dynamic.sourcePages from Editor.Dynamic) progs (some (str,load.info))
  let (s,_) ← IO.ofExcept (Dynamic.prefixSite staged (some worlds))
  let old ← IO.ofExcept (Dynamic.wordsIn (Header.format staged) (s.entry.file.bytes staged))
  if (measured staged (interp.push 255) s old a.index worlds).isOk then
    throw (IO.userError "wrong registered interpreter admitted")
  let (out,width) ← IO.ofExcept (measured staged interp s old a.index worlds)
  let bytes ← IO.ofExcept (Dynamic.prependNames mid 29 [name] (some 4096))
  unless bytes == out && bytes == (← IO.FS.readBinFile ordinary) do throw (IO.userError "different public output")
  let names ← IO.ofExcept (Dynamic.read out)
  unless names == [(29,name),(1,"libc.so.6".toUTF8)] do throw (IO.userError "different dynamic observations")
  IO.println s!"index={a.index}, DYNAMIC={s.entry.file.pos}+{width}, source/interpreter/placement/final sizes={src.size}/{mid.size}/{staged.size}/{out.size}, pages={worlds}"
