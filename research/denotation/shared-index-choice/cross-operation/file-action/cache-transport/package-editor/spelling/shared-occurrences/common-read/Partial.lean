import Patchelf.CLI.FlagArgs
import Former
import SourceRequest

open Patchelf CLI Elf ClassView StoredNeeded NeededReplacement

def trial (src : ByteArray) (kind : String) (pairs : List Names) : Except String (Bool × Bool × Bool × ByteArray) := do
  let pe ← (parse src).mapError (fun _ => "invalid original")
  let some request ← NeededReplacement.request src pe.elf pairs | throw "no dependency request"
  let (p,_) ← (selection src.size).run src
  let some word := p.dependencies.head? | throw "no NEEDED field"
  let encoded := encode p.format word.len 456
  let name := "libother.so:x".toUTF8.push 0
  let start := p.linked.pos+456
  let part := fun (i j : Nat) => (Span.mk (start+i) (j-i),name.extract i j)
  let spelling ← match kind with
    | "whole" | "word" | "word-wrong" => pure [part 0 name.size]
    | "split" => pure [part 0 4,part 4 name.size]
    | "partial" => pure [part 4 (name.size-1)]
    | "wrong" => pure [(Span.mk start name.size,"libother.so:y".toUTF8.push 0)]
    | _ => throw "unknown construction"
  let words : Words := match kind with
    | "word" => [(⟨word.pos+1,1⟩,encoded.extract 1 2)]
    | "word-wrong" => [(⟨word.pos+1,1⟩,ByteArray.mk #[2])]
    | _ => [(word,encoded)]
  let ws := words ++ spelling
  let dst := emit src ws
  return ((FormerSourceRequest.qualify src ws request).isOk,
    (SourceRequest.qualify src ws request).isOk,(request.check dst).isOk,dst)

def main (args : List String) : IO Unit := do
  let kind :: literal := args | throw (IO.userError "KIND ARGV...")
  let .files parsed ← parseFlagArgs literal {} | throw (IO.userError "expected an ordinary file action")
  let [src] := parsed.files.toList | throw (IO.userError "expected one file")
  let some dst := parsed.value "--output" | throw (IO.userError "expected an output")
  let (former,current,actual,bytes) ← IO.ofExcept (trial (← IO.FS.readBinFile src) kind parsed.replacements)
  IO.FS.writeBinFile dst bytes
  IO.println s!"{former} {current} {actual}"
