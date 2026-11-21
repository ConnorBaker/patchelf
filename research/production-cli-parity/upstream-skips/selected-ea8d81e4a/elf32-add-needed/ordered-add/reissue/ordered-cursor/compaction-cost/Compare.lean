import Trial
open Patchelf Elf CLI ClassView
namespace Compare
def bytes (x : Except CliError RunResult) : String × ByteArray :=
  match x with
  | .error e => (s!"error {repr e}",{})
  | .ok (.bytes b) => ("bytes",b)
  | .ok .silent => ("silent",{})
  | _ => ("unexpected",{})
def action (n : Nat) (r : Nat × Nat) : Except String Bool :=
  if n==2 && r.1==17 then throw "predicate error" else return !(n != 0 && r.1==1)
def makeRows (f : Format) (rs : Array (Nat × Nat)) : Except String ByteArray := do
  let mut b := ByteArray.mk (Array.replicate (f.dynamic.size*rs.size) 0)
  for (r,i) in rs.zipIdx do
    b ← f.put b f.dynamic (i*f.dynamic.size) .tag r.1
    b ← f.put b f.dynamic (i*f.dynamic.size) .value r.2
  return b
def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "fixture")
  let orig ← IO.FS.readBinFile file
  let pe ← IO.ofExcept ((parse orig).mapError reprStr)
  let some ix := pe.elf.dynamicIdx | throw (IO.userError "no dynamic")
  let some header := pe.elf.sections[ix]? | throw (IO.userError "missing section")
  let mut tests := 0
  for wide in [false,true] do
    for msb in [false,true] do
      let f : Format := ⟨wide,msb⟩
      for term in [0,0xBAD] do
        let rs := #[(1,1),(0x70000035,256^f.word-2),(17,4),(0,term),(1,9)]
        let b ← IO.ofExcept (makeRows f rs)
        for cut in [0,2*f.dynamic.size-1,b.size] do
          for mode in [0,1,2] do
            let raw := b.extract 0 cut
            let t : DynamicRows.Table := ⟨⟨0,b.size⟩,rs.extract 0 3⟩
            let lhs := DynamicRows.assignments raw f t (action mode)
            let rhs := CompactionTrial.assignments raw f t (action mode)
            unless reprStr lhs == reprStr rhs do throw (IO.userError "word schedules differ")
            if cut==b.size && term != 0 && mode==1 && wide && !msb then
              let out := StoredNeeded.emit raw (← IO.ofExcept lhs)
              IO.println s!"class ELF64LE relocated={f.read out f.word f.word} null={f.read out (2*f.dynamic.size+f.word) f.word} oldNull={f.read out (3*f.dynamic.size+f.word) f.word}"
            tests := tests+1
            if wide && !msb then
              let model := pe.elf.updateSectionContent ix (.dynamic (rs.map fun r => ⟨DynTag.decodeU64 r.1.toUInt64,r.2.toUInt64⟩))
              let input := orig.extract 0 header.offset.val ++ raw
              let drop := fun (r : DynEntry) => (Bool.not <$> action mode (r.tag.encodeU64.toNat,r.value.toNat)).mapError CliError.opPreconditionFailed
              let x := bytes (CLI.compactDynamicRows input model drop)
              let y := bytes (CompactionTrial.compactDynamicRows input model drop)
              unless x==y do throw (IO.userError "typed result differs")
              if cut==b.size && term != 0 && mode==1 then
                let out := x.2.extract header.offset.val x.2.size
                IO.println s!"typed ELF64LE relocated={f.read out f.word f.word} null={f.read out (2*f.dynamic.size+f.word) f.word} oldNull={f.read out (3*f.dynamic.size+f.word) f.word}"
              tests := tests+1
  IO.println s!"{tests} old/new Exact result comparisons"
end Compare
def main := Compare.main
