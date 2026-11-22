import Patchelf.CLI.Flags
open Patchelf Elf CLI ClassView
namespace BareRunpath

def args (raw : ByteArray) (dest file : String) : FlagArgs :=
  {values := [("--output",.inl dest),("--set-rpath",.inr raw)], files := #[file]}

def classCandidate (src raw : ByteArray) (page : Option Nat) := do
  let e ← PathOccurrences.evidence src raw false
  e.place src raw false page fun p => setClassPath src raw false none (p.getD 4096) false

def prepare (a : FlagArgs) (o : Options) (s : ByteArray) (e : ElfFile) (out : ByteArray) := do
  let (bytes,warning) ← pathOrNeededBytes a o s out
  if bytes != s then
    let reads := pathProgramReads s e
    if !reads.isEmpty then
      let target ← (parse bytes).mapError parseErrorMessage
      let kept ← restorePathProgramReadsIn reads target.elf bytes
      need (kept == bytes) "pool placement changes a retained program payload"
    checkMappedNotes e s bytes
  return (bytes,warning)

theorem unforced (mode : o.forceRpath=false) :
    movedPublication? a o s e raw =
      (separateOrdinaryPool o s e raw false).toOption.map (prepare a o s e) := by
  cases h : separateOrdinaryPool o s e raw false <;> simp only [movedPublication?,mode,Bool.not_false,if_true,Option.any_none,Bool.false_eq_true,if_false,h,Except.toOption,Option.map,Option.merge] <;> 
  rfl

end BareRunpath
