import SourceOffers
import Patchelf.Elf.ClassObjects
import Patchelf.Elf.Parser
open Patchelf.Elf ClassView StoredNeeded NeededReplacement JointIndex
local instance : DecidableEq Auxiliary := inferInstanceAs (DecidableEq (Nat × Nat × Nat × Names))
local instance : DecidableEq VersionRequirements := inferInstanceAs (DecidableEq (List (Nat × List Auxiliary)))
private def fields (src : ByteArray) (opts : List Names) (f : Format) (reads : List Span) :
    (xs : List Site) → Except String { as // Aligned (Offered src opts f reads) xs as }
  | [] => return ⟨[],.nil⟩
  | s::ss => do
    let ⟨old,orig⟩ ← marked (decode f s (s.word.bytes src))
    let ⟨rest,hs⟩ ← fields src opts f reads ss
    if same : old=action opts old then
      return ⟨(old,s.word.bytes src)::rest,.cons ⟨orig,by simp only [if_pos same]⟩ hs⟩
    else
      let codes := s.codes.filter fun i => decide (s.names i=some (action opts old).2) && permits src reads f s i
      if ne : codes ≠ [] then
        if yes : codes.all (fun i => decide (encode f s.word.len i = encode f s.word.len 456)) then
          return ⟨(old,encode f s.word.len 456)::rest,.cons ⟨orig,by
            simp only [if_neg same]
            exact ⟨ne,fun i hi => of_decide_eq_true (List.all_eq_true.mp yes i hi)⟩⟩ hs⟩
      throw "original code 456 not licensed uniformly"
private def run (src : ByteArray) (protect : Bool) : Except String String := do
  let pe ← (parse src).mapError (fun x => reprStr x)
  let opts := [("libboth.so".toUTF8,"libboth.so:x".toUTF8),("libother.so".toUTF8,"libother.so:x".toUTF8)]
  let some r ← request src pe.elf opts | throw "unchanged"
  let frame ← if protect then declaredObjectFiles (← view src) src else pure []
  let ⟨(owners,vs),seen⟩ ← marked (interpret src)
  let ⟨(((f,sites),_aux),ss),acquired⟩ ← marked ((requirements src.size).run src)
  let ⟨as,aligned⟩ ← fields src r.options f (frame++ss) sites
  if runtime : r.hasRuntime=true then
    if wanted : r.wanted=(owners.map (action r.options),vs) then
      if lic : Licensed src (writes sites as) (frame++ss) then
        let _certificate := registeredOffers r runtime seen wanted acquired aligned lic pe.elf none true
        return s!"proved fields={sites.length}, reads={ss.length}, registered={frame.length}"
  throw "missing original resource"
def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    for flag in [true,false] do IO.println (repr (run src flag))
#print axioms JointIndex.registeredOffers
