import SourceFile
open Patchelf Elf ClassView StoredNeeded EnrolledFile

private instance (s : Site) : Decidable (Feasible src opts f reads s) :=
  match h : decode f s (s.word.bytes src) with
  | .error _ => .isFalse (by simp [Feasible,h])
  | .ok old => decidable_of_iff
      (old=action opts old ∨ ∃ i ∈ s.codes, s.names i=some (action opts old).2 ∧ permits src reads f s i)
      (by simp [Feasible,h])

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected package")
  let src ← IO.FS.readBinFile file
  let (((f,sites),_),ss) ← IO.ofExcept ((requirements src.size).run src)
  let opts := [("libboth.so".toUTF8,"libboth.so:x".toUTF8),("libother.so".toUTF8,"libother.so:x".toUTF8)]
  for ids in [[(25,47)],[(25,50)],[(25,47),(25,50)]] do
    let obj ← IO.ofExcept (packageObjectReads src ids)
    if covered : ∀ s ∈ sites, Feasible src opts f (obj.frame++ss) s then
      let actual := assign src opts f (obj.frame++ss) sites
      have success : actual.isOk := by
        obtain ⟨a,ok⟩ := assign_of_feasible covered
        simp [actual,ok,Except.isOk,Except.toBool]
      IO.println s!"all-source witness {actual.isOk}"
      have _ := success
    else IO.println "infeasible"
    for site in sites do
      let old ← IO.ofExcept (decode f site (site.word.bytes src))
      let wanted := action opts old
      if wanted != old then
        let permitted := permits src (obj.frame++ss) f site
        let candidates := site.codes.filter fun i => decide (site.names i=some wanted.2) && permitted i
        let actual := site.choose wanted.2 permitted
        unless actual == candidates.head? do throw (IO.userError "chooser differs")
        IO.println s!"{repr ids} {repr candidates} {repr actual}"
