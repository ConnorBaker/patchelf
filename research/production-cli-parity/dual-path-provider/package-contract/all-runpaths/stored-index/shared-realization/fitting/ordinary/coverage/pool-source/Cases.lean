import SymbolOwner
open Patchelf Elf ClassView MappedPathSet PoolSource I386Image StoredNeeded
def main (args : List String) : IO Unit := do
  let [mode,path,dst] := args | throw (IO.userError "MODE SOURCE STAGE")
  let src ← IO.FS.readBinFile path
  let raw := "$ORIGIN/../lib".toUTF8
  let s ← IO.ofExcept (start src raw true)
  let mid := image s.plan src
  let some reopened ← IO.ofExcept (pathNameSource mid) | throw (IO.userError "missing intermediate")
  if mode == "dangling" then
    let .error why := s.all | throw (IO.userError "missing optional path was admitted")
    let old ← IO.ofExcept ((Origin.linked 0).read src)
    let new ← IO.ofExcept ((Origin.linked 0).read mid)
    unless (paths old).map Prod.snd == #[none] && (paths new).map Prod.snd == #[some raw] do
      throw (IO.userError "expected old none to become the newly appended spelling")
    IO.println s!"dangling: {why}; old none, copied some requested"
    return
  let r ← IO.ofExcept s.all
  let mut counts := #[]
  for (sec,i) in s.source.view.sections.zipIdx do
    if sec.kind==11 then
      let xs ← IO.ofExcept (s.symbol i)
      counts := counts.push (i,xs.val.size)
  let some (_,poolOrd) := r.val.1[0]? | throw (IO.userError "missing link")
  let some (pool : ClassView.Section) := s.source.view.sections[poolOrd]? | throw (IO.userError "missing source STRTAB")
  let ⟨original⟩ ← IO.ofExcept (demand (pool.file.bytes src=s.plan.base.pool) "different physical old pool")
  let ⟨mem⟩ ← IO.ofExcept (demand (s.plan.reads.any (fun q => decide (q=pool.file))=true) "old pool unlicensed")
  have reader : pool.file ∈ s.plan.reads := by
    obtain ⟨q,m,e⟩ := List.any_eq_true.mp mem; exact of_decide_eq_true e ▸ m
  have _ := s.first.copies pool.file reader original
  let old ← IO.ofExcept ((Origin.linked 0).read src)
  let fresh ← IO.ofExcept ((Origin.linked 0).read mid)
  unless old == fresh && s.source.meaning == reopened.meaning do throw (IO.userError "actual intermediate differs")
  IO.FS.writeBinFile dst mid
  IO.println s!"linked={repr r.val.1} page/PHT={repr r.val.2} names={old.size} DYNSYM={repr counts}"
  IO.println s!"copy={repr s.plan.area} VA={s.plan.address} words={s.plan.words.length} reads={s.plan.reads.length}"
