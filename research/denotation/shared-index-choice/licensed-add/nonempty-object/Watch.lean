import Accepted
import Acquire
open Patchelf Patchelf.CLI Patchelf.Elf ClassView MappedPathSet StoredNeeded RoleAppend

private local instance : StoredSections.RowRequest := ⟨fun arg refs =>
  ⟨(observePathRole refs).retained,#[(29,some
    (appendPathComponent ((ShrinkPath.occurrences refs Prod.fst Prod.snd).1.join.getD {}) arg))]⟩⟩

def watch (src : ByteArray) (i : Nat) : Except String (ByteArray × Nat) := do
  let arg := "x".toUTF8
  let e := (← (parse src).mapError parseErrorMessage).elf
  let ⟨x,sol⟩ ← marked (pathNameSource src)
  let some s := x | throw "no roles"
  let some (.perRole _ _ named) := addPathRequest? (args arg "out" "src") src e | throw "other request"
  let some site := namedAppendIndex? e s.view.format | throw "no named path"
  let p ← prepare src s 29 (keepInPlace:=true)
  let p := {p with sites := p.sites.push site}
  let q ← StoredReadIndex.certificate src arg p s ((goalsFor s arg).push named) i
  let m ← StoredDispatch.resolve src q.words arg
  let eq := Option.some.inj (Except.ok.inj (m.before.symm.trans sol))
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨f,hf⟩ ← marked (identify src)
  let ⟨fr⟩ ← RoleAppend.check (Licensed src q.words (DormantFrame.footprint src f)) "view footprint"
  let ⟨kept⟩ ← RetainedDirect.original src q.words v hv ((DormantFrame.view_emit_footprint _ _ _ hf fr).trans hv)
  let ⟨_⟩ ← RoleAppend.retainedAt (arg := arg) q.words s m.fresh rfl sol kept.1 m.after (m.effect.trans (congrArg (expected arg) eq))
    (Eq.mp (congrArg (fun a => StoredPreflight.SameSelectors a m.fresh) eq) m.selectors)
  return (emit src q.words,q.words.length)
def main (fs : List String) : IO Unit := do
  for f in fs do
    let b ← IO.FS.readBinFile f
    IO.println ((System.FilePath.mk f).fileName.getD f)
    for n in [42,100] do
      IO.println (n, (watch b n).map fun (out,ws) => (ws,(List.range b.size).filter (fun i => b[i]? != out[i]?)))
