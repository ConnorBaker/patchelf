import ElfTheory.Addition
import ElfTheory.TableReplacement

open ElfTheory Editor.Header NeededRead NeededPool

/-- Compare an ordinary output with the occurrence inverse on the same original.
    Arguments are path|version, original, ordinary output, and optional output prefix. -/
def main (args : List String) : IO Unit := do
  let mode :: original :: output :: rest := args | throw (IO.userError "expected mode, original and ordinary output")
  let version := mode == "version"
  unless version || mode == "path" do throw (IO.userError "expected path or version")
  let src ← IO.FS.readBinFile original
  let ordinary ← IO.FS.readBinFile output
  let some l := VersionOwners.Runtime.route src | throw (IO.userError "original layout")
  let last := ((l.refs.filter (fun r => r.role == .runpath || r.role == .rpath)).map (·.word.pos)).max?
  let target := "A".toUTF8
  let sub (n : ByteArray) := if n == "libold.so".toUTF8 then "libnew.so".toUTF8 else n
  let dem (r : Ref) : Family.Demand := if version then VersionEdit.demand (VersionEdit.change sub) r
    else ⟨(r.word.pos,r.word.len),r.pool,fun n => if r.role == .runpath && last == some r.word.pos then target else n⟩
  let op := if version then VersionEdit.change sub else fun k n => if k == .runpath then target else n
  let some i := TableReplacement.acquire? src op | throw (IO.userError "original binding")
  let query := PoolUses.query src.size l
  let _ ← IO.ofExcept (query.run src)
  let frame := query.spans src ++ l.frame
  let pool := TableExtent.original l
  let index (b : ByteArray) := l.refs.filterMap fun r => if r.role == .runpath then Word.readAt b r.word.pos r.word.len else none
  let names := VersionOwners.Runtime.observe
  let samePrefix (b : ByteArray) := pool.bytes b == pool.bytes src
  IO.println s!"original index {index src}, ordinary {index ordinary}, original prefix preserved {samePrefix ordinary}, prepared {(i.prepare? false).isSome}/{(i.prepare? true).isSome}"
  for (label,width,held) in [("resident",0,frame),("window",l.pool.len,frame),("unframed",l.pool.len,[])] do
    let some out := Family.realize? src {l with frame := held} l.refs dem ⟨0,width⟩ [] | throw (IO.userError s!"{label} refused")
    IO.println s!"{label} index {index out}, original prefix preserved {samePrefix out}, ordered names match {names ordinary == names out}, exact file {ordinary == out}"
    if let some base := rest.head? then IO.FS.writeBinFile (base++"-"++label) out
