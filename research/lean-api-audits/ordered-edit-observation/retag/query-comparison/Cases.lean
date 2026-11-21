import Query

open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded

private def observe (b : ByteArray) := do
  let (h, _) ← (RuntimePathStop.header b.size).run b
  let rs ← h.rows b
  let runtime ← RuntimePathStop.pool h b.size rs
  let named := (rs.filter (fun (r : Nat × Nat) => r.1 == 15 || r.1 == 29)).toArray
  let read := fun p => ClassView.refStrings (Span.bytes p b) named
  return (h.v, h.dyn, h.pool, ← read h.pool.file, ← read runtime)

def main (args : List String) : IO Unit := do
  if let ["name-gap", file] := args then
    let b ← IO.FS.readBinFile file
    let _ ← IO.ofExcept (observe b)
    let v ← IO.ofExcept (view b)
    let .error why := v.section b ".dynstr" | throw (IO.userError "unexpected named pool")
    unless why == "cannot find section '.dynstr'" do throw (IO.userError why)
    IO.println "linked pool and path names found; named .dynstr missing"
    return
  let [srcFile,outFile] := args | throw (IO.userError "expected source and target paths")
  let src ← IO.FS.readBinFile srcFile
  let out ← IO.FS.readBinFile outFile
  let (h,ss) ← IO.ofExcept ((RuntimePathStop.header src.size).run src)
  let rs ← IO.ofExcept (h.rows src)
  let some chosen := (rs.zipIdx.filter fun r => r.1.1 == 29).getLast?
    | throw (IO.userError "missing RUNPATH ordinal")
  let w := h.field chosen.2 .tag
  let words := [(w,encode h.v.format w.len 15)]
  unless decide (Licensed src words ss) && emit src words == out do
    throw (IO.userError "source license or actual emitted bytes differ")
  let (v,d,p,before,rBefore) ← IO.ofExcept (observe src)
  let (v',d',p',after,rAfter) ← IO.ofExcept (observe out)
  let direct ← IO.ofExcept (view src)
  let direct' ← IO.ofExcept (view out)
  unless direct == v && direct' == v' && v == v' && d == d' && p == p' do
    throw (IO.userError "fresh or direct owner observation differs")
  unless before == rBefore && after == rAfter do throw (IO.userError "two file-backed name lists differ")
  let selected := (before.toList.zipIdx.filter fun r => r.1.1 == 29).getLast!
  let want := before.set! selected.2 (15,selected.1.2)
  unless after == want do throw (IO.userError "freshly selected names differ from ordinal edit")
  IO.println s!"licensed header spans={ss.length}, ordinal={chosen.2}, path rows={after.size}"
