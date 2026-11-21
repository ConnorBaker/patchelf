import Registered
open Patchelf Elf ClassView StoredNeeded I386Image MappedPathSet PoolSource SingleSource MappedCertificate

def main (args : List String) : IO Unit := do
  for file in args do
    let src ← IO.FS.readBinFile file
    let q ← IO.ofExcept (SingleSource.acquire src "$ORIGIN/../lib".toUTF8 true)
    let name := (System.FilePath.mk file).fileName.getD ""
    let accepted ← match name with
      | "z" | "zstd" | "dup" | "dup-last" | "equal" | "ordered-equal" => pure true
      | "shadow" | "ordered" | "changed" | "ordered-changed" => pure false
      | _ => throw (IO.userError s!"unknown case {name}")
    let cert := MappedCertificate.all q
    let outcome := match cert with | .ok _ => "certified" | .error why => why
    unless cert.isOk == accepted do throw (IO.userError s!"{name}: unexpected roster {outcome}")
    IO.println s!"{name}: {outcome}"
    let out ← IO.ofExcept (Single.moveRawPool src q.s "$ORIGIN/../lib".toUTF8 true)
    let orig ← IO.ofExcept (view src)
    let final ← IO.ofExcept (view out)
    let os ← IO.ofExcept (phtWorlds orig (fun k => orig.format.field src orig.format.program (orig.phBase k)) .both)
    let fs ← IO.ofExcept (phtWorlds final (fun k => final.format.field out final.format.program (final.phBase k)) .both)
    for ((page,ls,oo),i) in os.zipIdx do
      let some (_,fl,fo) := fs[i]? | throw (IO.userError "lost world")
      for (o,j) in oo.zipIdx do
        let some p := fo[j]? | throw (IO.userError "lost occurrence")
        let some e := (orig.dynamicExtents src o)[0]? | throw (IO.userError "old extent")
        let some g := (final.dynamicExtents out p)[0]? | throw (IO.userError "new extent")
        let some (_,rs) := q.s.worlds[i]? | throw (IO.userError "old world")
        let some r := rs[j]? | throw (IO.userError "old role")
        let expected := SingleSource.rows q r
        let (a,seen) ← IO.ofExcept (final.mappedDynamic out fl p)
        let one := cert.isOk || (MappedCertificate.atOrigin (q.p.model src q.s.view.format) q.frame i j expected).isOk
        unless one == accepted && (seen == expected) == accepted do throw (IO.userError s!"{name}: occurrence {i} {j}")
        IO.println s!"{page}:{j} pht {o}->{p}, table {pageOrigin ls e}->{pageOrigin fl g}, addr {a}, rows {seen.size}/{expected.size}, match {seen==expected}"
