import PngPackage
import Batteries.Tactic.OpenPrivate
open Editor Header Dynamic CachedSource
open private storage from Editor.ResolutionNote

#eval show IO Unit from do
  let src ← IO.FS.readBinFile "cached.so"
  let kind ← IO.FS.readFile "kind"
  let [z,g] := (← IO.FS.readFile "initialpath").trimAscii.toString.splitOn ":"
    | throw <| IO.userError "two original directories"
  let eligible (p : ByteArray) := p == z.toUTF8 ++ "/libz.so.1".toUTF8 ||
    ["libm.so.6","libc.so.6","ld-linux-aarch64.so.1"].any fun name => p == (g++"/"++name).toUTF8
  let some r := CachedSource.remove src | throw <| IO.userError "original cache erasure"
  let mid := emit src r.ws
  for (dir,i) in [(g,0),(z,1)] do
    let target := dir.toUTF8
    let some ⟨(_,ws),_,delivered,_,_⟩ := FitPath.assignment mid target r.names false
      | throw <| IO.userError "source path assignment"
    unless (CachedSource.flag mid target ws r.unmarked delivered).isSome do
      throw <| IO.userError "flagged source path assignment"
    let short := emit mid ws
    unless short == (← IO.FS.readBinFile s!"short{i}") do throw <| IO.userError "predicted shortened bytes"
    let some names ← IO.ofExcept (namedNames? short) | throw <| IO.userError "shortened names"
    let d ← IO.ofExcept (ResolutionSearch.resolve (m := Id) (fun _ => false) eligible names)
    let body := ResolutionNote.encode (format short) d
    let ((pt,ps),(st,ss)) ← IO.ofExcept (readDirectory short)
    let (m,observed) ← IO.ofExcept (storage short ps ss)
    let rs := ReusedCache.spans ps ss observed
    let md := [Area.mk 0 (format short).headerSize,pt,st]
    let geometry := freshLayout short body.size ps ss md m rs 4 none (some 4)
    let resource := LengthPlacement.resource short body.size ps ss md m rs
    let pkg := CachedSource.png src dir eligible (fun _ => false) eligible
    match kind,geometry,resource,pkg with
    | "nominal",.ok l,some p,some result =>
      let actual ← IO.FS.readBinFile s!"end{i}"
      unless d == result.desc && short == result.shortened && result.target == target &&
        r.ws == result.removed.ws && ws == result.pathWrites &&
        p.layout.pos == l.pos && p.layout.va == l.va && l.writes short.size body == result.first &&
        emit (emit short result.first) result.second == actual && result.final.out == actual do
          throw <| IO.userError "predicted schedule or published bytes differ"
      let shape := fun (assign : Writes) => assign.map fun (pos,b) => (pos,b.size)
      IO.println s!"nominal {i}: note {d.size}; erasure {shape r.ws}; path {shape ws}; placement {shape result.first}; directories {shape result.second}; final {actual.size}"
    | "nominal",_,_,_ => throw <| IO.userError s!"nominal layout {geometry.isOk}, resource {resource.isSome}, package {pkg.isSome}"
    | _,.error why,none,none => IO.println s!"{kind} {i}: exact shortened file, placement refused: {why}"
    | _,_,_,_ => throw <| IO.userError s!"{kind} unexpected layout {geometry.isOk}, resource {resource.isSome}, package {pkg.isSome}"
