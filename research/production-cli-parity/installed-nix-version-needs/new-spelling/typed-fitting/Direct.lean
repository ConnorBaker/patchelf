import Patchelf.CLI.PathOccurrences
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI
namespace Trial
open StoredNeeded MappedPathSet

def fit (src : ByteArray) (s : PathNameSource) (text : ByteArray) : Except String (ByteArray × Nat × Nat) := do
  need (!text.data.contains 0 && supported s true) "unsupported tags or counted path"
  let roles ← pools src s
  let (first,area)::_ := roles | throw "no pool"
  let #[(29,index)] := first.rows.filter (fun row => pathTag row.1) | throw "not one RUNPATH"
  for (r,a) in roles do
    need (a == area && r.pool == first.pool && r.rows.filter (fun row => pathTag row.1) == #[(29,index)])
      "original elected path coordinates differ"
  let some old := (StringTable.mk first.pool).lookup index | throw "missing old path"
  need (index > 0 && first.pool[index-1]? == some 0 && text.size ≤ old.size) "requires isolated fitting path"
  let span := Span.mk (area.pos+index) (old.size+1)
  let patch := rewritePathRange (span.bytes src) 0 old.size text
  let (needed,versionReads) ← versionResources src s
  let nominal := (← objectLocationsWith s.view src (256^s.view.format.word) false (structuredObject src s)).filter (·.file.isSome)
  let mut reads := (← prepare src s 29 false).reads ++ nominal.filterMap (·.file) ++ versionReads
  for r in s.linked do reads := r.extent::reads
  for (_,rs) in s.worlds do
    for r in rs do
      let objects ← runtimeObjects src s r
      reads := (← s.view.runtimeOrigin (some r.layers) src r.extent.pos r.extent.len) ::
        objects.filterMap (·.file) ++ (← mappedObjectReads r.layers src.size ((nominal ++ objects).map (·.memory)) [span]) ++ reads
  for (role,_) in roles do
    let names := needed ++ roleNames s role false
    for name in names do
      if name.size ≤ old.size && old.extract (old.size-name.size) old.size == name then
        reads := ⟨span.pos + old.size-name.size,name.size+1⟩::reads
  need (reads.all (fun r => r.within src.size)) "source read outside file"
  let overlapping := (reads.filter (·.overlaps span)).eraseDups
  let mut bytes := patch
  for i in [text.size+1:old.size] do
    if overlapping.any (fun r => r.pos ≤ span.pos+i && span.pos+i < r.pos+r.len) then
      bytes := bytes.set! i old[i]!
  let out ← DynamicRows.write src [(span,bytes)] overlapping
  return (out,reads.length,overlapping.length)
end Trial

def main (args : List String) : IO Unit := do
  let [srcFile,req,outFile] := args | throw (IO.userError "source request out")
  let src ← IO.FS.readBinFile srcFile
  let text ← IO.FS.readBinFile req
  let some s ← IO.ofExcept (pathNameSource src) | throw (IO.userError "source outside profile")
  let (out,n,k) ← IO.ofExcept (Trial.fit src s text)
  let _ ← IO.ofExcept (PathOccurrences.check src s text false out)
  IO.FS.writeBinFile outFile out
  IO.println s!"reads={n} overlap={k} fresh=ok"
