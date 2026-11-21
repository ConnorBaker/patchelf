import IndexScalar
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image PoolIndex
deriving instance BEq for LoadPages, PathNameRole, PathNameSource

def main (args : List String) : IO Unit := do
  let [mode,path,dst] := args | throw (IO.userError "MODE INPUT OUTPUT")
  let src ← IO.FS.readBinFile path
  let raw := if mode=="nul" then "$ORIGIN".toUTF8.push 0 ++ "private".toUTF8 else "$ORIGIN/../lib".toUTF8
  let s ← IO.ofExcept (start src raw true)
  let mid := image s.plan src
  let some fresh ← IO.ofExcept (pathNameSource mid) | throw (IO.userError "missing intermediate roles")
  let forecast ← IO.ofExcept (predict s)
  unless footprint fresh==footprint forecast do throw (IO.userError "actual planner footprint differs")
  if mode=="dangling" then
    unless fresh != forecast && (s.source.linked[0]?).any (fun r => (paths r.strings).map Prod.snd == #[none]) &&
        (fresh.linked[0]?).any (fun r => (paths r.strings).map Prod.snd == #[some raw]) do
      throw (IO.userError "missing old path did not acquire the appended spelling")
  else
    unless fresh==forecast do throw (IO.userError "complete original forecast differs")
  if mode=="refuse" then
    let .error a := enroll s | throw (IO.userError "unexpected source admission")
    let .error b := moveRawPool src s.source raw true | throw (IO.userError "unexpected writer admission")
    unless a=="conflicting original second assignment" && b=="incompatible shared path-index bytes" do throw (IO.userError s!"{a} / {b}")
    IO.println s!"forecast matched; source: {a}; writer: {b}"
    return
  let q ← IO.ofExcept (enroll s)
  let proposed := q.result
  unless q.next.sites.all (fun r => r.field.len==q.next.format.word && q.next.format.read proposed r.field.pos r.field.len==s.plan.base.pool.size) do
    throw (IO.userError "wrong class-width scalar")
  unless q.next.reads.contains s.plan.area do throw (IO.userError "copied pool outside stage-two frame")
  let emitted ← IO.ofExcept (moveRawPool src s.source raw true)
  let reopened ← IO.ofExcept (pathNameSource emitted)
  let some final := reopened | throw (IO.userError "missing final source")
  let n := s.plan.base.pool.size
  unless proposed==emitted && (← IO.ofExcept (ownedSectionSymbols mid))==s.plan.owners &&
    (← IO.ofExcept (ownedSectionSymbols emitted))==s.plan.owners &&
    final.linked.all (fun r => r.rows.all fun (t,i) => !pathTag t || (i==n && r.pool.extract i (i+raw.size+1)==raw.push 0)) &&
    final.worlds.all (fun (_,rs) => rs.all fun r => r.rows.all fun (t,i) =>
      !pathTag t || (i==n && (StringTable.mk r.pool).lookup i==some (visible raw))) do
    throw (IO.userError "final owner, bytes, counted or runtime meaning differs")
  IO.FS.writeBinFile dst emitted
  let observed := if mode=="dangling" then "footprint matched despite changed optional string" else "forecast matched"
  IO.println s!"{observed}, old.size={n}, {q.next.sites.size} sites, counted={q.next.sites.filter (·.counted.isSome) |>.size}, unique fields={repr (q.next.sites.toList.map PathIndex.field).eraseDups}, fixed={q.next.fixed.length}, read spans={q.next.reads.length}, visible={repr (String.fromUTF8? (visible raw))}"
