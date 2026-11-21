import Patchelf.Elf.MixedPathSpelling
namespace Patchelf.Elf.NeededReplacement.SearchComparison
open ClassView StoredNeeded MappedRequirements
def historical (src text : ByteArray) (pairs : List Names) (s : Source)
    (keepVersionWords := false) : Except String Words := do
  let v := s.view
  need (v.linuxI386 src && !text.isEmpty && !text.data.contains 0 && pairs.length == 1 &&
    !v.sections.any (·.kind == 0x6ffffffd)) "unsupported mixed path spelling"
  let m ← occurrenceMaterials src pairs s
  let dyn ← v.section src ".dynamic"
  let some st := v.sections[dyn.link]? | throw "missing linked strings"
  let (first,used) ← mixedSite v.format (← v.format.rows src dyn.file) dyn.file.pos dyn.file.pos st.file src
  let mut sites := [first]
  let mut reads := used ++ m.frame
  let unavailable ← MappedVersym.phaseExclusions v src s.layers (s.roles.map (·.dynamic))
  for r in s.roles do
    let (va,rows) := r.dynamic
    let table ← v.runtimeOrigin (some s.layers) src va (v.format.dynamic.size*(rows.size+1))
    let pool ← v.runtimeOrigin (some s.layers) src r.pool.1 r.pool.2.size
    let (site,held) ← mixedSite v.format rows va table.pos pool src
    sites := sites ++ [site]
    reads := held ++ reads
    let mut indices := r.symbols.names.mapIdx fun j _ =>
      v.format.field r.symbols.symbols v.format.symbol (j*v.format.symbol.size) .name
    for e in ← demandRows v src s.layers rows r.pool.2 do
      indices := indices ++ (e.occurrences.2.map Prod.fst).toArray
    for i in indices do
      let some name := (StringTable.mk r.pool.2).lookup i | throw "invalid retained version or symbol name"
      reads := ⟨pool.pos+i,name.size+1⟩ :: reads
  let mut blocked := []
  for layer in s.layers do
    for r in unavailable do
      let l := max layer.fileVA.pos r.pos
      let h := min (layer.fileVA.pos+layer.fileVA.len) (r.pos+r.len)
      if l<h then blocked := ⟨layer.fileBase+(l-layer.fileVA.pos),h-l⟩ :: blocked
  for j in [:v.segments.size] do
    let p := v.format.field src v.format.program (v.phBase j)
    if p .kind == 1 && p .flags &&& 1 != 0 then
      let load := loadPages 4096 p
      blocked := ⟨load.fileBase,min load.fileVA.len (src.size-load.fileBase)⟩ :: blocked
  -- A shared candidate must satisfy every role, even when their indices differ.
  let [a,b] := sites.eraseDups | throw "expected two distinct source path sites"
  if keepVersionWords then
    let versions := s.roles.filterMap fun r => r.symbols.version.map fun (word,indices) =>
      (⟨v.format.read src word.pos word.len,indices.size⟩ : Span)
    let writable := a.pool :: b.pool :: a.field :: b.field :: m.sites.toList.map (·.field)
    reads := (← mappedObjectReads s.layers src.size versions writable) ++ reads
  let origins := s.roles.map (·.origin)
  reads := (← spellingWindow v src origins a.pool) ++ (← spellingWindow v src origins b.pool) ++ reads
  let areas ← m.poolOrigins.mapM fun origin => match origin with
    | .inl span => pure span
    | .inr va => v.runtimeOrigin (some s.layers) src va.pos va.len
  need (((m.sites.zip m.goals).zip areas).all fun ((site,goal),w) => site.counted.isSome ||
    maySpell src text goal w a.field b.field) "no compatible joint path and provider spelling"
  let right := pathChoices src text v s dyn first.field b [] reads blocked
  for x in pathChoices src text v s dyn first.field a [] reads blocked do
    for y in right do
      let paths := x ++ y
      if !(decide (Licensed src paths reads)) then continue
      let poolAfter := fun (w : Span) => (⟨Array.ofFn fun i : Fin w.len =>
        (assigned paths (w.pos+i.val)).getD (src[w.pos+i.val]?.getD 0)⟩ : ByteArray)
      let candidates := (m.sites.zip areas).map fun (site,area) => {site with pool := ⟨poolAfter area⟩}
      if let .ok (some (_,ws)) := planPathIndices m.format src .empty candidates m.allowed paths reads m.goals then
        return ws
  throw "no compatible joint path and provider spelling"

def historicalSpelling (src text : ByteArray) (pairs : List Names) : Except String ByteArray := do
  let some s ← elect src | throw "missing original mapped roles"
  let ws ← historical src text pairs s
  let out := emit src ws
  let some t ← elect out | throw "missing final mapped roles"
  let retained := fun (t : Source) => s.objectData == t.objectData &&
    rolesMeaning s.view.format s.roles pairs == rolesMeaning t.view.format t.roles []
  let finish := fun out => do
    let (owners,versions) ← interpret src
    checkObservation true (owners.map (action pairs),versions) out
    checkPathStringRoles src out (some (29,text)) pairs pathStringTag
    retainForeignOperands src out
    need (roleNotesCacheFree (← roleNotes src)) "cached mixed edit"
    return out
  if retained t then return ← finish out
  if s.roles.any (·.symbols.version.isSome) then
    let retry : Option ByteArray := do
      let ws ← (historical src text pairs s true).toOption
      let alternative := emit src ws
      let fresh ← (elect alternative).toOption.join
      guard (retained fresh)
      (finish alternative).toOption
    if let some accepted := retry then return accepted
  throw "mixed edit changes mapped version, object or symbol"
end Patchelf.Elf.NeededReplacement.SearchComparison
