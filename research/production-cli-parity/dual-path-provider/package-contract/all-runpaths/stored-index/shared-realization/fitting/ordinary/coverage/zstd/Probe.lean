import Patchelf.CLI.Flags
open Patchelf Patchelf.Elf Patchelf.Elf.ClassView

def status {α} (x : Except String α) : String := match x with
| .ok _ => "ok"
| .error e => "error " ++ e

def brief (b : Option ByteArray) : String := match b with
| none => "zero/none"
| some b => s!"{b.size}B {repr (b.extract 0 (min 32 b.size)).data.toList}"

def compareObjects (label : String) (a b : MappedPathSet.InitialObjectMeaning) : IO Unit := do
  IO.println s!"{label}: linked {a.1.length}/{b.1.length}, worlds {a.2.length}/{b.2.length}"
  for ((t,i,x),(u,j,y)) in a.1.zip b.1 do
    if t != u || i != j || x != y then IO.println s!"linked table={t}/{u} sym={i}/{j} old={brief x} new={brief y}"
  for ((page,as),(_,bs)) in a.2.zip b.2 do
    for ((ad,ar),(bd,br)) in as.zip bs do
      for (kind,xs,ys) in [("declared",ad,bd),("runtime",ar,br)] do
        for ((t,i,f,n,x),(u,j,g,m,y)) in xs.zip ys do
          if t != u || i != j || f != g || n != m || x != y then
            IO.println s!"page={page} {kind} table={t}/{u} sym={i}/{j} oldfile={brief f} newfile={brief g} oldmem={n}:{brief x} newmem={m}:{brief y}"

def normVal (v : ObjectValue) := (v.2.1,v.2.2)
def normRole (r : List ObjectValue × List ObjectValue) := (r.1.map normVal,r.2.map normVal)
def payloads (a : MappedPathSet.InitialObjectMeaning) :=
  (a.1.map (fun x => x.2), a.2.map (fun x => (x.1,x.2.map normRole)))

def normImport (r : PathVersionNeeds.Import) : PathVersionNeeds.Import :=
  {r with retainedCell := r.retainedCell.map (fun (b : ByteArray) => (b.set! 6 0).set! 7 0)}
def normImports (xs : PathVersionNeeds.Imports) := xs.map fun x =>
  (x.1,x.2.1,x.2.2.1,normImport x.2.2.2)

def main (args : List String) : IO Unit := do
  let [sourceFile,candidateFile,upstreamFile] := args | throw (IO.userError "expected SOURCE CANDIDATE UPSTREAM")
  let src ← IO.FS.readBinFile sourceFile
  let .ok p := parse src | throw (IO.userError "parse")
  let .ok (.bytes candidate) := CLI.replaceMultiplePathsBytes {forceRpath := true} src p.elf "$ORIGIN/../lib".toUTF8 | throw (IO.userError "candidate")
  IO.FS.writeBinFile candidateFile candidate
  let .ok (some seen) := pathNameSource src | throw (IO.userError "source")
  if let .ok v := Adapter.ofElfFile p.elf then
    if let some rows := p.elf.dynamic then
      for row in rows do
        if row.isRpathish then
          let slot := exclusiveSlotAt? src p.elf v row none (some "$ORIGIN/../lib".toUTF8)
          IO.println s!"exclusiveSlot={repr (slot.map (fun (bounds,proof) => (bounds,proof.isSome)))}"
  let .ok old := MappedPathSet.initialObjects src | throw (IO.userError "objects")
  for (name,bytes) in [("candidate",candidate),("upstream",← IO.FS.readBinFile upstreamFile)] do
    IO.println s!"{name} check={status (MappedPathSet.check src seen "$ORIGIN/../lib".toUTF8 true bytes)}"
    IO.println s!"{name} validate={repr (validateBytes bytes)}"
    if let .ok (some target) := pathNameSource bytes then
      IO.println s!"{name} requestedMeaning={MappedPathSet.normalize target.meaning == MappedPathSet.setMeaning seen.meaning "$ORIGIN/../lib".toUTF8 true} policy={MappedPathSet.policies target == MappedPathSet.policies seen} versions={status (PathVersionNeeds.check src seen bytes target)}"
    if let .ok (some target) := pathNameSource bytes then
      let .ok oldNeed := PathVersionNeeds.atSource src seen | throw (IO.userError "old need")
      let .ok newNeed := PathVersionNeeds.atSource bytes target | throw (IO.userError "new need")
      let .ok oi := PathVersionNeeds.importsAt src seen oldNeed | throw (IO.userError "old imports")
      let .ok ni := PathVersionNeeds.importsAt bytes target newNeed | throw (IO.userError "new imports")
      IO.println s!"{name} demandEquality={oldNeed == newNeed}"
      for ((page,os),(_,ns)) in oi.zip ni do
        for (oa,na) in os.zip ns do
          let diffs := (oa.toList.zip na.toList).filter (fun (a,b) => a != b)
          IO.println s!"{name} ignoreRetainedShndx={normImports oa == normImports na}"
          IO.println s!"{name} page={page} imports={oa.size}/{na.size} changed={diffs.length}"
          for (a,b) in diffs.take 2 do
            let ai := a.2.2.2
            let bi := b.2.2.2
            if page == 65536 then IO.println s!"cells old={brief ai.retainedCell} new={brief bi.retainedCell}"
            IO.println s!"import ids={a.1},{a.2.1},{a.2.2.1}/{b.1},{b.2.1},{b.2.2.1} nameEqual={ai.name == bi.name} infoEqual={ai.info == bi.info} otherEqual={ai.other == bi.other} highEqual={ai.high == bi.high} bindingEqual={ai.binding == bi.binding} cellEqual={ai.retainedCell == bi.retainedCell}"
    IO.println s!"{name} reloc={status (retainRuntimeRelocations src bytes)}"
    match MappedPathSet.initialObjects bytes with
    | .error e => IO.println s!"objects error {e}"
    | .ok now =>
      IO.println s!"{name} objectPayloadsIgnoringTableIndex={payloads old == payloads now}"
      compareObjects name old now
