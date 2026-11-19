import RetainedSegments
open Patchelf Elf ClassView
open Patchelf.Research SourceStage RetainedSegments ProductionInsertion

def elect (src : ByteArray) (text : ByteArray) : Except String (View × PathPlacement × ByteArray) := do
  let v ← view src
  let f := v.format
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let ds ← uniqueIndex v.sections (· == pool) "dynamic string pool"
  let prog := fun i => f.field src f.program (v.phBase i)
  let indices := v.segments.zipIdx.filterMap fun (q,i) =>
    if q.kind == 1 && pool.addr ≥ prog i .address &&
      pool.addr+pool.file.len ≤ prog i .address+q.file.len &&
      q.file.pos+pool.addr == pool.file.pos+prog i .address then some i else none
  let #[load] := indices | throw "ambiguous LOAD"
  let owner := prog load
  let cut := owner .offset+owner .fileSize
  let align := max 1 (f.field src f.sectionTable (v.shBase ds) .alignment)
  let pos := Layout.roundUp cut align
  let addr := owner .address+owner .fileSize+pos-cut
  let payload := pool.file.bytes src ++ text.push 0
  let ids := (Array.range (dyn.file.len/f.dynamic.size)).takeWhile fun i =>
    f.field src f.dynamic (dyn.file.pos+i*f.dynamic.size) .tag != 0
  let row := fun i => f.field src f.dynamic (dyn.file.pos+i*f.dynamic.size)
  let strtab ← uniqueIndex ids (fun i => row i .tag == 5) "DT_STRTAB"
  let strsz ← uniqueIndex ids (fun i => row i .tag == 10) "DT_STRSZ"
  let p : PathPlacement := ⟨ds,load,dyn.file,strtab,strsz,ids.size,pos,addr,payload.size,
    pool.file.len,owner .fileSize+(pos+payload.size-cut),29⟩
  pure (v,p,payload)

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "INPUT")
  let src ← IO.FS.readBinFile file
  let (v,p,payload) ← IO.ofExcept (elect src "$ORIGIN/lib".toUTF8)
  IO.println s!"source={file};retainedAdmission={admitted v src p payload};poolDest={p.off};poolSize={payload.size}"
  for i in [:v.segments.size] do
    let some s := v.segments[i]? | throw (IO.userError "source segment")
    if foreign s then IO.println s!"retained={i};kind={s.kind};pos={s.file.pos};len={s.file.len}"
  match insertDynamicString src "$ORIGIN/lib".toUTF8 29 false none 4096 true with
  | .error e => IO.println s!"actual={e}"
  | .ok _ => IO.println "actual=ok"
  let notes := v.segments.zipIdx.filterMap fun (s,i) => if s.kind == 4 then some i else none
  if let some i := notes[0]? then
    let some a := (p.assignments v).head? | throw (IO.userError "empty writes")
    let at_ := a.span.pos
    let b ← IO.ofExcept (v.format.put src v.format.program (v.phBase i) .offset at_)
    let b ← IO.ofExcept (v.format.put b v.format.program (v.phBase i) .fileSize 1)
    let (w,q,bytes) ← IO.ofExcept (elect b "$ORIGIN/lib".toUTF8)
    IO.println s!"counterNOTE={i};alias={at_};retainedAdmission={admitted w b q bytes}"
    match insertDynamicString b "$ORIGIN/lib".toUTF8 29 false none 4096 true with
    | .error e => IO.println s!"counterActual={e}"
    | .ok _ => IO.println "counterActual=ok"
