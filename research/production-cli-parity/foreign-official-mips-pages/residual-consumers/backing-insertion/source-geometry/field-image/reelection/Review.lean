import Caller
import DirectWitness
open Patchelf Elf ClassView Fields Patchelf.Research.Growth

private def fromWords : (ws : List PlacementWrite) → Option {es : List Assignment // ws=es.map Assignment.write}
  | [] => some ⟨[],rfl⟩
  | .copy .. :: _ => none
  | .word s b k v :: ws => do
    let ⟨es,h⟩ ← fromWords ws
    return ⟨⟨s,b,k,v⟩::es,congrArg (PlacementWrite.word s b k v :: ·) h⟩

private instance (a : Assignment) (q : Span) : Decidable (compatible a q) := by
  unfold compatible Apart; infer_instance
private instance (p : PlacementImage) (m : Move) (es : List Assignment) (q : Span) :
    Decidable (Query p m es q) := by unfold Query; infer_instance
private def sourceCheck (p : PlacementImage) (m : Move) (es : List Assignment) (old text : ByteArray) (d : Span)
    (rows : Array Row) (refs names : Array Ref) :=
  (m.file.len=m.payload.size ∧ p.cut≤p.staged.size ∧ m.file.pos+m.payload.size≤p.staged.size+p.advance ∧
    ∀ a∈es, Fits a.schema a.base p.staged.size a.slot a.value) ∧
  (d.pos+d.len≤p.staged.size+p.advance ∧ d.len%p.format.dynamic.size=0 ∧ rows.size<d.len/p.format.dynamic.size ∧
    (∀ i : Fin (d.len/p.format.dynamic.size), ∀ k ∈ [Slot.tag,.value], Query p m es (dynField p.format d i k)) ∧
    (∀ i : Fin rows.size, rows[i].1≠0 ∧ sourceWord p es d i .tag=rows[i].1 ∧ sourceWord p es d i .value=rows[i].2) ∧
    sourceWord p es d rows.size .tag=0) ∧
  (m.payload=old++text.push 0 ∧ StringTable.NoNullBytes text ∧
   (sourceRefs old text rows).toOption=some refs ∧ (sourceRefs old text (sourceTail p es d rows.size)).toOption=some names)
private instance (p m es old text d rows refs names) : Decidable (sourceCheck p m es old text d rows refs names) := by
  unfold sourceCheck Fits; infer_instance
private theorem okOf {r : Except String α} (h : r.toOption=some x) : r=.ok x := by cases r <;> simp_all [Except.toOption]
private def attached (x : Except String α) : Except String {v // x=.ok v} :=
  match x with | .error e => .error e | .ok v => .ok ⟨v,rfl⟩
def main (argv : List String) : IO Unit := do
  let [file] := argv | throw (IO.userError "original ELF")
  let src ← IO.FS.readBinFile file
  let text := "/nonexistent:$ORIGIN/libs".toUTF8
  let ⟨v,sourceView⟩ ← IO.ofExcept (attached (view src))
  let dyn ← IO.ofExcept (v.section src ".dynamic")
  let oldPool ← IO.ofExcept (v.section src ".dynstr")
  let old := oldPool.file.bytes src
  let origRows ← IO.ofExcept (v.format.rows src dyn.file)
  let ⟨(tail,names),oldTail⟩ ← IO.ofExcept (attached (mipsPathResidual v src dyn oldPool))
  let ⟨before,oldRefs⟩ ← IO.ofExcept (attached (v.dynamicStrings src))
  let refs := before.map fun (k,s) => if pathTag k then (15,text) else (k,s)
  let ⟨.placed p finish,prepared⟩ ← IO.ofExcept (attached (prepareInsertion src text 15 false none 4096 false true none false false true)) |
    throw (IO.userError "not a planned growth")
  let some ⟨es,words⟩ := fromWords p.operations.writes.toList | throw (IO.userError "source stages a record copy")
  match hm : p.moves with
  | #[m] =>
    let rows := origRows.map fun (tag,ix) =>
      if pathTag tag then (15,old.size) else (tag,if tag=5 then m.addr else if tag=10 then m.file.len else ix)
    if good : sourceCheck p m es old text dyn.file rows refs names then
      have ⟨⟨n,c,fit,fs⟩,⟨dv,al,room,qs,ac,st⟩,payload,safe,srcRefs,srcTail⟩ := good
      let pred := sourceTail p es dyn.file rows.size
      let ⟨(oldPath,readSpans),hprep⟩ ← IO.ofExcept (attached (preflight v src))
      let coveredOld ← IO.ofExcept (if h : covered oldPath readSpans then .ok (PLift.up h) else .error "old path coverage")
      let tailMatch ← IO.ofExcept (if h : tail=pred then .ok (PLift.up h) else .error "source tail changed")
      unless p.staged==src do throw (IO.userError "source staging changed")
      let vnew : View := {v with format:=p.format}
      let pool := {oldPool with file:=m.file}
      have _checked := allocator src text 4096 sourceView hprep coveredOld.down prepared ⟨words,hm,n,c,fit,fs⟩ dyn pool rows
        ⟨dv,al,room,qs,ac,st⟩ (w := vnew) rfl rfl old payload safe oldRefs (okOf srcRefs) (tailMatch.down ▸ oldTail) (okOf srcTail)
      let ⟨geo⟩ ← IO.ofExcept (Columns.geometry v p m es)
      let ⟨area,ns⟩ ← IO.ofExcept (Columns.originalNames v p m es)
      let pool' := {oldPool with file:=m.file,addr:=m.addr}
      let ⟨dyRole⟩ ← IO.ofExcept (Columns.selected v p es area ".dynamic" dyn)
      let ⟨dsRole⟩ ← IO.ofExcept (Columns.selected v p es area ".dynstr" pool')
      let w := Columns.projected v p es
      let typed ← IO.ofExcept (if h : dyn.kind=6 ∧ pool'.kind=3 ∧ (w.sections[dyn.link]? == some pool')=true
        then .ok (PLift.up h) else .error "derived section types or link differ")
      have _finalLinked := Columns.linked v p m es ⟨words,hm,n,c,fit,fs⟩ geo ns dyRole dsRole typed.down rfl old text
        payload safe rows ⟨dv,al,room,qs,ac,st⟩ (okOf srcRefs) (okOf srcTail)
      let ⟨di,pi,oi,rights⟩ ← IO.ofExcept (Columns.direct v p m es dyn.file rows)
      have _both : ∃ out, p.emit=.ok out ∧ (do (← view out).dynamicStrings out)=.ok refs ∧
          (do runtimeStrings (← view out) out)=.ok refs := by
        obtain ⟨out,hout,_,linked,_⟩ := _finalLinked
        exact ⟨out,hout,linked,Columns.runtime v p m es ⟨words,hm,n,c,fit,fs⟩ geo hout dyn.file rows
          ⟨dv,al,room,qs,ac,st⟩ rights.down old text payload safe (okOf srcRefs)⟩
      IO.println ("original DYNAMIC and pool/row LOAD ordinals",di.val,pi.val,oi.val)
      IO.println ("original/derived header table",v.sht.pos,w.sht.pos,"original/derived names",area.pos,(Surfaced p area).pos)
      -- Compare the other consumer selections only after proving source admission for this scan.
      let out ← IO.ofExcept p.emit
      let actual ← IO.ofExcept (setClassPath src text true none 4096 false)
      let rawView ← IO.ofExcept (view out)
      let rawDyn ← IO.ofExcept (rawView.section out ".dynamic")
      let rawPool ← IO.ofExcept (rawView.section out ".dynstr")
      unless (← IO.ofExcept (finish out))==actual && out==actual && rawView.format==vnew.format &&
        rawDyn.file==dyn.file && rawPool.file==pool.file && (← IO.ofExcept (rawView.dynamicStrings out))==refs &&
        (← IO.ofExcept (runtimeStrings rawView out))==refs && (← IO.ofExcept (mipsPathResidual rawView out rawDyn rawPool))==(tail,names) do
        throw (IO.userError "reopened result differs")
      IO.println (p.advance,p.operations.writes.size,rows.size,tail.size,refs.map (fun (k,s) => (k,String.fromUTF8? s)),names.map (fun (k,s) => (k,String.fromUTF8? s)))
    else throw (IO.userError "original source qualification refused")
  | _ => throw (IO.userError "several moved owners")
