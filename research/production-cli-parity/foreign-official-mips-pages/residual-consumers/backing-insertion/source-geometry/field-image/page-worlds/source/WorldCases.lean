import Caller
import DirectWitness
import PathRoles
open Patchelf Elf ClassView Fields Patchelf.Research.Growth

private instance : DecidableEq ByteArray := fun a b => decidable_of_iff (a.data=b.data) (by cases a; cases b; simp)
deriving instance DecidableEq for Except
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
private instance (p page layers writes debug) : Decidable (Columns.DebugWritable p page layers writes debug) := by
  unfold Columns.DebugWritable Columns.DebugAllowed; split <;> infer_instance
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
private instance (f size page layers writes debug) : Decidable (Columns.DebugAllowed f size page layers writes debug) := by
  unfold Columns.DebugAllowed; split <;> infer_instance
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
      let ⟨planned,plannedEq⟩ ← IO.ofExcept (attached (phtWorlds w (Columns.progs v p es) .both))
      let ⟨decl⟩ ← IO.ofExcept (if h : Patchelf.Research.MipsGrowth.plannedExtents v p es=#[⟨Columns.progs v p es di .address,dyn.file.len⟩]
        then .ok (PLift.up h) else .error "source planned DYNAMIC declaration")
      -- These are the complete original/planned fields; no emitted reader is run.
      for world in planned do
        let ⟨originD⟩ ← IO.ofExcept (if h : pageOrigin world.2.1 ⟨Columns.progs v p es di .address,dyn.file.len⟩=some dyn.file.pos
          then .ok (PLift.up h) else .error "source planned DYNAMIC page origin")
        let ⟨originP⟩ ← IO.ofExcept (if h : pageOrigin world.2.1 ⟨m.addr,m.file.len⟩=some m.file.pos
          then .ok (PLift.up h) else .error "source planned pool page origin")
        for root in world.2.2 do
          let ⟨canon⟩ ← IO.ofExcept (if h : root=w.pht.pos then .ok (PLift.up h) else .error "source planned PHT root")
          have _allRoles : ∃ out, p.emit=.ok out ∧
              w.mappedDynamic out world.2.1 root=.ok (Columns.progs v p es di .address,rows) ∧
              w.mappedPool out world.2.1 rows=.ok (m.addr,m.payload) := by
            obtain ⟨out,em,_,_,_,_⟩ := image p m es ⟨words,hm,n,c,fit,fs⟩
            exact ⟨out,em,Columns.mappedRole v p m es ⟨words,hm,n,c,fit,fs⟩ geo em dyn.file rows
              ⟨dv,al,room,qs,ac,st⟩ rights.down world.2.1 root canon decl originD originP⟩
      let ⟨all⟩ ← IO.ofExcept (if h : ∀ world∈planned,
          pageOrigin world.2.1 ⟨Columns.progs v p es di .address,dyn.file.len⟩=some dyn.file.pos ∧
          pageOrigin world.2.1 ⟨m.addr,m.file.len⟩=some m.file.pos ∧
          (∀ root∈world.2.2, root=w.pht.pos) ∧
          Columns.DebugWritable p world.1 world.2.1 (Columns.plannedWrites v p es)
            (mipsDebugWord p.format (Columns.progs v p es di .address) rows)
        then .ok (PLift.up h) else .error "source planned complete worlds")
      have poolRefs : refStrings m.payload rows=.ok refs := by
        rw [payload]; exact source_refs old text rows safe (okOf srcRefs)
      have resource : Columns.WorldProfile v p m es dyn.file rows di planned refs := ⟨plannedEq,decl,poolRefs,all⟩
      let ⟨oldWorlds,oldSelected⟩ ← IO.ofExcept (attached (phtWorlds v (fun i => v.format.field src v.format.program (v.phBase i)) .both))
      let ⟨oldStrings,oldStringRead⟩ ← IO.ofExcept (attached (refStrings old origRows))
      let ⟨origins⟩ ← IO.ofExcept (if h : ∀ world∈oldWorlds,
          (∀ root∈world.2.2, v.mappedDynamic src world.2.1 root=.ok (dyn.addr,origRows) ∧
            v.mappedPool src world.2.1 origRows=.ok (oldPool.addr,old)) ∧
          Columns.DebugAllowed v.format src.size world.1 world.2.1 (Columns.writesAt v src) (mipsDebugWord v.format dyn.addr origRows)
        then .ok (PLift.up h) else .error "original role reads")
      let ⟨shape⟩ ← IO.ofExcept (if h : Columns.worldShape oldWorlds=Columns.roster ∧ Columns.worldShape planned=Columns.roster
        then .ok (PLift.up h) else .error "source page/root profile")
      let ⟨debug⟩ ← IO.ofExcept (if h : mipsDebugWord v.format dyn.addr origRows=mipsDebugWord p.format (Columns.progs v p es di .address) rows
        then .ok (PLift.up h) else .error "source debug target changed")
      have original : Columns.OriginalRoles src v oldWorlds dyn.addr origRows old oldStrings :=
        ⟨sourceView,oldSelected,oldStringRead,fun world hw =>
          ⟨fun root hr => ⟨(origins world hw).1 root hr |>.1,oldPool.addr,(origins world hw).1 root hr |>.2⟩,(origins world hw).2⟩⟩
      let action := fun rs => rs.map (Columns.pathRef 15 ((StringTable.findNullFrom text 0 0).getD text))
      have _guard : ∃ out, p.emit=.ok out ∧ retainMipsRoles src out (some action)=.ok () := by
        obtain ⟨out,em,_,_,_,_⟩ := image p m es ⟨words,hm,n,c,fit,fs⟩
        exact ⟨out,em,Columns.pathRetained src v p m es ⟨words,hm,n,c,fit,fs⟩ geo em dyn.file rows
          ⟨dv,al,room,qs,ac,st⟩ rights.down v oldWorlds planned dyn.addr origRows old old text oldStrings 15 original
          (Or.inl rfl) (fun _ _ _ _ _ h => h) payload rfl plannedEq decl all shape.1 shape.2 debug⟩
      IO.println ("source planned world pages/origins",planned.map fun world => (world.1,world.2.2))
      have _both : ∃ out, p.emit=.ok out ∧ (do (← view out).dynamicStrings out)=.ok refs ∧
          (do runtimeStrings (← view out) out)=.ok refs := by
        obtain ⟨out,hout,_,linked,_⟩ := _finalLinked
        exact ⟨out,hout,linked,Columns.runtime v p m es ⟨words,hm,n,c,fit,fs⟩ geo hout dyn.file rows
          ⟨dv,al,room,qs,ac,st⟩ rights.down old text payload safe (okOf srcRefs)⟩
      IO.println ("original DYNAMIC and pool/row LOAD ordinals",di.val,pi.val,oi.val)
      IO.println ("original/derived header table",v.sht.pos,w.sht.pos,"original/derived names",area.pos,(Surfaced p area).pos)
      -- Compare the other consumer selections only after proving source admission for this scan.
      let ⟨out,em⟩ ← IO.ofExcept (attached p.emit)
      have _worlds := Columns.worlds v p m es ⟨words,hm,n,c,fit,fs⟩ geo em
      have _selected : (do let z ← view out; phtWorlds z (fun i => z.format.field out z.format.program (z.phBase i)) .both)=.ok planned :=
        _worlds.trans plannedEq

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
