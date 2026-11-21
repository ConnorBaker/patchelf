import ProfileControl
import DirectWitness
import Patchelf.Elf.ClassPathSlot
set_option linter.unusedVariables false
open Patchelf Elf ClassView Fields
open Patchelf.Research.MipsGrowth DirectRelocations
private def slots : List Slot := [.ident,.kind,.machine,.version,.entry,.phoff,.shoff,.flags,.ehsize,.phentsize,.phnum,.shentsize,.shnum,.shstrndx,.offset,.address,.physicalAddress,.fileSize,.memorySize,.alignment,.name,.link,.info,.entrySize,.tag,.value]
private theorem mem_slots (s : Slot) : s ∈ slots := by cases s <;> decide
private def fromWords : (ws : List PlacementWrite) → Option {es : List Assignment // ws=es.map Assignment.write}
  | [] => some ⟨[],rfl⟩
  | .copy .. :: _ => none
  | .word s b k v :: ws => do
    let ⟨es,h⟩ ← fromWords ws
    return ⟨⟨s,b,k,v⟩::es,congrArg (PlacementWrite.word s b k v :: ·) h⟩
deriving instance DecidableEq for Span, Format, Except
private instance (a : Assignment) (q : Span) : Decidable (compatible a q) := by unfold compatible Apart; infer_instance
private instance (p m es q) : Decidable (Query p m es q) := by unfold Query; infer_instance
private instance (p m es q) : Decidable (Frame p m es q) := by unfold Frame Apart; infer_instance
private instance (s b n k v) : Decidable (Fits s b n k v) := by unfold Fits; infer_instance
private instance (p m es v w a n) : Decidable (windowCheck p m es v w a n) := by
  unfold windowCheck
  split <;> infer_instance
private def attached (x : Except String α) : Except String {a // x=.ok a} :=
  match x with | .ok a => .ok ⟨a,rfl⟩ | .error e => .error e
private def run (src : ByteArray) (label : String) : IO Unit := do
  let originalSource := src
  let src ← IO.ofExcept (mipsPathSource (← IO.ofExcept (view src)) src false)
  let text := "$ORIGIN/libss".toUTF8
  let ⟨v,hview⟩ ← IO.ofExcept (attached (view src))
  let ⟨(base,rows),oldRead⟩ ← IO.ofExcept (attached (v.readDynamicExtent src none (v.dynamicExtents src v.pht.pos) "ambiguous runtime DYNAMIC"))
  let ⟨.placed p finish,_⟩ ← IO.ofExcept (attached (prepareInsertion src text 15 false none 4096 false true none false false true)) | throw (IO.userError "no placement")
  let some ⟨es,words⟩ := fromWords p.operations.writes.toList | throw (IO.userError "copy operation")
  match hm : p.moves with
  | #[m] =>
    if shape : m.file.len=m.payload.size ∧ p.cut≤p.staged.size ∧ m.file.pos+m.payload.size≤p.staged.size+p.advance ∧ ∀ a∈es, Fits a.schema a.base p.staged.size a.slot a.value then
      if format : p.format=v.format then
        let w := Columns.projected v p es
        if counts : v.segments.size=w.segments.size then
         if query : ∀ i : Fin w.segments.size, ∀ s∈slots, Query p m es (w.format.program.locate s (w.phBase i)) then
           let windows := selectedWindows rows
           let mut rights : List ((a : Nat) × (n : Nat) × (area : Span) × Unit) := []
           for (a,n) in windows do
             let ⟨area,read⟩ ← IO.ofExcept (attached (v.backing p.staged a n))
             if good : Frame p m es area ∧ Surfaced p area=area ∧ ∀ i : Fin v.segments.size,
                 QueryFields (v.format.field p.staged v.format.program (v.phBase i)) (plannedProgram p es w i) p.staged.size (p.staged.size+p.advance) a n then
               rights := ⟨a,n,area,()⟩::rights
             else throw (IO.userError "window source condition")
           let ⟨windowsProof⟩ ← IO.ofExcept (if h : ∀ q ∈ selectedWindows rows, windowCheck p m es v w q.1 q.2 then .ok (PLift.up h) else .error "source window check")
           have resource : RelocationProfile p m es v w rows := ⟨rfl,format.symm,counts,
             fun i hi slot => query ⟨i,hi⟩ slot (mem_slots slot),checked_windows windowsProof⟩
           let ⟨geo⟩ ← IO.ofExcept (Columns.geometry v p m es)
           let dyn ← IO.ofExcept (v.section src ".dynamic")
           let pool ← IO.ofExcept (v.section src ".dynstr")
           let changed := rows.map fun (tag,ix) => if pathTag tag then (15,pool.file.len) else
             (tag,if tag=5 then m.addr else if tag=10 then m.file.len else ix)
           let ⟨di,_,oi,mapRights⟩ ← IO.ofExcept (Columns.direct v p m es dyn.file changed)
           let va := Columns.progs v p es di .address
           let ⟨original⟩ ← IO.ofExcept (if h : p.staged=src ∧ v.i386Pages p.staged=none ∧
               v.dynamicExtents p.staged v.pht.pos=#[⟨base,dyn.file.len⟩] ∧ dyn.file.len≠0 ∧ Columns.hdr p es .machine=8 then .ok (PLift.up h) else .error "source original reader")
           let ⟨decl⟩ ← IO.ofExcept (if h : plannedExtents v p es=#[⟨va,dyn.file.len⟩] then .ok (PLift.up h) else .error "source dynamic declaration")
           let ⟨coords⟩ ← IO.ofExcept (if h : ∀ k∈tags, coord rows k=coord changed k then .ok (PLift.up h) else .error "source coordinate meaning")
           let ⟨cell⟩ ← IO.ofExcept (if h : dyn.file.pos+dyn.file.len≤p.staged.size+p.advance ∧
               dyn.file.len%p.format.dynamic.size=0 ∧ changed.size<dyn.file.len/p.format.dynamic.size ∧
               (∀ j : Fin (dyn.file.len/p.format.dynamic.size), ∀ k∈[Slot.tag,.value], Query p m es (dynField p.format dyn.file j k)) ∧
               (∀ j : Fin changed.size, changed[j].1≠0 ∧ sourceWord p es dyn.file j .tag=changed[j].1 ∧ sourceWord p es dyn.file j .value=changed[j].2) ∧
               sourceWord p es dyn.file changed.size .tag=0 then .ok (PLift.up h) else .error "source row cells")
           let ⟨tables,seen⟩ ← IO.ofExcept (attached (v.observeRelocationRows p.staged none rows sample))
           have hp : Profile p m es := ⟨words,hm,shape.1,shape.2.1,shape.2.2.1,shape.2.2.2⟩
           have hc : RowProfile p m es dyn.file changed := ⟨cell.1,cell.2.1,cell.2.2.1,cell.2.2.2.1,cell.2.2.2.2.1,cell.2.2.2.2.2⟩
           have hr : v.readDynamicExtent p.staged none #[⟨base,dyn.file.len⟩] "ambiguous runtime DYNAMIC" = Except.ok (base,rows) := by
             rw [←original.1,original.2.2.1] at oldRead
             exact oldRead
           have _certified := retained v p m es hp geo resource coords
             (by simpa [original.1] using hview) original.2.1 original.2.2.1 original.2.2.2.1 hr seen original.2.2.2.2
             va dyn.file oi mapRights.down.addr decl hc
           let raw ← IO.ofExcept p.emit
           let final ← IO.ofExcept (finish raw)
           unless final==raw do throw (IO.userError "finish changes raw")
           let actual ← IO.ofExcept (setClassPath originalSource text true none 4096 false)
           unless final==actual do throw (IO.userError "actual caller differs")
           let old ← IO.ofExcept (v.observeRelocationRows p.staged none rows sample)
           let new ← IO.ofExcept (v.observeRelocationRows raw none rows sample)
           unless old==new do throw (IO.userError "actual inner observer differs")
           for ⟨_,_,area,_⟩ in rights do
             let bad : Assignment := ⟨[(.value,1)],area.pos,.value,1⟩
             if decide (Frame p m (es++[bad]) area) then throw (IO.userError "mutated table was source-licensed")
             let changedByte := raw.set! area.pos (raw[area.pos]! ^^^ 1)
             if (retainRuntimeRelocations p.staged changedByte).isOk then throw (IO.userError "mutated REL passed guard")
           IO.println (label,p.advance,windows,rights.length,old.size,src.size,raw.size)
         else throw (IO.userError "PHT source query")
        else throw (IO.userError "PHT count")
      else throw (IO.userError "format")
    else throw (IO.userError "schedule profile")
  | _ => throw (IO.userError "several moves")
def main (args : List String) : IO Unit := do
  let [original] := args | throw (IO.userError "libfoo original")
  let orig ← IO.FS.readBinFile original
  let prepared ← IO.ofExcept (setClassPath orig "/nonexistent".toUTF8 true none 4096 false)
  run prepared "provider/free"
  let v ← IO.ofExcept (view prepared)
  let pool ← IO.ofExcept (v.section prepared ".dynstr")
  let some load := v.segments.find? (fun p => p.kind==1 && pool.file.pos≥p.file.pos && pool.file.pos+pool.file.len≤p.file.pos+p.file.len) | throw (IO.userError "pool owner")
  let cut := load.file.pos+load.file.len
  run (prepared.set! cut 1) "provider/occupied"
