import MipsVersionPublication
import DirectWitness
open Patchelf Elf ClassView Fields Fields.VersionGrowth

private def asAssignments : (ws : List PlacementWrite) → Option {es : List Assignment // ws=es.map Assignment.write}
  | [] => some ⟨[],rfl⟩
  | .copy .. :: _ => none
  | .word s b k v :: ws => do
    let ⟨es,h⟩ ← asAssignments ws
    return ⟨⟨s,b,k,v⟩::es,congrArg (PlacementWrite.word s b k v :: ·) h⟩

private instance : Decidable (Fits s b n k v) := by unfold Fits; infer_instance
private instance : Decidable (compatible a q) := by unfold compatible Apart; infer_instance
private instance : Decidable (Query p m es q) := by unfold Query; infer_instance
private def require (P : Prop) [Decidable P] (msg : String) : IO (PLift P) :=
  if h : P then pure ⟨h⟩ else throw (IO.userError msg)
private def capture (x : Except String α) : Except String {a // x=.ok a} :=
  match x with | .ok a => .ok ⟨a,rfl⟩ | .error e => .error e
private def describe (d : PathVersionNeeds.Demand) := (String.fromUTF8? d.1,d.2.2.map fun a => String.fromUTF8? a.2.2.2)
private def run (src : ByteArray) (text : ByteArray) : IO Unit := do
  let ⟨v,viewed⟩ ← IO.ofExcept (capture (view src))
  let before ← IO.ofExcept (PathVersionNeeds.sections src v)
  let clean ← IO.ofExcept (mipsPathSource v src false)
  let cv ← IO.ofExcept (view clean)
  let .placed p finish ← IO.ofExcept (prepareInsertion clean text 15 false none 4096 false true none false false true)
    | throw (IO.userError "no placement")
  let some ⟨es,words⟩ := asAssignments p.operations.writes.toList | throw (IO.userError "copy")
  match hm : p.moves with
  | #[m] =>
    if h : m.file.len=m.payload.size ∧ p.cut≤p.staged.size ∧ m.file.pos+m.payload.size≤p.staged.size+p.advance ∧
        ∀ a∈es, Fits a.schema a.base p.staged.size a.slot a.value then
      let hp := Fields.Profile.mk words hm h.1 h.2.1 h.2.2.1 h.2.2.2
      let ⟨g⟩ ← IO.ofExcept (Columns.geometry cv p m es)
      let dyn ← IO.ofExcept (cv.section clean ".dynamic")
      let d := dyn.file
      let pool ← IO.ofExcept (cv.section clean ".dynstr")
      let old := pool.file.bytes clean
      let nextPool : ClassView.Section := {pool with file:=m.file,addr:=m.addr}
      let rawRows ← IO.ofExcept (cv.format.rows clean d)
      let rows : Array Row := rawRows.map fun (k,ix) => if pathTag k then (15,old.size) else
        (k,if k=5 then m.addr else if k=10 then m.file.len else ix)
      let ⟨bounds⟩ ← require (d.pos+d.len≤p.staged.size+p.advance ∧ d.len%p.format.dynamic.size=0 ∧
        rows.size<d.len/p.format.dynamic.size ∧
        (∀ i : Fin (d.len/p.format.dynamic.size), ∀ k∈[Slot.tag,.value], Query p m es (dynField p.format d i k)) ∧
        (∀ i : Fin rows.size, rows[i].1≠0 ∧ sourceWord p es d i .tag=rows[i].1 ∧ sourceWord p es d i .value=rows[i].2) ∧
        sourceWord p es d rows.size .tag=0) "row scope"
      let hr : RowProfile p m es d rows := ⟨bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,bounds.2.2.2.2.1,bounds.2.2.2.2.2⟩
      let ⟨area,ns⟩ ← IO.ofExcept (Columns.originalNames cv p m es)
      let ⟨dj⟩ ← IO.ofExcept (Columns.selected cv p es area ".dynamic" dyn)
      let ⟨pj⟩ ← IO.ofExcept (Columns.selected cv p es area ".dynstr" nextPool)
      let ⟨_,_,_,direct⟩ ← IO.ofExcept (Columns.direct cv p m es d rows)
      let ⟨fmt⟩ ← require (v.format=p.format) "word format differs"
      let prediction ← IO.ofExcept (sysvNoRelVersionPlan src v cv p m es viewed hp g fmt ns dj pj rfl rows hr direct.down)
      let pred := prediction.val
      let original ← IO.ofExcept (mipsPathVersions src)
      let ds : List (List PathVersionNeeds.Demand) := pred.1
      let ⟨raw,em⟩ ← IO.ofExcept (capture p.emit)
      have _actualGuard := admit src text 15 p prediction em
      let actual ← IO.ofExcept (setClassPath src text true none 4096 false)
      let final ← IO.ofExcept (finish raw)
      unless actual==raw && final==raw do throw (IO.userError "other writer")
      let observed ← IO.ofExcept (mipsPathVersions actual)
      unless before==observed.1 && observed==original do throw (IO.userError "version meanings differ")
      let mut exported : List Nat := []
      let mut links : List Nat := []
      for (_,_,_,_,exports,bindings) in observed.2.1 do
        for (_,_,names,_) in exports do exported := names.size::exported
        for binding in bindings do links := (binding.getD []).length::links
      IO.println (p.advance,m.file.pos,ds.map (List.map describe),exported,links)
    else throw (IO.userError "bad word profile")
  | _ => throw (IO.userError "several moves")

def main (args : List String) : IO Unit := do
  match args with
  | [file,text] => run (← IO.FS.readBinFile file) text.toUTF8
  | [file,"--request-file",request] => run (← IO.FS.readBinFile file) (← IO.FS.readBinFile request)
  | _ => throw (IO.userError "ELF and request, optionally --request-file FILE")
