import OriginalCaller
import CleanPlan
open Patchelf Elf ClassView StoredNeeded MappedPathSet CLI
namespace AddPublication
private abbrev marked (r : Except String α) : Except String {x // r=.ok x} :=
  MonadAttach.attach (m := ExceptT String Id) r
private def present (x : Option α) : Except String {a // x=some a} :=
  match x with | some a => .ok ⟨a,rfl⟩ | none => .error "no original path field"

/-- Recover the actual assignment list from original sites and the proved returned candidate. -/
private def assigned (src raw c : ByteArray) (s : PathNameSource) (success : stored src s 29 raw=.ok c) :
    Except String {ws : Words // c=emit src ws} := do
  let some i := s.linked[0]?.bind (fun owner => (owner.rows.find? (·.1==14)).map Prod.snd)
    | throw "missing original SONAME"
  let ⟨p,pp⟩ ← marked (prepare src s 29 true raw.isEmpty)
  let ⟨first,fr⟩ ← present p.sites[0]?
  let ⟨valid⟩ ← SourceWindow.common p src raw i
  let ws := PathIndex.words p.format (p.sites.toList.map (fun x => (x,i))) ++ p.fixed
  return ⟨ws,by
    have chosen := assignPathIndices_useful (linked:=first.field) (initial:=first.old) valid
    cases h : retainRuntimeRelocations src (emit src ws) <;> simp only [ws] at h <;>
      simp [MappedPathSet.stored,pp,fr,chosen,h,bind,Except.bind,pure,Except.pure] at success
    exact success.symm⟩

def afterCleanup (src raw : ByteArray) (s : PathNameSource) (out : ByteArray) : Option ByteArray := do
  let b ← ((checkedCandidate src s raw false out).orElseLazy fun _ =>
    shortened src s raw false >>= fun alt => finishChecked src s raw false alt).toOption
  guard (validateBytes b.val).isOk
  return b.val

structure CleanupResult (src component : ByteArray) (file dest : String) where
  parsed : ParsedElf
  roles : PathNameSource
  raw : ByteArray
  storedBytes : ByteArray
  bytes : ByteArray
  parsedFrom : parse src=.ok parsed
  elected : pathNameSource src = .ok (some roles)
  candidate : stored src roles 29 raw = .ok storedBytes
  cleaned : cleanup src roles storedBytes = .ok bytes
  check : finishChecked src roles raw false storedBytes = checkedCandidate src roles raw false bytes
  kept : RetainedDirect.Kept src bytes
  action : ∀ w w', IO.FS.readBinFile ⟨file⟩ w=.ok src w' →
    flagFile (addArgs component dest file) {outputPath:=some dest} ⟨file⟩ w =
      fromRead (addArgs component dest file) (setArgs raw dest file) {outputPath:=some dest} ⟨file⟩ src parsed
        (alternate src raw roles parsed dest file (afterCleanup src raw roles bytes)) w'

/-- The fresh path/name acquisition for cleanup is on the proved index-only intermediate.
    Final relocation and OS-payload observations are transported through both schedules at once. -/
def cleanedOriginal (src component : ByteArray) (file dest : String) : Except String (CleanupResult src component file dest) := do
  let ⟨pe,s,raw,c,hp,hs,_,hc,_,action⟩ ← original src component file dest
  let ⟨initial,hi⟩ ← assigned src raw c s hc
  let ⟨some (ws,reads),plan⟩ ← marked (cleanPlan src s c) | throw "no active cleanup"
  if ok : Licensed c ws reads then
    let all := ws++initial
    let ⟨v,hv⟩ ← marked (view src)
    let ⟨f,id⟩ ← marked (identify src)
    if geometry : Licensed src all (DormantFrame.footprint src f) then
      let ⟨kept⟩ ← RetainedDirect.original src all v hv ((DormantFrame.view_emit_footprint _ _ _ id geometry).trans hv)
      have same : emit src all=emit c ws := by simp [hi,all,emit,List.foldr_append]
      have cleaned : cleanup src s c=.ok (emit c ws) := by
        rw [cleanup_plan_all,plan]; exact DynamicRows.write_useful ok
      have checked : finishChecked src s raw false c=checkedCandidate src s raw false (emit c ws) := by
        cases accepted : checkedCandidate src s raw false (emit c ws) <;>
          simp [finishChecked,cleaned,accepted,Except.toOption,pure,Except.pure,bind,Except.bind] <;> rfl
      have selected : finishStored src s raw c = afterCleanup src raw s (emit c ws) := by
        unfold finishStored afterCleanup; rw [checked]
      return ⟨pe,s,raw,c,emit c ws,hp,hs,hc,cleaned,checked,same ▸ kept,by simpa only [selected] using action⟩
    else throw "combined plan changes ELF metadata"
  else throw "cleanup conflicts with its reads"
end AddPublication
