import Editor.Dynamic
import Editor.ResolutionErase
import Editor.ResolutionRegister

namespace Editor.ResolutionNote

open Header (Area Entry Format Writes emit)

private def storage (src : ByteArray) (ps ss : Array Entry) : E (Dynamic.MemorySupport × List Area) := do
  let some m := Dynamic.memorySupport src ps ss | throw "uninspected resolution-note memory readers"
  return (m,Header.fileReaders ps m.ranges)

def OriginalOccurrence (src desc out : ByteArray) := ∃ p : Packet src desc, Packet.acquire src desc = .ok p ∧
  Occurrence src desc (some (Header.pageSizes.map (Header.compatible p.programs.2))) out

private abbrev Installed (src desc : ByteArray) :=
  {out // inspect out = .ok ⟨some (some desc),[desc]⟩ ∧ OriginalOccurrence src desc out}

/-- The active original NOTE sequence followed by the cache is one ordinary
    mapped payload. Section indices retain their meaning when the SHT grows. -/
private def insert (src desc : ByteArray) (pageSize : Option Nat) :
    E (Installed src desc) := do
  let ⟨p,hp⟩ ← Dynamic.witness (Packet.acquire src desc)
  let ps := p.programs.2
  let i := p.notes.findIdx p.extendible
  let (support,observed) ← storage src ps p.sections.2
  let spans := observed ++ p.spans
  let worlds := some (Header.pageSizes.map (Header.compatible ps))
  let release (out : Built src desc worlds) : Installed src desc := ⟨out.val,out.reads,p,hp,out.property⟩
  let run := fun (j : Nat) (loc : Nat × Nat × Writes) => do
    let (pos,va,ws) := loc
    unless Header.preserves src spans ws do return none
    p.place worlds j pos va ws fun stage programs _ result =>
      (Header.fileReaders programs support.ranges ++ spans).all fun a => result.area a == stage.area a
  let fresh := fun j => Dynamic.freshPlace src (p.body j) ps p.sections.2 p.metadata support spans 4 pageSize
    (if p.notes[j]?.isSome then none else some 4)
  pageSize.forM Dynamic.allocationPage
  let attached ← p.attached (fun _ => true) fun j t => do
    unless support.ranges.all (!t.memory.overlaps ·) do return none
    run j (t.pos,t.va,(t.pos,p.body j)::t.writes)
  if let some out := attached then return release out
  if let some out ← run i (← fresh i) then return release out
  if i < p.notes.length then
    if let some out ← run p.notes.length (← fresh p.notes.length) then return release out
  throw "note placement changes observed storage"

private def checked (src desc : ByteArray) (pageSize : Option Nat) :
    E {out // inspect out = .ok ⟨some (some desc),[desc]⟩ ∧
      (inspect src = .ok ⟨none,[]⟩ → OriginalOccurrence src desc out)} := do
  let ⟨original,hs⟩ ← Dynamic.witness (inspect src)
  if h : original = ⟨some (some desc),[desc]⟩ then
    return ⟨src,h ▸ hs,by simp [hs,h]⟩
  unless original == ⟨none,[]⟩ do throw stale
  let out ← insert src desc pageSize
  return ⟨out.val,out.property.1,fun _ => out.property.2⟩

def publish (src descriptor : ByteArray) (pageSize : Option Nat := none) : E ByteArray :=
  Subtype.val <$> checked src descriptor pageSize

theorem publish_reads {src desc out pageSize} (h : publish src desc pageSize = .ok out) :
    inspect out = .ok ⟨some (some desc),[desc]⟩ :=
  (Dynamic.checkedProperty (checked src desc pageSize) h).1

theorem publish_first (unmarked : inspect src = .ok ⟨none,[]⟩) (ok : publish src desc pageSize = .ok out) :
    OriginalOccurrence src desc out :=
  (Dynamic.checkedProperty (checked src desc pageSize) ok).2 unmarked

theorem publish_same {src descriptor : ByteArray} (pageSize : Option Nat)
    (h : inspect src = .ok ⟨some (some descriptor),[descriptor]⟩) :
    publish src descriptor pageSize = .ok src := by
  simp only [publish,checked,Dynamic.witness_ok h,bind,Except.bind,↓reduceDIte,pure,Except.pure]
  rfl

abbrev pathDrop (src : ByteArray) :=
  pathErase (fun ps ss _ => Prod.snd <$> storage src ps ss) src

def drop (src : ByteArray) : E ByteArray :=
  Prod.fst <$> eraseWith (fun ps ss _ => Prod.snd <$> storage src ps ss) src

end Editor.ResolutionNote
