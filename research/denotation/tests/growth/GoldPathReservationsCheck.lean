import GoldPathReservations
import ElfTheory.FirstPath
import Editor.SearchPath
import Batteries.Tactic.OpenPrivate

open Editor Editor.Header ElfTheory
open private frame fits from ElfTheory.TableExtent

private def certificate? (q : Acquisition.Query α) (file : ByteArray) (held : List Area) (pre post wires : Writes)
    (source : ∀ w ∈ wires, w.1+(w.2.size+1) ≤ file.size ∧ file.extract w.1 (w.1+(w.2.size+1)) = w.2.push 0) :=
  if paid : (∀ a ∈ q.spans file, a ∈ held ∧ a.stop ≤ file.size) ∧ preserves file (q.spans file) (pre ++ post) then
    some (PLift.up (PathFitting.query_after_retirement q file held pre post wires paid.1 paid.2 source))
  else none

private structure Prediction (src : ByteArray) where
  name : ByteArray
  path : Addition.Input src [name] .runpath
  binding : TableReplacement.Plan src
  out : ByteArray
  assigned : out = emit src path.writes
  retained : TableReplacement.readings binding.sites out binding.layout =
    TableReplacement.readings binding.sites src binding.original
  observations : List Nat

set_option maxHeartbeats 600000 in
private def predicted? (src arg : ByteArray) : Option (Prediction src) := do
  let prev ← Addition.agreedPath? src
  let name := SearchPath.append prev arg
  let orig ← Removal.original? src
  let [(tag,idx)] := orig.rows.filter (fun r => r.1 == 15 || r.1 == 29) | none
  let l ← VersionOwners.Runtime.route src
  let b := TableExtent.original l
  let old ← Indirect.spelling (b.bytes src) idx
  guard (old == prev)
  let some ⟨layout,el,roles,er,_⟩ := TableReplacement.acquire? src (fun _ n => n) | none
  let input : TableReplacement.Input src := ⟨layout,el,roles,er,b.len+name.size+1⟩
  let p ← input.prepare? true
  let i ← Addition.input? src [name] .relocated .runpath
  let file := p.fields.materialize src p.length
  let sites := [b.pos+idx,p.fields.target.pos+idx].eraseDups.map (Area.mk · (old.size+1))
  let names ← PathFitting.otherNames? file p.layout (if tag == 29 then .runpath else .rpath) idx
  let physical {v : ByteArray} (o : Removal.Original v) : Option (List Area) := do
    return (← Removal.subscribers? v o.root o.rows sites) ++ (← ((ResolutionNote.carrierAreas v.size).run.run v).toOption)
  let basic := PoolUses.query file.size p.layout
  let full := PoolUses.queryWith p.sites file.size p.layout
  let held := p.layout.frame ++ full.spans file ++ basic.spans file ++ p.layout.refs.map (·.word) ++ names ++
    (← physical orig) ++ (← physical (← Removal.original? file))
  let tailWrites : Writes := [(p.fields.target.pos+b.len,name.push 0)]
  let rowWrites : Writes := [(i.bound.root.named.file.pos,i.raw)]
  let wires : Writes := sites.map (fun a => (a.pos,old))
  let clean := wires.map (fun (pos,old) => (pos,PathFitting.retireBody pos held old))
  let stage ← if eq : i.stage = p.fields.schedule src ++ tailWrites ++ clean then some (PLift.up eq) else none
  if existsWire : ∀ w ∈ wires, w.1+(w.2.size+1) ≤ file.size ∧
      file.extract w.1 (w.1+(w.2.size+1)) = w.2.push 0 then
    let out := emit file (tailWrites ++ clean ++ rowWrites)
    let ⟨basicLaw⟩ ← certificate? basic file held tailWrites rowWrites wires existsWire
    let ⟨fullLaw⟩ ← certificate? full file held tailWrites rowWrites wires existsWire
    if bounded : (tailWrites ++ clean ++ rowWrites).all (fun w => w.1+w.2.size ≤ file.size) then
      have sz : out.size = file.size := (frame file _ bounded).1
      have original := p.auxBefore
      have middle : TableReplacement.readings p.sites file p.layout = some p.aux := by
        rw [← p.fields.view_eq src p.length]; exact p.auxOnExtent
      have retained : TableReplacement.readings p.sites out p.layout =
          TableReplacement.readings p.sites src p.original := by
        rw [original, ← middle]
        simp only [TableReplacement.readings, View.source_size, sz]
        rw [show (PoolUses.query file.size p.layout).run out = _ from basicLaw,
          show (PoolUses.queryWith p.sites file.size p.layout).run out = _ from fullLaw]
      have assigned : out = emit src i.writes := by
        simp only [Addition.Input.writes,stage.down,Header.emit,List.foldl_append,
          out,file,TableExtent.Bounds.materialize,rowWrites]
      return ⟨name,i,p,out,assigned,retained,[b.pos,p.fields.target.pos,(full.spans file).length]⟩
    else none
  else none

def main (args : List String) : IO UInt32 := do
  let [src,arg,dest] := args | return 2
  let some result := predicted? (← IO.FS.readBinFile src) arg.toUTF8 | return 1
  IO.println s!"original pool, binding, auxiliary spans: {result.observations}"
  return (if result.out == (← IO.FS.readBinFile dest) then 0 else 1)
