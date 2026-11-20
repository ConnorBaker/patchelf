import Patchelf.Elf.ClassSoname

open Patchelf.Elf ClassView
namespace Patchelf.Research.StoredSoname

/-- The two source reads which elect a modification, and the encoding of its sole complete row. -/
structure Slot (v : View) (src text : ByteArray) (role : SonameRole) where
  index : Nat
  dest : Nat
  tagged : ByteArray
  row : ByteArray
  found : (StringTable.mk (role.pool.bytes src)).findOffsetOf text = some dest
  last : lastTag? (Array.range role.rows.size) (fun i => role.rows[i]!.1) 14 = some index
  markedTag : let f := v.format
              let pos := role.table.pos+index*f.dynamic.size
              f.put ((⟨pos,f.dynamic.size⟩ : Span).bytes src) f.dynamic 0 .tag 14 = .ok tagged
  markedValue : v.format.put tagged v.format.dynamic 0 .value dest = .ok row

def Slot.word {v src text r} (s : Slot v src text r) : Span × ByteArray :=
  (⟨r.table.pos+s.index*v.format.dynamic.size,v.format.dynamic.size⟩,s.row)

def reads (v : View) (dyn : Section) (roles : List SonameRole) : List Span :=
  [v.ehdr,v.pht,v.sht] ++ roles.map (·.pool) ++
    (v.sections.toList.filter (fun s => s.kind != 8 && s != dyn)).map (·.file) ++
    (v.segments.toList.filter (fun p => p.kind != 1 && p.kind != 2 && p.kind != 0x6474e552)).map (·.file)

structure Plan (v : View) (src text : ByteArray) where
  linked : SonameRole
  runtime : SonameRole
  dynamic : Section
  linking : Slot v src text linked
  running : Slot v src text runtime
  elected : sonameRoles v src = .ok [linked,runtime]
  named : v.section src ".dynamic" = .ok dynamic
  license : StoredNeeded.Licensed src [running.word,linking.word] (reads v dynamic [linked,runtime])

def Plan.words {v src text} (p : Plan v src text) : StoredNeeded.Words :=
  [p.running.word,p.linking.word]

theorem stored {v src text} (p : Plan v src text) :
    storedStringRow v src text 14 = .ok (StoredNeeded.emit src p.words) := by
  unfold storedStringRow storedStringPlan
  simp only [p.elected,p.named,List.forIn_cons,List.forIn_nil,p.running.found,p.linking.found,
    p.running.last,p.linking.last,p.running.markedTag,p.linking.markedTag,
    p.running.markedValue,p.linking.markedValue,need,show ([1,14,15,29].contains (14 : Nat) && (14 != 1 || false)) = true from rfl,Bool.false_eq_true,ite_false,ite_true,
    Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact DynamicRows.write_useful p.license

def qualifySlot (v : View) (src text : ByteArray) (r : SonameRole) :
    Except String (Slot v src text r) := do
  let ⟨dest,found⟩ ← StoredNeeded.stored ((StringTable.mk (r.pool.bytes src)).findOffsetOf text)
  let ⟨index,last⟩ ← StoredNeeded.stored (lastTag? (Array.range r.rows.size) (fun i => r.rows[i]!.1) 14)
  let f := v.format
  let pos := r.table.pos+index*f.dynamic.size
  let raw := (⟨pos,f.dynamic.size⟩ : Span).bytes src
  let ⟨tagged,tag⟩ ← StoredNeeded.marked (f.put raw f.dynamic 0 .tag 14)
  let ⟨row,val⟩ ← StoredNeeded.marked (f.put tagged f.dynamic 0 .value dest)
  return ⟨index,dest,tagged,row,found,last,tag,val⟩

def qualify (v : View) (src text : ByteArray) : Except String (Plan v src text) := do
  let ⟨roles,observed⟩ ← StoredNeeded.marked (sonameRoles v src)
  match roles with
  | [l,r] =>
    let ⟨dyn,named⟩ ← StoredNeeded.marked (v.section src ".dynamic")
    let ls ← qualifySlot v src text l
    let rs ← qualifySlot v src text r
    if h : StoredNeeded.Licensed src [rs.word,ls.word] (reads v dyn [l,r]) then
      return ⟨l,r,dyn,ls,rs,observed,named,h⟩
    else throw "incompatible original SONAME byte claims"
  | _ => throw "expected linking and runtime roles"

end Patchelf.Research.StoredSoname
