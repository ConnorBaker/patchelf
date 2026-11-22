import AcquireWindow
import LinkedOccurrence
open Patchelf Elf ClassView StoredNeeded CLI
namespace SourceWindow.LinkedName

structure Original (src : ByteArray) (tabOrd row : Nat) where
  v : View
  field : Span
  pool : Span
  name : ByteArray
  identified : identify src = .ok v.format
  parsed : view src = .ok v
  elected : layout v tabOrd row = some (field,pool)
  fit : pool.pos+pool.len ≤ src.size
  nz : v.format.read src field.pos field.len ≠ 0
  found : (StringTable.mk (pool.bytes src)).lookup (v.format.read src field.pos field.len) = some name

def Original.uses (o : Original src t r) := o.field ::
  ⟨o.pool.pos+o.v.format.read src o.field.pos o.field.len,o.name.size+1⟩ :: DormantFrame.footprint src o.v.format

private def require (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

def elect (src : ByteArray) (t r : Nat) : Except String (Original src t r) := do
  let ⟨v,parsed⟩ ← marked (view src)
  let ⟨f,id⟩ ← marked (identify src)
  let ⟨fmt⟩ ← require (f=v.format) "different section class"
  let ⟨some (field,pool),h⟩ ← marked (pure (layout v t r) : Except String _) | throw "missing enrolled DYNSYM row"
  let ⟨fit⟩ ← require (pool.pos+pool.len ≤ src.size) "linked DYNSYM name pool outside file"
  let i := v.format.read src field.pos field.len
  let ⟨nz⟩ ← require (i≠0) "unnamed enrolled symbol"
  let ⟨some name,found⟩ ← marked (pure ((StringTable.mk (pool.bytes src)).lookup i) : Except String _) | throw "unreadable enrolled symbol name"
  return ⟨v,field,pool,name,fmt ▸ id,parsed,Except.ok.inj h,fit,nz,Except.ok.inj found⟩

theorem same_source (o : Original src t k) : read t k src = some o.name := by
  simp [read,o.parsed,Except.toOption,o.elected,atIndex,o.nz,guard,o.found]

/-- This impossibility concerns every physical ELF with the enrolled linked name, at any new layout. -/
theorem impossible {key : ByteArray} (o : Original src t k) (inside : FileByte.contains o.name.data key.data = true) :
    ¬∃ out, read t k out = read t k src ∧ FileByte.contains out.data key.data = false := by
  rintro ⟨out,equal,clear⟩
  have h := literal_of_read (equal.trans (same_source o)) ((FileByte.infix_iff _ _).mp inside)
  simp [clear] at h

theorem feasible {src text key : ByteArray} {va base : Nat} {mask : UInt8}
    (o : Original src t k) (r : Backed src va base) (above : va ≥ 31)
    (rolesRead : pathNameSource src = .ok (some roles))
    (plan : MappedPathSet.prepare src roles 29 true text.isEmpty = .ok p)
    (resources : PathIndex.Resources p.format src text p.sites (fun _ => true) picked p.fixed p.reads) :
    let ws := PathIndex.words p.format picked ++ p.fixed
    let file := emit src ws
    let i : Fin file.size := ⟨base+31,by simp [file]; have := r.bounds; omega⟩
    let uses := DormantFrame.footprint src r.v.format ++ programReads r.v ++ [⟨base,31⟩,⟨base+32,31⟩]
    (∃ b, b &&& mask = (src[base+31]'(by have := r.bounds; omega)) &&& mask ∧
      ¬ key.data.toList <:+: (file.set i b).data.toList ∧ Licensed src (cell i b::ws) (uses++o.uses)) →
    ∃ out, proposal src text key va mask = .ok (some out) ∧
      checkFileContext {consumers := observers va mask key} src out = .ok () ∧
      read t k out = read t k src := by
  intro ws file i uses ⟨b,bits,absent,license⟩
  let site : Fin src.size := ⟨base+31,by have := r.bounds; omega⟩
  obtain ⟨chosen,found,rights⟩ := preferred_licensed src key ws (uses++o.uses) site mask
    (baseFromSource resources.2 license) ⟨b,bits,absent,license⟩
  have a := original_observers (key:=key) (mask:=mask) (byte:=chosen) r above rolesRead plan resources found
    ⟨rights.1,fun s hs => rights.2 s (List.mem_append_left _ hs)⟩
  refine ⟨_,a.1,a.2,?_⟩
  rw [← set_emit, same_source o]
  exact read_emit o.identified o.parsed o.elected o.fit o.nz o.found
    ⟨rights.1,fun s hs => rights.2 s (List.mem_append_right _ hs)⟩

end SourceWindow.LinkedName
#print axioms SourceWindow.LinkedName.impossible
#print axioms SourceWindow.LinkedName.feasible
