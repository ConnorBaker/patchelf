import Choice
open Patchelf Elf ClassView StoredNeeded PoolAppend PoolIndex
namespace EarlierRoot

def fieldAt (src : ByteArray) (ws : Words) (f : Format) (s : Schema) (base : Nat) (k : Slot) :=
  (sparseInput src ws).scalar f (s.locate k base)

theorem fieldAt_ok : fieldAt src ws f schema base k = f.field (emit src ws) schema base k := by
  unfold fieldAt;rw [sparse_eq];rfl

theorem field_fn (src : ByteArray) (ws : Words) (f : Format) (schema : Schema) :
    fieldAt src ws f schema = f.field (emit src ws) schema := by funext b k; exact fieldAt_ok

def header : List Span := [⟨0,16⟩] ++ DormantFrame.formats.flatMap fun f =>
  DormantFrame.slots.map (f.header.locate · 0)

theorem header_mem (f : Format) (k : Slot) : f.header.locate k 0 ∈ header := by
  have hf : f ∈ DormantFrame.formats := by rcases f with ⟨w,m⟩; cases w <;> cases m <;> simp [DormantFrame.formats]
  have hk : k ∈ DormantFrame.slots := by cases k <;> simp [DormantFrame.slots]
  apply List.mem_append_right;exact List.mem_flatMap.mpr ⟨f,hf,List.mem_map.mpr ⟨k,hk,rfl⟩⟩

def projected (src : ByteArray) (ws : Words) :=
  viewTables src src.size (fun f => fieldAt src ws f f.program) (fun f => fieldAt src ws f f.sectionTable)

theorem project_ok (h : Licensed src ws header) : projected src ws=view (emit src ws) := by
  unfold projected view
  simp only [field_fn,emit_size]
  symm
  apply DormantFrame.tables_header_congr
  · rw [←DormantFrame.identify_prefix (emit src ws),←DormantFrame.identify_prefix src]
    exact congrArg identify (emit_read h (List.mem_append_left _ List.mem_cons_self))
  · exact emit_size
  · exact fun f k => DormantFrame.read_licensed _ _ _ h _ (header_mem f k) f

def worlds (v : View) (src : ByteArray) (ws : Words) :=
  activeWorlds v (fun i => fieldAt src ws v.format v.format.program (v.phBase i)) .both

def routingFields (v : View) (ph : Nat → Slot → Nat) := do
  let loads := (List.range v.segments.size).filter fun i => ph i .kind == 1
  let worlds ← activeWorlds v ph .both
  return (loads.map (fun i => (i,ph i .flags)),worlds.map fun (w : Nat × List (List LoadPages × Nat)) =>
    (w.1,w.2.map fun (q : List LoadPages × Nat) => (q.2,q.1.map fun (l : LoadPages) => (l.fileVA,l.fileBase,l.zeroVA,l.readable,l.hasFile))))

def projectedRouting (src : ByteArray) (ws : Words) := do
  let v ← projected src ws
  routingFields v (fun i => fieldAt src ws v.format v.format.program (v.phBase i))

theorem routing_ok (h : Licensed src ws header) : projectedRouting src ws=BootstrapPrefix.routing (emit src ws) := by
  simp only [projectedRouting,project_ok h,field_fn,routingFields,BootstrapPrefix.routing]
end EarlierRoot
