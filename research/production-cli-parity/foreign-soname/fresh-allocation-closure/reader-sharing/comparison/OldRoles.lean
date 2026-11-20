import SonameProjection
namespace Patchelf.Research.Soname.Old
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
def qualifyDirect (v : View) (src : ByteArray) (ws : Words)
    (frames : Licensed src ws (MappedElection.support src v)) :
    Except String {refs // (do
      let r ← v.directStringRole (emit src ws) originError coordinate missing
      refStrings (r.pool.bytes (emit src ws)) r.rows) = .ok refs} := do
  let ⟨i,hi⟩ ← marked (uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC")
  let ⟨ix⟩ ← demand (i < v.segments.size) "invalid program index"
  let p := v.format.field src v.format.program (v.phBase i)
  let ⟨table,ht⟩ ← marked (v.backing src (p .address) (p .fileSize))
  let ⟨pos⟩ ← demand (table.pos = p .offset) "inconsistent dynamic file origin"
  let old ← v.format.rows src table
  let ⟨rows,hr⟩ ← qualifyRows v.format src ws table old.size
  let ⟨address,ha⟩ ← marked (dynamicValue rows 5 coordinate missing)
  let ⟨size,hs⟩ ← marked (dynamicValue rows 10 coordinate missing)
  let ⟨pool,hp⟩ ← marked (v.backing src address size)
  let ⟨keep⟩ ← demand (Licensed src ws [pool]) "changed runtime pool"
  let ⟨refs,href⟩ ← marked (refStrings (pool.bytes src) rows)
  return ⟨refs,by
    have he := program_field v src ws frames i ix
    change v.format.field (emit src ws) v.format.program (v.phBase i) = p at he
    simp [View.directStringRole,hi,he,backing v src ws frames,ht,pos,need,hr,ha,hs,hp,
      emit_read keep (List.mem_singleton_self _),href,bind,Except.bind,pure,Except.pure]⟩

structure RoleReadback (v : View) (src : ByteArray) (ws : Words) (text : ByteArray) where
  before : List Refs
  source : v.stringRoles src = .ok before
  targetView : view (emit src ws) = .ok v
  target : v.stringRoles (emit src ws) = .ok (before.map (sonameRequest · text))

def qualifyRoles (v : View) (src : ByteArray) (ws : Words) (text : ByteArray)
    (original : view src = .ok v) : Except String (RoleReadback v src ws text) := do
  let ⟨f,hf⟩ ← marked (identify src)
  let ⟨fmt⟩ ← demand (f.wide = v.format.wide ∧ f.msb = v.format.msb) "inconsistent selected format"
  have eq : f = v.format := by cases f; cases h : v.format; simp_all
  let ⟨direct⟩ ← demand ((v.i386Pages src).isNone = true) "mapped program roles"
  let ⟨frames⟩ ← demand (Licensed src ws (MappedElection.support src v)) "changed selector read"
  let ⟨before,hb⟩ ← marked (v.stringRoles src)
  let ⟨linked,hl⟩ ← qualifyLinked v src ws
  let ⟨runtime,hr⟩ ← qualifyDirect v src ws frames
  let ⟨effect⟩ ← demand ([linked,runtime] = before.map (sonameRequest · text)) "source projection changes an elected name"
  have geometry := MappedElection.selectors src ws v (eq ▸ hf) original frames
  have pages : v.i386Pages (emit src ws) = none := geometry.2.1.trans (Option.isNone_iff_eq_none.mp direct)
  return ⟨before,hb,geometry.1,by
    rw [← effect]
    have run : runtimeStrings v (emit src ws) = .ok runtime := by
      simpa only [runtimeStrings,pages] using hr
    simp only [View.stringRoles,hl,pages,run,bind,Except.bind,pure,Except.pure]⟩

end Patchelf.Research.Soname.Old
