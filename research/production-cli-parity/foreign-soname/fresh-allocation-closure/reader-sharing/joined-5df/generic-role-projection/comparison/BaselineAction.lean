import SonameProjection
namespace Patchelf.Research.BaselineAction
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Soname (Refs demand qualifyRows section_same program_field backing)

def qualifyLinked (v : View) (src : ByteArray) (ws : Words) (count : Nat → Nat := id) :
    Except String {r // v.dynamicStrings (emit src ws) = .ok r} := do
  let ⟨ns,hns⟩ ← StoredNeeded.stored (v.sections[v.names]?)
  let ⟨dyn,hd⟩ ← marked (v.section src ".dynamic")
  let ⟨pool,hp⟩ ← marked (v.section src ".dynstr")
  let ⟨names⟩ ← demand (Licensed src ws [ns.file]) "changed section names"
  let ⟨poolFrame⟩ ← demand (Licensed src ws [pool.file]) "changed linked pool"
  let ⟨kind⟩ ← demand (dyn.kind ≠ 8) "unbacked dynamic section"
  let ⟨link⟩ ← demand ((dyn.kind == 6 && pool.kind == 3 && v.sections[dyn.link]? == some pool) = true) "invalid linked string table"
  let old ← v.format.rows src dyn.file
  let ⟨rows,hr⟩ ← qualifyRows v.format src ws dyn.file (count old.size)
  let ⟨refs,href⟩ ← marked (refStrings (pool.file.bytes src) rows)
  return ⟨refs,by
    simp [View.dynamicStrings,section_same v src ws ns hns names,hd,hp,kind,link,hr,
      emit_read poolFrame (List.mem_singleton_self _),href,bind,Except.bind,pure,Except.pure]⟩

private abbrev originError := "DYNAMIC runtime mapping differs from its file origin"
private abbrev coordinate := "runtime string-table coordinate"
private abbrev missing := "missing tag"

def qualifyDirect (v : View) (src : ByteArray) (ws : Words)
    (frames : Licensed src ws (MappedElection.support src v)) (count : Nat → Nat := id) :
    Except String {refs // (do
      let r ← v.directStringRole (emit src ws) originError coordinate missing
      refStrings (r.pool.bytes (emit src ws)) r.rows) = .ok refs} := do
  let ⟨i,hi⟩ ← marked (uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC")
  let ⟨ix⟩ ← demand (i < v.segments.size) "invalid program index"
  let p := v.format.field src v.format.program (v.phBase i)
  let ⟨table,ht⟩ ← marked (v.backing src (p .address) (p .fileSize))
  let ⟨pos⟩ ← demand (table.pos = p .offset) "inconsistent dynamic file origin"
  let old ← v.format.rows src table
  let ⟨rows,hr⟩ ← qualifyRows v.format src ws table (count old.size)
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

structure ActionReadback (v : View) (src : ByteArray) (ws : Words) (action : Refs → Refs) where
  before : List Refs
  source : v.stringRoles src = .ok before
  targetView : view (emit src ws) = .ok v
  target : v.stringRoles (emit src ws) = .ok (before.map action)
  direct : v.i386Pages (emit src ws) = none

def qualifyAction (v : View) (src : ByteArray) (ws : Words) (action : Refs → Refs)
    (count : Nat → Nat) (original : view src = .ok v) : Except String (ActionReadback v src ws action) := do
  let ⟨f,hf⟩ ← marked (identify src)
  let ⟨fmt⟩ ← demand (f.wide = v.format.wide ∧ f.msb = v.format.msb) "inconsistent selected format"
  have eq : f = v.format := by cases f; cases h : v.format; simp_all
  let ⟨direct⟩ ← demand ((v.i386Pages src).isNone = true) "mapped program roles"
  let ⟨frames⟩ ← demand (Licensed src ws (MappedElection.support src v)) "changed selector read"
  let ⟨before,hb⟩ ← marked (v.stringRoles src)
  let ⟨linked,hl⟩ ← qualifyLinked v src ws count
  let ⟨runtime,hr⟩ ← qualifyDirect v src ws frames count
  let ⟨effect⟩ ← demand ([linked,runtime] = before.map action) "source projection changes an elected name"
  have geometry := MappedElection.selectors src ws v (eq ▸ hf) original frames
  have pages : v.i386Pages (emit src ws) = none := geometry.2.1.trans (Option.isNone_iff_eq_none.mp direct)
  return ⟨before,hb,geometry.1,by
    rw [← effect]
    have run : runtimeStrings v (emit src ws) = .ok runtime := by
      simpa only [runtimeStrings,pages] using hr
    simp only [View.stringRoles,hl,pages,run,bind,Except.bind,pure,Except.pure],pages⟩

abbrev RoleReadback (v : View) (src : ByteArray) (ws : Words) (text : ByteArray) :=
  ActionReadback v src ws (sonameRequest · text)

def qualifyRoles (v : View) (src : ByteArray) (ws : Words) (text : ByteArray)
    (original : view src = .ok v) : Except String (RoleReadback v src ws text) :=
  qualifyAction v src ws (sonameRequest · text) id original

end Patchelf.Research.BaselineAction
