import ProjectedClass
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Projection Patchelf.Research Soname
namespace OrdinaryFitting.SourceClass
def linked (v : View) (src : ByteArray) (ws : Words) (valid : Licensed src ws []) :
    Except String {r // v.dynamicStrings (emit src ws) = .ok r} := do
  let ⟨ns,hns⟩ ← StoredNeeded.stored (v.sections[v.names]?)
  let ⟨dyn,hd⟩ ← marked (v.section src ".dynamic")
  let ⟨pool,hp⟩ ← marked (v.section src ".dynstr")
  let ⟨names⟩ ← demand (Licensed src ws [ns.file]) "changed section names"
  let ⟨kind⟩ ← demand (dyn.kind ≠ 8) "unbacked dynamic section"
  let ⟨link⟩ ← demand ((dyn.kind == 6 && pool.kind == 3 && v.sections[dyn.link]? == some pool) = true) "invalid linked string table"
  let old ← v.format.rows src dyn.file
  let ⟨rows,hr⟩ ← qualifyRows v.format src ws dyn.file old.size
  let ⟨refs,href⟩ ← marked (refStrings (window src ws pool.file) rows)
  return ⟨refs,by
    simp [View.dynamicStrings,section_same v src ws ns hns names,hd,hp,kind,link,hr,
      window_eq valid pool.file,href,bind,Except.bind,pure,Except.pure]⟩

def direct (v : View) (src : ByteArray) (ws : Words)
    (frames : Licensed src ws (MappedElection.support src v)) (valid : Licensed src ws []) :
    Except String {xs // runtimeStrings v (emit src ws) = .ok xs} := do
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
  let ⟨wide⟩ ← demand (v.format.wide=true) "requires direct ELF64 role"
  let ⟨refs,rd⟩ ← marked (refStrings (window src ws pool) rows)
  have he : v.format.field (emit src ws) v.format.program (v.phBase i) = p := program_field v src ws frames i ix
  have pg : v.i386Pages (emit src ws)=none := by simp [View.i386Pages,View.linuxI386,wide,guard]
  return ⟨refs,by
    simp [runtimeStrings,pg,View.directStringRole,hi,he,backing v src ws frames,ht,pos,need,hr,
      ha,hs,hp,window_eq valid pool,rd,bind,Except.bind,pure,Except.pure]⟩
end OrdinaryFitting.SourceClass
#print axioms OrdinaryFitting.SourceClass.direct
