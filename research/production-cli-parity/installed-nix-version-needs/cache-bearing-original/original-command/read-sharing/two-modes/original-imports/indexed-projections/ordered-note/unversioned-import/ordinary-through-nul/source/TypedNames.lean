import RefLaw
import RowFrame
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Projection Patchelf.Research Soname
namespace OrdinaryFitting.SourceClass.Names

def linkedNames (v : View) (src text : ByteArray) (ws : Words) (valid : Licensed src ws []) (pos tag : Nat)
    (plain : StringTable.findNullFrom text 0 0=none) :
    Except String {xs // v.dynamicStrings src=.ok xs ∧ v.dynamicStrings (emit src ws)=.ok (xs.map (change tag text))} := do
  let ⟨ns,hns⟩ ← StoredNeeded.stored (v.sections[v.names]?)
  let ⟨dyn,hd⟩ ← marked (v.section src ".dynamic")
  let ⟨pool,hp⟩ ← marked (v.section src ".dynstr")
  let ⟨names⟩ ← demand (Licensed src ws [ns.file]) "changed section names"
  let ⟨table⟩ ← demand (Licensed src ws [dyn.file]) "changed linked DYNAMIC words"
  let ⟨kind⟩ ← demand (dyn.kind ≠ 8) "unbacked dynamic section"
  let ⟨link⟩ ← demand ((dyn.kind == 6 && pool.kind == 3 && v.sections[dyn.link]? == some pool) = true) "invalid linked string table"
  let ⟨rows,rd⟩ ← marked (v.format.rows src dyn.file)
  let ⟨xs,old,new⟩ ← refs src text ws pool.file pos tag plain rows
  return ⟨xs,by simp [View.dynamicStrings,hd,hp,kind,link,rd,old,bind,Except.bind,pure,Except.pure],
    by simp [View.dynamicStrings,section_same v src ws ns hns names,hd,hp,kind,link,
      sameRows v.format dyn.file table,rd,window_eq valid pool.file,new,bind,Except.bind,pure,Except.pure]⟩

def directNames (v : View) (src text : ByteArray) (ws : Words) (frames : Licensed src ws (MappedElection.support src v))
    (valid : Licensed src ws []) (pathPos tag : Nat) (plain : StringTable.findNullFrom text 0 0=none) :
    Except String {xs // runtimeStrings v src=.ok xs ∧ runtimeStrings v (emit src ws)=.ok (xs.map (change tag text))} := do
  let ⟨i,hi⟩ ← marked (uniqueIndex v.segments (·.kind == 2) "runtime DYNAMIC")
  let ⟨ix⟩ ← demand (i < v.segments.size) "invalid program index"
  let p := v.format.field src v.format.program (v.phBase i)
  let ⟨table,ht⟩ ← marked (v.backing src (p .address) (p .fileSize))
  let ⟨pos⟩ ← demand (table.pos = p .offset) "inconsistent dynamic file origin"
  let ⟨clear⟩ ← demand (Licensed src ws [table]) "changed runtime DYNAMIC words"
  let ⟨rows,rd⟩ ← marked (v.format.rows src table)
  let ⟨address,ha⟩ ← marked (dynamicValue rows 5 coordinate missing)
  let ⟨size,hs⟩ ← marked (dynamicValue rows 10 coordinate missing)
  let ⟨pool,hp⟩ ← marked (v.backing src address size)
  let ⟨wide⟩ ← demand (v.format.wide=true) "requires direct ELF64 role"
  let ⟨xs,old,new⟩ ← refs src text ws pool pathPos tag plain rows
  have he : v.format.field (emit src ws) v.format.program (v.phBase i) = p := program_field v src ws frames i ix
  have pg (b : ByteArray) : v.i386Pages b = none := by simp [View.i386Pages,View.linuxI386,wide,guard]
  return ⟨xs,by dsimp only [p] at ht pos; simp [runtimeStrings,pg,View.directStringRole,hi,ht,pos,need,rd,ha,hs,hp,old,
      bind,Except.bind,pure,Except.pure],
    by simp [runtimeStrings,pg,View.directStringRole,hi,he,backing v src ws frames,ht,pos,need,
      sameRows v.format table clear,rd,ha,hs,hp,window_eq valid pool,new,bind,Except.bind,pure,Except.pure]⟩
end OrdinaryFitting.SourceClass.Names
