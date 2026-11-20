import CrossWorlds
import LinkedAcquisition
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk
open Patchelf.Research Soname
namespace CacheRoles

def liveSection (s : ClassView.Section) := s.kind == 11 || s.kind == 6

def crossLinkedStep (src : ByteArray) (ws : Words) (v u : View) (s t : ClassView.Section)
    (state : LinkedState) (format : u.format = v.format) (live : liveSection s = true) :
    Except String {next : LinkedState //
      linkedStep v src s state = .ok (.yield next) ∧
      linkedStep u (emit src ws) t state = .ok (.yield next)} := do
  let ⟨pool,hp⟩ ← stored (v.sections[s.link]?)
  let ⟨other,hq⟩ ← stored (u.sections[t.link]?)
  let ⟨geometry⟩ ← demand (t.kind = s.kind ∧ t.file = s.file ∧ other.file = pool.file)
    "elected linked binding differs"
  let ⟨fit⟩ ← demand ((s.file.within src.size && pool.file.within src.size) = true) "linked bytes outside source"
  have sourceLive : (s.kind == 11 || s.kind == 6) = true := live
  have targetLive : (t.kind == 11 || t.kind == 6) = true := by simpa only [liveSection,geometry.1] using live
  have targetFit : (t.file.within (emit src ws).size && other.file.within (emit src ws).size) = true := by
    simpa only [geometry.2.1,geometry.2.2,emit_size] using fit
  if symbol : (s.kind == 11) = true then
    let ⟨names,got⟩ ← marked (StoredRunpath.names v.format (s.file.bytes src) (pool.file.bytes src))
    let ⟨same⟩ ← sourceNames v.format src ws s.file pool.file
    return ⟨⟨state.fst,state.snd.push names⟩,by
      unfold linkedStep PathNameSource.linkedStep
      rw [if_pos sourceLive]
      simp only [hp,fit,need,↓reduceIte,bind,Except.bind,pure,Except.pure]
      rw [if_pos symbol,got],by
      unfold linkedStep PathNameSource.linkedStep
      rw [if_pos targetLive]
      simp only [hq,targetFit,need,↓reduceIte,bind,Except.bind,pure,Except.pure]
      rw [geometry.1,if_pos symbol,format,geometry.2.1,geometry.2.2,same,got]⟩
  else
    let area : Span := ⟨s.file.pos,s.file.len/v.format.dynamic.size*v.format.dynamic.size⟩
    let ⟨rows,got⟩ ← marked (v.format.rows src area)
    let ⟨same⟩ ← rowsSource src ws v.format area
    let ⟨fixed⟩ ← demand (Licensed src ws [pool.file]) "changed linked pool bytes"
    let ⟨refs,strings⟩ ← marked (pathRoleStrings (pool.file.bytes src) rows)
    let role : PathNameRole := ⟨s.file,0,[],rows,pool.file.bytes src,#[],refs,#[]⟩
    have poolSame := emit_read fixed (show pool.file ∈ [pool.file] by simp)
    return ⟨⟨state.fst.push role,state.snd⟩,by
      unfold linkedStep PathNameSource.linkedStep
      rw [if_pos sourceLive]
      simp only [hp,fit,need,↓reduceIte,bind,Except.bind,pure,Except.pure]
      rw [if_neg symbol]
      change _ = _
      rw [show (⟨s.file.pos,s.file.len/v.format.dynamic.size*v.format.dynamic.size⟩ : Span) = area from rfl,got]
      simp only [strings]
      rfl,by
      unfold linkedStep PathNameSource.linkedStep
      rw [if_pos targetLive]
      simp only [hq,targetFit,need,↓reduceIte,bind,Except.bind,pure,Except.pure]
      rw [geometry.1,if_neg symbol,format,geometry.2.1,geometry.2.2]
      rw [show (⟨s.file.pos,s.file.len/v.format.dynamic.size*v.format.dynamic.size⟩ : Span) = area from rfl,←same true,got]
      simp only [poolSame,strings]
      rfl⟩
end CacheRoles
#print axioms CacheRoles.crossLinkedStep
