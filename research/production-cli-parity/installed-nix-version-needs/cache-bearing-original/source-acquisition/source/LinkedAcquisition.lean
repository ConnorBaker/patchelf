import SourceLoop
import SelectedSections
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk
open Patchelf.Research Soname PathPublication
namespace CacheRoles
abbrev LinkedState := MProd (Array PathNameRole) DeclaredSymbolNames

def linkedStep (v : View) (bs : ByteArray) (sec : ClassView.Section) (r : LinkedState) :
    Except String (ForInStep LinkedState) := do
  if sec.kind == 11 || sec.kind == 6 then
    let some pool := v.sections[sec.link]? | throw "missing linked string table"
    need (sec.file.within bs.size && pool.file.within bs.size) "name source outside file"
    let bytes := pool.file.bytes bs
    if sec.kind == 11 then
      return .yield ⟨r.fst,r.snd.push (← StoredRunpath.names v.format (sec.file.bytes bs) bytes)⟩
    else
      let rows ← v.format.rows bs ⟨sec.file.pos,sec.file.len/v.format.dynamic.size*v.format.dynamic.size⟩
      return .yield ⟨r.fst.push ⟨sec.file,0,[],rows,bytes,#[],← pathRoleStrings bytes rows,#[]⟩,r.snd⟩
  return .yield r

def acquireLinkedStep (src : ByteArray) (ws : Words) (v : View) (sec : ClassView.Section) (r : LinkedState) :
    Except String {next // linkedStep v (emit src ws) sec r = .ok (.yield next)} := do
  if live : (sec.kind == 11 || sec.kind == 6) = true then
    match hpool : v.sections[sec.link]? with
    | none => throw "missing linked string table"
    | some pool =>
      let ⟨fits⟩ ← demand ((sec.file.within src.size && pool.file.within src.size) = true) "name source outside file"
      have freshFit : (sec.file.within (emit src ws).size && pool.file.within (emit src ws).size) = true := by simpa only [emit_size] using fits
      if sym : (sec.kind == 11) = true then
        let ⟨names,old⟩ ← marked (StoredRunpath.names v.format (sec.file.bytes src) (pool.file.bytes src))
        let ⟨keep⟩ ← sourceNames v.format src ws sec.file pool.file
        let fresh := keep.trans old
        return ⟨⟨r.fst,r.snd.push names⟩,by
          unfold linkedStep
          rw [if_pos live]
          simp only [hpool,freshFit,need,↓reduceIte,bind,Except.bind,pure,Except.pure]
          rw [if_pos sym,fresh]⟩
      else
        let area : Span := ⟨sec.file.pos,sec.file.len/v.format.dynamic.size*v.format.dynamic.size⟩
        let ⟨old,_⟩ ← marked (v.format.rows src area)
        let ⟨rows,seen⟩ ← qualifyFields v.format src ws area old.size
        let ⟨bytes,kept⟩ ← originalSpan src ws pool.file
        let ⟨refs,strings⟩ ← marked (pathRoleStrings bytes rows)
        return ⟨⟨r.fst.push ⟨sec.file,0,[],rows,bytes,#[],refs,#[]⟩,r.snd⟩,by
          unfold linkedStep
          rw [if_pos live]
          simp only [hpool,freshFit,need,↓reduceIte,bind,Except.bind,pure,Except.pure]
          rw [if_neg sym]
          change _ = _
          rw [show (⟨sec.file.pos,sec.file.len/v.format.dynamic.size*v.format.dynamic.size⟩ : Span) = area from rfl,seen]
          simp only [kept,strings]⟩
  else return ⟨r,by unfold linkedStep; rw [if_neg live]; rfl⟩

def acquireLinked (src : ByteArray) (ws : Words) (v : View) :
    Except String {state // forIn v.sections (⟨#[],#[]⟩ : LinkedState)
      (linkedStep v (emit src ws)) = .ok state} := do
  let ⟨state,seen⟩ ← sourceLoop (linkedStep v (emit src ws)) (acquireLinkedStep src ws v) v.sections.toList ⟨#[],#[]⟩
  return ⟨state,by simpa only [Array.forIn_toList] using seen⟩
end CacheRoles
#print axioms CacheRoles.acquireLinked
