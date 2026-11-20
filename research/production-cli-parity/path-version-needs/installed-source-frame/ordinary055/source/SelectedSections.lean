import RoleEvidence
import RoleWalk

namespace Patchelf.Elf.ClassView.RuntimePathStop
open StoredNeeded Patchelf.Research.Soname Patchelf.Research.PathPublication NameWalk

structure FixedPair (v : View) (src dst : ByteArray) where
  worlds : List World
  source : Fixed v v.format src worlds
  output : Fixed v v.format dst worlds

def fixedPair (v : View) (src : ByteArray) (ws : Words)
    (oldView : view src = .ok v) (newView : view (emit src ws) = .ok v) :
    Except String (FixedPair v src (emit src ws)) := do
  let f := v.format
  let dst := emit src ws
  let ⟨fmt,ident⟩ ← marked (identify (src.extract 0 16))
  let ⟨sameF⟩ ← demand (fmt.wide = f.wide ∧ fmt.msb = f.msb) "inconsistent ELF format"
  have fmtEq : fmt = f := by cases fmt; cases ef : f; simp_all
  let ⟨active⟩ ← demand (NameWalk.active f src = false) "inactive name reader"
  let hdr : Span := ⟨0,f.header.size⟩
  let identSpan : Span := ⟨0,16⟩
  let ⟨headers⟩ ← demand (Licensed src ws [identSpan,hdr]) "changed ELF header"
  let ⟨programs⟩ ← demand (Licensed src ws [programRowsArea v v.pht.pos]) "changed program table"
  let ⟨worlds,readWorlds⟩ ← marked (phtWorlds v (fun i => f.field src f.program (v.phBase i)) .both)
  have idKept := emit_read headers (s := identSpan) (by simp)
  have headKept := emit_read headers (s := hdr) (by simp)
  have fit := (headers.2 hdr (by simp)).1
  have atField (k : Slot) : f.field dst f.header 0 k = f.field src f.header 0 k := by
    rw [← f.field_bytes src _ 0 fit k,← f.field_bytes dst _ 0 (by simpa only [hdr,dst,emit_size] using fit) k]
    exact congrArg (fun a => f.field a f.header 0 k) headKept
  have sizeEq : dst.size = src.size := emit_size ..
  have activeOut : NameWalk.active f dst = false := by
    unfold NameWalk.active
    rw [sizeEq,atField,atField]; exact active
  have ff := ident.trans (congrArg Except.ok fmtEq)
  return ⟨worlds,⟨ff,active,oldView,readWorlds⟩,
    ⟨by
      have idWin : dst.extract 0 16 = src.extract 0 16 := idKept
      rw [idWin]; exact ff,
     activeOut,
     newView,(nameWorlds_same programs).trans readWorlds⟩⟩

local instance : LawfulBEq ByteArray where
  rfl := by intro a; change (a.data == a.data) = true; exact BEq.rfl
  eq_of_beq := by
    intro a b h
    change (a.data == b.data) = true at h
    cases a with | mk a => cases b with | mk b => exact congrArg ByteArray.mk (eq_of_beq h)

def LinkText (L R : Rs → PathStrings → α) (f : Format) (a b : ByteArray) (s p : Section) : Prop :=
  ∀ i j u t, f.rows a ⟨s.file.pos,s.file.len/f.dynamic.size*f.dynamic.size⟩ = .ok i →
    f.rows b ⟨s.file.pos,s.file.len/f.dynamic.size*f.dynamic.size⟩ = .ok j →
    pathRoleStrings (p.file.bytes a) i = .ok u → pathRoleStrings (p.file.bytes b) j = .ok t →
    L i u = R j t

structure SectionsText (L R : Rs → PathStrings → α) (v : View) (a b : ByteArray) : Prop extends SectionsKeep v v.format a b where
  text : ∀ s ∈ v.sections, s.kind = 6 → ∀ p, v.sections[s.link]? = some p → LinkText L R v.format a b s p

def qualifySectionsText {α : Type} [DecidableEq α] (L R : Rs → PathStrings → α) (n : Nat)
    (v : View) (src : ByteArray) (ws : Words) (judge : RoleJudge L R := compareRole L R) :
    Except String (PLift (SectionsText L R v src (emit src ws))) := do
  let f := v.format
  let dst := emit src ws
  let P (s : Section) := (s.kind == 11 || s.kind == 6) = true →
    ∃ p, v.sections[s.link]? = some p ∧
      (s.file.within src.size && p.file.within src.size) = true ∧
      (s.file.within dst.size && p.file.within dst.size) = true ∧
      (if s.kind == 11 then
         Both Eq (StoredRunpath.names f (s.file.bytes src) (p.file.bytes src))
           (StoredRunpath.names f (s.file.bytes dst) (p.file.bytes dst))
       else linkedOk f src s p ∧ linkedOk f dst s p ∧ LinkText L R f src dst s p)
  let ⟨all⟩ ← collect (P := P) (fun s => do
    if live : (s.kind == 11 || s.kind == 6) = true then
      match hp : v.sections[s.link]? with
      | none => throw "missing linked pool"
      | some p =>
        let ⟨fit⟩ ← demand ((s.file.within src.size && p.file.within src.size) = true) "section or pool out of bounds"
        have outFit : (s.file.within dst.size && p.file.within dst.size) = true := by simpa only [dst,emit_size] using fit
        if sym : s.kind == 11 then
          let ⟨names,seen⟩ ← marked (StoredRunpath.names f (s.file.bytes src) (p.file.bytes src))
          let ⟨same⟩ ← sourceNames f src ws s.file p.file
          return ⟨fun _ => ⟨p,hp,fit,outFit,by simp only [sym,if_true]; exact ⟨names,names,seen,same.trans seen,rfl⟩⟩⟩
        else
          let area : Span := ⟨s.file.pos,s.file.len/f.dynamic.size*f.dynamic.size⟩
          let ⟨rows,seen⟩ ← marked (f.rows src area)
          let ⟨before,originalRefs⟩ ← marked (pathRoleStrings (p.file.bytes src) rows)
          let ⟨next,found⟩ ← qualifyFields f src ws area n
          let ⟨pool,emitted⟩ ← originalSpan src ws p.file
          let ⟨after,predictedRefs⟩ ← marked (pathRoleStrings pool next)
          let ⟨agrees⟩ ← judge (fun i => pure (f.dynamic.locate .value (s.file.pos+i*f.dynamic.size))) (p.file.bytes src) pool rows next before after originalRefs predictedRefs
          return ⟨fun _ => ⟨p,hp,fit,outFit,by
            simp only [sym]
            have fresh : pathRoleStrings (p.file.bytes dst) next = .ok after := emitted ▸ predictedRefs
            refine ⟨⟨rows,before,seen,originalRefs⟩,⟨next,after,found,fresh⟩,?_⟩
            intro i j u t hi hj hu ht
            cases Except.ok.inj (seen.symm.trans hi)
            cases Except.ok.inj (found.symm.trans hj)
            cases Except.ok.inj (originalRefs.symm.trans hu)
            cases Except.ok.inj (fresh.symm.trans ht)
            exact agrees⟩⟩
    else return ⟨fun h => False.elim (live h)⟩) v.sections.toList
  return ⟨by
    constructor
    · constructor
      intro s h live
      obtain ⟨p,hp,fit,fitDst,record⟩ := all s (by simpa using h) live
      refine ⟨p,hp,fit,fitDst,?_⟩
      split <;> rename_i sym
      · simpa only [sym,if_true] using record
      · simp only [sym] at record
        exact ⟨record.1,record.2.1⟩
    · intro s h dyn p hp
      obtain ⟨p',hp',_,_,record⟩ := all s (by simpa using h) (by simp [dyn])
      have same := Option.some.inj (hp.symm.trans hp')
      subst p'
      simp [dyn] at record
      exact record.2.2⟩

end Patchelf.Elf.ClassView.RuntimePathStop
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.fixedPair
#print axioms Patchelf.Elf.ClassView.RuntimePathStop.qualifySectionsText
