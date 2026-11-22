import CleanBacking
import ImageTyped
import CleanCase
open Patchelf Elf ClassView MappedPathSet PoolSource I386Image
namespace ImageValidation
open CleanValidity
attribute [local irreducible] validateImageSections parseImage CleanTyped.image CleanTyped.rows
local instance : DecidableEq StringTable := fun ⟨x⟩ ⟨y⟩ => decidable_of_iff (x=y) (by simp)

private theorem names (src dst : ElfFile) (n : dst.sections.size=src.sections.size)
    (table : dst.shstrtab=src.shstrtab)
    (ids : ∀ i : Fin dst.sections.size, dst.sections[i.val].name = (src.sections[i.val]'(n ▸ i.isLt)).name)
    (nm : ByteArray) : dst.findIdxByName nm=src.findIdxByName nm := by
  unfold ElfFile.findIdxByName
  rw [table]
  cases src.shstrtab with
  | none => rfl
  | some st =>
    apply ElfFile.firstIdxWhereIn_congr _ _ _ n
    intro i hi _
    simp only [ids ⟨i,hi⟩]

private theorem mapSame (xs : List α) (f g : α → Except ε β)
    (same : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  simpa using List.mapM_subtype (l := xs.attach) (f := fun x => f x.val) (g := g) same

private theorem readAreas (a b : ByteArray) (f : Format) (xs : List RuntimeNoteArea)
    (keep : ∀ x ∈ xs, x.area.bytes a=x.area.bytes b) :
    RuntimeNoteArea.readAll f a xs = RuntimeNoteArea.readAll f b xs := by
  unfold RuntimeNoteArea.readAll
  rw [mapSame xs (fun x => cacheNotesIn f x (x.area.bytes a))
    (fun x => cacheNotesIn f x (x.area.bytes b)) (fun x hx => congrArg (cacheNotesIn f x) (keep x hx))]

def closed (certify : (e : ElfFile) → E (PLift e.IsValid)) (r : Moved.Image src) : E (PLift (OrdinaryImage.finalValidation r.clean = .ok r.clean)) := do
  let ⟨old,_⟩ ← getRead ((parse src).mapError reprStr)
  let n := r.file.size
  let header := r.file.window ⟨0,64⟩
  let hdrBytes := header ++ zeroBytes (n-header.size)
  let ⟨width⟩ ← demand (header.size=64 ∧ 64≤n) "short ELF header"
  have length : hdrBytes.size=n := by simp only [hdrBytes,ByteArray.size_append,zeroBytes_size];omega
  have keep : r.file.window ⟨0,64⟩=hdrBytes.extract 0 64 := by
    exact (ByteArray.extract_append_eq_left width.1.symm).symm
  match head : Parse.parseHeader hdrBytes with
  | .error _ => throw "source header"
  | .ok h =>
    let ⟨fit⟩ ← demand (CleanTyped.Fits r.file.size h) "source program or section table extent"
    let e := CleanTyped.image r.file h
    let sh := CleanTyped.rows r.file h
    let ⟨n⟩ ← demand (e.sections.size=old.elf.sections.size) "section count changed"
    let ⟨st⟩ ← demand (e.shstrtab=old.elf.shstrtab) "section name pool changed"
    let ⟨ids⟩ ← demand (∀ i : Fin e.sections.size, e.sections[i.val].name = (old.elf.sections[i.val]'(n ▸ i.isLt)).name) "section name index changed"
    let ⟨absent⟩ ← demand (old.elf.findIdxByName ResolutionCache.sectionName.toUTF8=none) "original named cache"
    let m := r.model r.before.view.format
    let ⟨frame⟩ ← m.enroll
    let ⟨areas,areasEq⟩ ← getRead (runtimeNoteAreas m.v r.file.size (fun i => r.file.field m.v.format m.v.format.program (m.v.phBase i)) .both)
    let ⟨unchanged⟩ ← demand (∀ a ∈ areas, r.file.window a.area = a.area.bytes src) "mapped NOTE bytes changed"
    let ⟨notes,read⟩ ← getRead (RuntimeNoteArea.readAll m.v.format src areas)
    let ⟨empty⟩ ← demand (notes.isEmpty=true) "mapped Nix cache record"
    have noNotes := read.trans (congrArg Except.ok (List.isEmpty_iff.mp empty))
    let ⟨valid⟩ ← certify e
    let ⟨backed⟩ ← demand (sh.any (fun s => s.type != Layout.ShType.SHT_NULL && s.type != Layout.ShType.SHT_NOBITS && s.size.val != 0 && r.file.size < s.offset.val+s.size.val) = false) "planned file-backed section extent"
    let ⟨dis⟩ ← demand (declaredSectionsDisjoint sh) "planned section overlap"
    let ⟨tab⟩ ← demand (declaredTableDisjoint h sh) "planned section/table overlap"
    let ⟨cover⟩ ← demand e.sectionFileInSomePtLoad "projected allocated section outside LOAD"
    let ⟨ip⟩ ← demand e.ptInterpAgreement "planned PT_INTERP"
    let ⟨dyn⟩ ← demand e.ptDynamicAgreement "planned PT_DYNAMIC"
    let ⟨cong⟩ ← demand e.segmentCongruence "planned LOAD congruence"
    have geom : validateElfFileWithSupport e (true,true) = Except.ok () := by
      simp [validateElfFileWithSupport,validateLayoutWithSupport,valid,ip,dyn,cong,covered e cover]
    return ⟨by
      have size : r.clean.size=r.file.size := by rw [r.fileActual];rfl
      obtain ⟨im,rows⟩ := ImageTyped.interpreted r h head fit (size.trans length.symm) keep
      change Decode.decodeShdrs r.clean h.shoff.val h.shnum.toNat = sh at rows
      change parseImage r.clean = .ok e at im
      have hd : e.header=h := by simp [e,CleanTyped.image]
      have parsed : parse r.clean=.ok ⟨e,valid⟩ := by
        unfold parse
        rw [im]
        simp only [bind,Except.bind,valid,dif_pos,pure,Except.pure]
      have wire : validateImageSections r.clean e=.ok () := by
        simpa only [validateImageSections,declaredSectionSupport,bind,Except.bind,hd,rows,size,backed,Bool.false_eq_true,if_false,
          decide_eq_true dis,decide_eq_true tab] using geom
      have viewed : view r.clean=.ok m.v := (r.modelOut _ ▸ m.parsed frame)
      rw [r.fileActual] at areasEq unchanged
      change runtimeNoteAreas m.v r.clean.size (fun i => m.v.format.field r.clean m.v.format.program (m.v.phBase i)) .both = .ok areas at areasEq
      have rt : m.v.runtimeCacheNotes r.clean=.ok [] := by
        unfold View.runtimeCacheNotes View.notesWith
        rw [areasEq]
        exact (readAreas _ _ _ _ unchanged).trans noNotes
      have named := (names _ _ n st ids _).trans absent
      have noCache : ResolutionCache.cacheOwner r.clean e = .ok none := by
        simp only [ResolutionCache.cacheOwner,viewed,rt,named,bind,Except.bind,pure,Except.pure,Option.map_none]
      simp [OrdinaryImage.finalValidation,parsed,wire,noCache,Except.mapError,Except.toOption,need,pure,Except.pure,bind,Except.bind]⟩
end ImageValidation
#print axioms ImageValidation.closed
