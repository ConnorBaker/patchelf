import Local
import Core
import ShapeUpdate
import WireValidation
open Patchelf Patchelf.Elf ClassView StoredNeeded Research.ProductionInsertion
namespace PackageRpath.Wire

def retag (x : DynEntry) := if x.tag = .runpath then {x with tag := .rpath} else x

theorem typed (e : ElfFile) (dyn : Array DynEntry) (ds : StringTable) (di : Nat)
    (v : e.IsValid) (g : LoaderGeometry e) (names : e.dynstr = some ds)
    (rows : e.dynamic = some dyn) (index : e.dynamicIdx = some di) (inside : di < e.sections.size) :
    let dst := e.updateSectionContent di (.dynamic (dyn.map retag))
    dst.IsValid ∧ LoaderGeometry dst := by
  have good := e.valid_dynamicRows v ds dyn di names rows index inside (dyn.map retag) (by simp)
    (by intro j hj; have jv : j < dyn.size := (by simpa using hj); by_cases a : dyn[j].tag = .runpath <;> simp [retag,a]) 
    (by intro j hj; have jv : j < dyn.size := (by simpa using hj); by_cases a : dyn[j].tag = .runpath <;> simp [retag,a,DynEntry.isStringRef])
    (by intro j hj _; have jv : j < dyn.size := (by simpa using hj); by_cases a : dyn[j].tag = .runpath <;> simp [retag,a])
  have cell : e.sections[di].content = .dynamic dyn := by
    unfold ElfFile.dynamic at rows
    rw [index] at rows
    simp only [ElfFile.contentAt,Option.bind_some,dif_pos inside] at rows
    split at rows <;> simp_all
  have shape : ShapeUpdate e di (.dynamic (dyn.map retag)) :=
    ⟨fun _ => by simp [Section.type,cell,SectionContent.type],
     fun _ => by simp [Section.encodedSize,cell],
     ElfFile.shstrndx_ne_of_content_dynamic_of_dynstr e inside cell names⟩
  obtain ⟨it,dy⟩ := shape.programs g.1 g.2.1
  exact ⟨good,it,dy,by simpa only [ElfFile.segmentCongruence,ElfFile.updateSectionContent_phdrs] using g.2.2.1,
    shape.cover g.2.2.2⟩

theorem originalFacts {src h} (hdr : Parse.parseHeader src = .ok h) (old : validateBytes src = .ok ()) :
    (image src h).IsValid ∧ LoaderGeometry (image src h) ∧ DeclaredSupport src (image src h) := by
  let e := image src h
  have ss : parseImage src = .ok e := by simp [parseImage,hdr,Bind.bind,Except.bind,Pure.pure,Except.pure,e,image]
  have ok := (validateBytes_iff_wire src).mp old
  unfold IsWireLoadableBytes at ok
  cases o : parse src with
  | error _ => simp [o] at ok
  | ok orig =>
    have oe : orig.elf=e := by
      unfold parse at o; rw [ss] at o
      by_cases valid : e.IsValid
      · simp [valid,Bind.bind,Except.bind,Pure.pure,Except.pure] at o
        rw [←o]
      · simp only [Bind.bind,Except.bind,dif_neg valid] at o
        repeat' first | split at o | contradiction
    simp only [o,oe] at ok
    exact ⟨show e.IsValid from oe ▸ orig.isValid,ok⟩

theorem transport {src ws h di} (l : Licensed src ws (frozen src ws h di))
    (hdr : Parse.parseHeader src = .ok h) (i : di < (raw src h).size)
    (fit : (area (raw src h)[di]).pos+(area (raw src h)[di]).len ≤ src.size)
    (ds dyn) (pool : (image src h).dynstr = some ds) (rows : (image src h).dynamic = some dyn)
    (idx : (image src h).dynamicIdx = some di) (old : validateBytes src = .ok ())
    (localRows : localContent src ws (raw src h)[di] fit = .dynamic (dyn.map retag)) :
    validateBytes (emit src ws) = .ok () := by
  let e := image src h
  let f := e.updateSectionContent di (.dynamic (dyn.map retag))
  obtain ⟨isValid,geo,decl⟩ := originalFacts hdr old
  have ix : di < e.sections.size := by simpa [e,image,sectionsFromShdrs] using i
  obtain ⟨v,geom⟩ := typed e dyn ds di isValid geo pool rows idx ix
  have fe : parseImage (emit src ws) = .ok f := by rw [image_eq l hdr i fit,localRows]
  change f.IsValid at v
  have fo : parse (emit src ws) = .ok ⟨f,v⟩ := by simp [parse,fe,v,Bind.bind,Except.bind,Pure.pure,Except.pure]
  apply (validateBytes_iff_wire _).mpr
  simp only [IsWireLoadableBytes,fo]
  refine ⟨geom,?_⟩
  have wt := (tables l).2.1
  simpa only [DeclaredSupport,f,ElfFile.updateSectionContent_header,e,image,emit_size,raw] using
    (show DeclaredBacking src.size (raw (emit src ws) h) ∧ declaredSectionsDisjoint (raw (emit src ws) h) ∧
      declaredTableDisjoint h (raw (emit src ws) h) from wt.symm ▸ decl)

end PackageRpath.Wire
