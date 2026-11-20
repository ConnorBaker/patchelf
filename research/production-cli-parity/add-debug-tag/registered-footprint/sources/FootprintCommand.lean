import CopyDemand
import CopyUseful
import DebugRelocationFootprint

namespace Patchelf.Elf.ClassView.DebugTag
open StoredNeeded
open DebugHash.CopyMetadata (capture)

/-- A single source-derived footprint per initial address space. Memory
    reads include symbol providers, relocation tables, and the original pool. -/
def uses (h : Head) (src : ByteArray) (rows : Rows) (world : List LoadPages)
    (exports : DebugHash.CopyMetadata.Value) (trace : List Span) : Except String Footprint := do
  let rel ← relocationFootprint h.view src world rows
  let copies ← copyDemands h.format exports.2.2
  let mut memory := copies ++ rel.tables
  if rows.any (fun p => p.1 == 5 || p.1 == 10) then
    let address ← dynamicValue rows 5 "DT_STRTAB" "missing DT_STRTAB"
    let size ← dynamicValue rows 10 "DT_STRSZ" "missing DT_STRSZ"
    if size != 0 then memory := ⟨address,size⟩ :: memory
  return ⟨trace ++ rel.files,memory,rel.stores⟩

structure Admitted (src : ByteArray) extends Ready src where
  absent : old.any (·.1 == 21) = false
  values : List DebugHash.CopyMetadata.Value
  traceMeta : List Span
  metadataRead : (capture h src.size old).run src = .ok (values,traceMeta)
  licensed : Licensed src (h.words old.size) traceMeta
  worlds : List (List LoadPages × Footprint)
  closed : values.length = h.maps.length
  elected : (h.maps.zip values).mapM (fun (ls,v) => Prod.mk ls <$>
    uses h src old ls v traceMeta) = .ok worlds
  allowed : ∀ p ∈ worlds, p.2.permits src h old.size p.1 = true

def source (src : ByteArray) : Except String (Admitted src) := do
  let r ← readReady src
  need (r.h.view.linuxI386 src) "direct COPY and relocation profile requires Linux i386"
  if absent : r.old.any (·.1 == 21) = false then
    let ⟨(values,trace),selected⟩ ← marked ((capture r.h src.size r.old).run src)
    if complete : values.length = r.h.maps.length then
      if licensed : Licensed src (r.h.words r.old.size) trace then
        let ⟨worlds,elected⟩ ← marked ((r.h.maps.zip values).mapM (fun (ls,v) =>
          Prod.mk ls <$> uses r.h src r.old ls v trace))
        if permitted : ∀ p ∈ worlds, p.2.permits src r.h r.old.size p.1 = true then
          return ⟨r,absent,values,trace,selected,licensed,worlds,complete,elected,permitted⟩
  throw "spare debugger record conflicts with an original consumer"

theorem Admitted.result (a : Admitted src) (foreign : (src[4]? == some 1 || src[5]? == some 2) = true) :
    let out := a.toReady.public foreign
    DebugHash.CopyMetadata.read src = .ok a.values ∧
      DebugHash.CopyMetadata.read out.bytes = .ok a.values ∧ ∀ p ∈ a.worlds,
      (∀ s ∈ p.2.file, s.bytes out.bytes = s.bytes src) ∧
      (∀ s ∈ p.2.memory, a.h.liveClear a.old.size s = true ∧ ∃ val,
        objectPayload a.h.view src p.1 s = .ok val ∧ objectPayload a.h.view out.bytes p.1 s = .ok val) ∧
      ∀ s ∈ p.2.stores, s.overlaps (a.h.newActive a.old.size) = false := by
  obtain ⟨before,after⟩ := DebugHash.CopyMetadata.observed a.toUseful a.metadataRead (fun _ => a.licensed)
  refine ⟨before,after,?_⟩
  intro p member
  simpa only [Ready.public,Useful.output,a.absent,Bool.false_eq_true,if_false] using p.2.reads (a.allowed p member)

/-- Certifier for the original production command restricted to this source
    family. Output publication is the literal reached ordinary command. -/
def guarded (src : ByteArray) : Except String (ObjectResult src) := do
  let a ← source src
  if foreign : (src[4]? == some 1 || src[5]? == some 2) = true then return a.toReady.public foreign
  throw "foreign command required"
theorem guarded_of_source (a : Admitted src) (elected : source src = .ok a)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true) :
    guarded src = .ok (a.toReady.public foreign) := by
  simp [guarded,elected,foreign,Bind.bind,Except.bind,Pure.pure,Except.pure]

end Patchelf.Elf.ClassView.DebugTag
