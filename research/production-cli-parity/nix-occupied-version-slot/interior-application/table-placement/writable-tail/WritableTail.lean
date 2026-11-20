import Patchelf.CLI
import Patchelf.CLI.PathOccurrences
open Patchelf Patchelf.Elf Encoder Writer CLI Layout
namespace FixedOrigin.WritableTail
open ClassView StoredNeeded

private def need (p : Bool) (s : String) : Except String Unit :=
  unless p do throw s

structure Plan where
  cut : Nat
  shift : Nat
  bss : Nat
  poolIndex : Nat
  ownerIndex : Nat
  model : ElfFile

/-- Insert after the last LOAD's file-backed prefix. Keep existing virtual
    addresses, including its original zero-fill; shift unallocated file data. -/
def place (src : ByteArray) (e edited : ElfFile) : Except String Plan := do
  let some poolIndex := e.dynstrIdx | throw "missing pool"
  let some old := e.sections[poolIndex]? | throw "missing initial pool"
  let some newPool := edited.sections[poolIndex]? | throw "missing grown pool"
  let some ownerIndex := lastPtLoadIdx e.phdrs | throw "missing last LOAD"
  let some h := e.phdrs[ownerIndex]? | throw "missing last LOAD header"
  need (e.header.machine == 183 && h.type == PhType.PT_LOAD && h.flags == 6 &&
    h.filesz.val ≤ h.memsz.val && h.paddr.val == h.vaddr.val &&
    old.type == ShType.SHT_STRTAB && old.encodedSize < newPool.encodedSize &&
    edited.dynstrIdx == some poolIndex && e.sections.size == edited.sections.size &&
    e.phdrs == edited.phdrs && e.dynamicIdx == edited.dynamicIdx) "unsupported growth or writable LOAD"
  let cut := h.offset.val+h.filesz.val
  let bss := h.memsz.val-h.filesz.val
  let addrEnd := h.vaddr.val+h.memsz.val
  let alignment := max 1 newPool.addralign.val
  let destAddr := roundUp addrEnd alignment
  let poolPos := h.offset.val+(destAddr-h.vaddr.val)
  need (poolPos%alignment == 0 && 0 < newPool.encodedSize && destAddr+newPool.encodedSize < 2^64 &&
    cut ≤ src.size && cut+bss ≤ poolPos && poolPos-cut ≤ 1048576) "invalid pool coordinates or excessive BSS"
  need (e.phdrs.all (fun p => p.offset.val+p.filesz.val ≤ cut &&
    (p.type != PhType.PT_LOAD || p.vaddr.val+p.memsz.val ≤ addrEnd)) &&
    e.header.phoff.val+e.phdrs.size*phdrSize ≤ cut &&
    cut ≤ e.header.shoff.val && e.header.shoff.val+e.sections.size*shdrSize ≤ src.size) "input tail contains a program or active PHT"
  need (old.offset.val+old.encodedSize ≤ cut && mapsSection e old &&
    e.sections.all (fun s => s.type == ShType.SHT_NOBITS ||
      s.offset.val+s.encodedSize ≤ cut || (cut ≤ s.offset.val && s.flags &&& 2 == 0))) "section crosses tail insertion"
  let step := e.sections.foldl (fun n s => if s.offset.val ≥ cut then max n s.addralign.val else n) 8
  let shift := roundUp (poolPos+newPool.encodedSize-cut) step
  need (shift ≤ 2097152 && src.size+shift < 2^64) "tail insertion exceeds bounded profile"
  let sections := edited.sections.mapIdx fun i s =>
    if i == poolIndex then {s with offset := ⟨poolPos⟩,addr := ⟨destAddr⟩}
    else if s.type != ShType.SHT_NOBITS && cut ≤ s.offset.val then {s with offset := ⟨s.offset.val+shift⟩}
    else s
  let t := {edited with sections,header := {edited.header with shoff := ⟨e.header.shoff.val+shift⟩}}
  if hi : poolIndex < t.sections.size then
    if hj : ownerIndex < t.phdrs.size then
      let covered := PoolGrowth.coverEnd t ⟨poolIndex,hi⟩ ⟨ownerIndex,hj⟩
      let m := RelocateSymbols.apply e (syncDtAddrTagsInFile (syncDtStrszInFile covered) (placedAddress e covered))
      need (m.IsValid && layoutAlreadyValid m && m.spliceRegionsDisjoint &&
        m.sections.zipIdx.all (fun (s,i) => i == poolIndex || s.type == ShType.SHT_NOBITS ||
          s.encodedSize == (e.sections[i]?.map Section.encodedSize).getD 0) &&
        m.sections.all (fun s => s.type == ShType.SHT_NOBITS || s.type == ShType.SHT_NULL ||
          s.offset.val%max 1 s.addralign.val == 0)) "placed model violates extent/alignment"
      return ⟨cut,shift,bss,poolIndex,ownerIndex,m⟩
  throw "missing planned section/program index"

def seed (src : ByteArray) (p : Plan) :=
  src.extract 0 p.cut ++ zeroBytes p.shift ++ src.extract p.cut src.size

private def word (off : Nat) (bs : ByteArray) : Span × ByteArray := (⟨off,bs.size⟩,bs)

def Plan.words (p : Plan) (e : ElfFile) : Words := Id.run do
  let t := p.model
  let mut writes := [word 0 t.header.write,
    word t.header.shoff.val (writeArray SectionHeader.write (t.sections.map toShdr))]
  -- Reuse the existing path writer's per-occurrence cleanup. The moved
  -- pool has the same old prefix; its exclusive-slot decision has already
  -- resolved shared names. The byte license below also protects raw owners.
  if let some old := e.sections[p.poolIndex]? then
    if let some fresh := t.sections[p.poolIndex]? then
      writes := word old.offset.val (fresh.writeContent.extract 0 old.encodedSize) :: writes
  if let some h := t.phdrs[p.ownerIndex]? then
    writes := word (t.header.phoff.val+p.ownerIndex*phdrSize) h.write :: writes
  for (s,i) in t.sections.zipIdx do
    if s.type != ShType.SHT_NOBITS && s.type != ShType.SHT_NULL then
      if i==p.poolIndex || (e.sections[i]?.map Section.writeContent) != some s.writeContent then
        writes := word s.offset.val s.writeContent :: writes
  return writes

def originals (src : ByteArray) (e : ElfFile) : List Span := Id.run do
  let tagged := e.phdrs.toList.filter fun h => !(h.type == PhType.PT_LOAD ||
    h.type == PhType.PT_PHDR || h.type == PhType.PT_DYNAMIC || h.type == PhType.PT_GNU_RELRO)
  let holes := (FileTrailer.split src e).holes.filter (FileTrailer.hasData src)
  return tagged.map (fun h => ⟨h.offset.val,h.filesz.val⟩) ++
    holes.toList.map (fun r => ⟨r.start,r.stop-r.start⟩)

def licensedImage (src : ByteArray) (e : ElfFile) (p : Plan) : Except String
    {out // (∀ s ∈ originals src e, s.bytes out=s.bytes src) ∧
      (Span.mk p.cut p.bss).bytes out=zeroBytes p.bss} := do
  let base := seed src p
  let ws := p.words e
  let reads := originals src e
  let zero := Span.mk p.cut p.bss
  if h : Licensed base ws (zero::reads) then
    if original : ∀ s ∈ reads, s.bytes base=s.bytes src then
      if hz : zero.bytes base=zeroBytes p.bss then
        return ⟨StoredNeeded.emit base ws,
          fun s hs => (emit_read h (List.mem_cons_of_mem _ hs)).trans (original s hs),
          (emit_read h (List.mem_cons_self)).trans hz⟩
      throw "unmaterialized zero-fill bytes"
    throw s!"shifted source interval {repr (reads.find? fun s => s.bytes base != s.bytes src)}"
  throw s!"unlicensed assignments: shape={(decide (Licensed base ws []))}, intervals={repr ((zero::reads).filter fun s => !decide (Licensed base ws [s]))}"

def proposal (src text : ByteArray) : Except String (ElfFile × Plan) := do
  need (!text.isEmpty && !text.data.contains 0) "expected a nonempty path without NUL"
  let ⟨e,_⟩ ← (parse src).mapError reprStr
  let tv ← (Adapter.ofElfFile e).mapError reprStr
  let #[row] := (e.dynamic.getD #[]).filter (·.isRpathish) | throw "one original path required"
  let slot := exclusiveSlotAt? src e tv row none (some text)
  let .inr changed := realizePathSlot src tv false text slot | throw "path fits"
  let p ← place src e (Adapter.toElfFile e changed)
  return (e,p)

def make (src text : ByteArray) : Except String (Plan × ByteArray) := do
  let (e,p) ← proposal src text
  let ⟨out,_⟩ ← licensedImage src e p
  return (p,out)

/-- These finite resources mention original bytes, typed placement and the
    inserted zero block. No emitted-file parse or loader result is an input. -/
theorem make_of_resources {src text : ByteArray} {e : ElfFile} {p : Plan}
    (selected : proposal src text = .ok (e,p))
    (owned : Licensed (seed src p) (p.words e) (⟨p.cut,p.bss⟩ :: originals src e))
    (kept : ∀ s ∈ originals src e, s.bytes (seed src p) = s.bytes src)
    (zero : (Span.mk p.cut p.bss).bytes (seed src p) = zeroBytes p.bss) :
    ∃ out, make src text = .ok (p,out) ∧
      (∀ s ∈ originals src e, s.bytes out=s.bytes src) ∧
      (Span.mk p.cut p.bss).bytes out=zeroBytes p.bss := by
  refine ⟨StoredNeeded.emit (seed src p) (p.words e),?_,?_,?_⟩
  · simp only [make,selected,licensedImage,owned,zero,↓reduceDIte,bind,Except.bind,pure,Except.pure]
    rw [dif_pos kept]
  · intro s hs
    exact (emit_read owned (List.mem_cons_of_mem _ hs)).trans (kept s hs)
  · exact (emit_read owned List.mem_cons_self).trans zero

#print axioms make_of_resources
end FixedOrigin.WritableTail
def main (args : List String) : IO Unit := do
  let [source,request,target] := args | throw (IO.userError "source request output")
  let src ← IO.FS.readBinFile source
  let text := request.toUTF8
  let (p,out) ← IO.ofExcept (FixedOrigin.WritableTail.make src text)
  let old := (← IO.ofExcept ((parse src).mapError reprStr)).elf
  let dst := (← IO.ofExcept ((parse out).mapError reprStr)).elf
  let some roles ← IO.ofExcept (ClassView.pathNameSource src) | throw (IO.userError "original roles absent")
  let _ ← IO.ofExcept (Patchelf.CLI.PathOccurrences.check src roles text false out)
  let before ← IO.ofExcept (pathProgramPayloads src old)
  let after ← IO.ofExcept (pathProgramPayloads out dst)
  unless before == after && (validateBytes out).isOk do throw (IO.userError "payload/validation disagreement")
  IO.FS.writeBinFile target out
  IO.println s!"cut={p.cut} shift={p.shift} materializedBSS={p.bss} pool={p.poolIndex} owner={p.ownerIndex} headers={dst.phdrs.size}"
