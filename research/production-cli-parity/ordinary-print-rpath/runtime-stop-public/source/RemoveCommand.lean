import GeneralRemoval
import RemoveFile
import RemovalOutput
namespace Patchelf.Research.GeneralRemoval
open Elf CLI

/-- The reached native fallback. Its pure obligations are kept explicit for
source refinements that establish which bytes the file command publishes. -/
theorem publish (dest : String) (path : System.FilePath) (src body raw out : ByteArray)
    (pe : ParsedElf) (next : ProgramEditSource) (frame : Option ClassView.NoteFrame)
    (w₀ w₁ : Void IO.RealWorld) (opened : IO.FS.readBinFile path w₀ = .ok src w₁)
    (first : ClassView.StoredRunpath.removePreferred src = .error why)
    (native : (src[4]? == some 1 || src[5]? == some 2) = false)
    (notX86 : (src[18]? == some 62) = false) (notMips : ClassView.linuxMips32 src = false)
    (parsed : parse src = .ok pe) (names : commandSectionNames pe.elf = .ok ())
    (kind : ¬(pe.elf.header.objType ≠ 2 ∧ pe.elf.header.objType ≠ 3))
    (bodyRead : (FileTrailer.split src pe.elf).body = body)
    (named : ((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
      (·.type == Layout.ShType.SHT_NOBITS) = false)
    (rp : Run.dynStrings pe.elf .runpath = .ok runpaths) (op : Run.dynStrings pe.elf .rpath = .ok rpaths)
    (cache : ResolutionCache.prepareEdit body pe.elf = .ok (body,indices,frame))
    (remove : ClassView.removeRuntimePaths body = .ok raw) (changed : (raw == body) = false)
    (edit : (ProgramEditSource.ofInput body pe).step raw true = .ok next)
    (restored : FileTrailer.restore src pe.elf (FileTrailer.split src pe.elf) next.bytes = .ok out)
    (notes : ∀ f, frame = some f → f.check out = .ok ())
    (valid : validateBytes out = .ok ()) (payloads : PayloadsKept src out) :
    flagFile (request dest) (opts dest) path w₀ = output dest out w₁ := by
  have run := actions dest pe body raw named rp op cache remove changed edit
  rw [← bodyRead] at run
  rw [file dest path src out pe next frame w₀ w₁ opened first native parsed names kind run restored notes valid,
    remove_publication dest path src out native notX86 notMips payloads]
#print axioms publish
end Patchelf.Research.GeneralRemoval
