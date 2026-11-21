import SourceBound
import Provider

namespace PackageRpath.Fitting
open RetagPackage Stored Patchelf Patchelf.Elf Patchelf.CLI

/-- Carry the occurrence law alongside every result of the source-qualified writer. -/
theorem withProvider (c : Context Dir Obj) (i : Nat) {P : {b // Effect src w b keep} → Prop}
    (done : ∃ out, P out) :
    ∃ out, P out ∧ (read out.val).map (c.provider i) = (read src).map (fun rs =>
      ((rs.filter (·.1 == 1))[i]?).map (fun r => c.searchName r.2 #[(15,w)])) := by
  obtain ⟨out,h⟩ := done
  exact ⟨out,h,out.property.provider c i⟩

/-- Specialize the original fitting-family implication without restating its source conditions. -/
def sourceProviders (opts : Options) (src w text : ByteArray) (pe : ParsedElf)
    (old linked : Array (Nat × ByteArray)) (keep : List ClassView.Span) (c : Context Dir Obj) (i : Nat) :=
  fun parsed s canonical r acquired owned one spelling fit force pool limit room tags
    tagRoom tagFrame license prefixOK mappedWindow linkedWindow =>
  withProvider c i (fromSharedSource (opts := opts) (src := src) (w := w) (text := text)
    (pe := pe) (old := old) (linked := linked) (keep := keep) parsed s canonical r acquired owned one spelling fit force pool
    limit room tags tagRoom tagFrame license prefixOK mappedWindow linkedWindow)

def storedProviders (src w : ByteArray) (old linked : Array (Nat × ByteArray))
    (keep : List ClassView.Span) (cur k : Nat) (c : Context Dir Obj) (i : Nat) :=
  fun r h idx member name ok => withProvider c i
    (Stored.fromOriginal (src := src) (w := w) (old := old) (linkedOld := linked)
      (keep := keep) (cur := cur) (k := k) r h idx member name ok)

#print axioms storedProviders
#print axioms withProvider
#print axioms sourceProviders
end PackageRpath.Fitting
