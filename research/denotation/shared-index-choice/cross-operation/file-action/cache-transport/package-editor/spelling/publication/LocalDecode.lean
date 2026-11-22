import Original
import Construction
open Patchelf Elf ClassView StoredNeeded NeededSpelling
namespace NeededSpellingProof
theorem Prepared.changedRead (q : Prepared src pairs ids) :
    let dst := emit src (q.offer.writes q.index)
    let site : Site := ⟨q.offer.site.version, q.offer.site.word, ⟨q.offer.runtime.bytes dst⟩, ⟨q.offer.linked.bytes dst⟩⟩
    decode q.offer.format site (q.offer.site.word.bytes dst) = .ok (q.offer.site.version, q.offer.names) :=
  (chosen q.offer src q.runtimeBytes q.visible q.first).2.1
end NeededSpellingProof
