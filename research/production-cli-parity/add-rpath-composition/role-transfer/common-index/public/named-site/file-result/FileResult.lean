import Compact
import Ordinary
open Patchelf Elf CLI ClassView StoredNeeded
namespace RoleAppend
attribute [local instance] ClassView.byteArrayLawfulBEq

/-- After reading the original, the existing file runner reaches the prepared write.
    Opening/writing the destination and chmod are still real filesystem operations. -/
structure Publication (src arg out : ByteArray) (dest file : String) extends Offer src arg out dest file where
  action : ∀ w w', IO.FS.readBinFile ⟨file⟩ w = .ok src w' →
    flagFile (args arg dest file) (options dest) ⟨file⟩ w =
      commitPrepared (args arg dest file) (options dest) ⟨file⟩ src (out,none) w'

def publication (src arg : ByteArray) (dest file : String) :
    Except String ((out : ByteArray) × Publication src arg out dest file) := do
  let ⟨out,q⟩ ← offer src arg dest file
  let ⟨pe,hpe⟩ ← marked ((parse src).mapError parseErrorMessage)
  have parsed : parse src=.ok pe := by cases h : parse src <;> simp_all [Except.mapError]
  let ⟨_,names⟩ ← marked (commandSectionNames pe.elf)
  let ⟨kind⟩ ← check (pe.elf.header.objType=3 ∧ src[4]?=some 2 ∧ src[5]?=some 1) "expected native ELF64 DSO"
  let ⟨body⟩ ← check ((FileTrailer.split src pe.elf).body == src) "earlier runner has a file trailer"
  let ⟨named⟩ ← check (((pe.elf.findIdxByName ".dynamic".toUTF8).bind (pe.elf.sections[·]?)).any
    (·.type == Layout.ShType.SHT_NOBITS) = false) "earlier runner has a debug-only DYNAMIC"
  let ⟨[run],hr⟩ ← marked (Run.dynStrings pe.elf .runpath) | throw "expected one named RUNPATH"
  let ⟨[],hp⟩ ← marked (Run.dynStrings pe.elf .rpath) | throw "expected no named RPATH"
  let ⟨diff⟩ ← check ((some run != some (appendPathComponent run arg))=true) "earlier ADD is an identity"
  let ⟨none,cache⟩ ← marked (ResolutionCache.cacheOwner src pe.elf) | throw "earlier runner has a cache"
  let ⟨existing⟩ ← check ((pe.elf.dynstr.any (·.bytes.isEmpty) ||
    (pe.elf.dynamic.getD #[]).any (fun row => row.tag == .strsz && row.value == 0))=false) "empty original string pool"
  match h : requirePathPool src pe.elf with
  | .ok _ => throw "earlier typed path writer has a compatible string pool"
  | .error why =>
    have prior := refusedActions src arg dest file pe (options dest) run why (eq_of_beq body) named hr hp diff cache h existing
    return ⟨out,q,fun w w' read => chosenFile q pe w w' read kind.2.1 kind.2.2 parsed names kind.1 why.message prior⟩
end RoleAppend
#print axioms RoleAppend.publication
