import PublicAdd
import Registration
open Patchelf Elf CLI ClassView I386Image OrderedAdd OrderedAddRetention
namespace AcceptedAdd
local instance (v : View) (src : ByteArray) (d : ClassView.Section) : Decidable (PriorAdd.Full v src d) := by unfold PriorAdd.Full; infer_instance
def fromOriginal (src name : ByteArray) : Except String {out : ByteArray //
    Nonempty (Witness src name out (policy src)) ∧ Nonempty (Retained src out) ∧
    (∀ a, sourceAnchor src=some a → a.check out [name]=.ok out) ∧
    (∀ names, nameSet names=[name] → addForeign src src names 4096 false true=.ok out) ∧
    ∀ dest dbg path w next, IO.FS.readBinFile path w=.ok src next →
      flagFile (args name dest) (options dest dbg) path w=writeOutput ⟨dest⟩ out next} := do
  let ⟨elf32⟩ ← demand ((src[4]? == some 1)=true) "expected ELF32"
  let ⟨im⟩ ← demand (linuxMips32 src=false) "expected i386"
  let ⟨v,seen⟩ ← getRead (view src)
  let ⟨d,elected⟩ ← getRead (v.section src ".dynamic")
  let ⟨_,pages⟩ ← getRead ((v.i386Pages src).elim (.error "missing i386 pages") Except.ok)
  let ⟨full⟩ ← demand (PriorAdd.Full v src d) "existing dependency row capacity"
  let ⟨(_,rs),old⟩ ← getRead ((StoredNeeded.noRuntimeCache src.size).run src)
  let ⟨out,winner,effect,retained,newCache⟩ ← winner src name 4096
  return ⟨out,effect,retained,by
    cases h : v.i386Pages src with
    | none => simp [h,Option.elim] at pages
    | some ls =>
      obtain ⟨why,prior⟩ := PriorAdd.add_blocked src name 4096 false v d seen elected h full
      refine ⟨fun a ha => registeredWinner ha (add_one src name [name] _ _ (by simp [nameSet,List.eraseDups,List.eraseDupsBy,List.eraseDupsBy.loop]) prior winner),fun names h => add_one src name names _ _ h prior winner,?_⟩
      intro dest dbg path w next read
      exact reached src out name dest dbg path w next read elf32 im prior winner ⟨rs,old⟩ newCache⟩
end AcceptedAdd
#print axioms AcceptedAdd.fromOriginal
