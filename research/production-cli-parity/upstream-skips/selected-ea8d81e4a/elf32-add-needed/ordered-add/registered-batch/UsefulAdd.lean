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
/-- Two literal ordinary ADD operands, with all multiplicities interpreted by the same nameSet. -/
def fromPair (src a b : ByteArray) : Except String {out : ByteArray //
    (∃ head more, nameSet [a,b]=head::more ∧ Nonempty (Witness src head out (policy src) more)) ∧
    Nonempty (Retained src out) ∧ (∀ z, sourceAnchor src=some z → z.check out [a,b]=.ok out) ∧ addForeign src src [a,b] 4096 false true=.ok out ∧
    ∀ dest dbg path w next, IO.FS.readBinFile path w=.ok src next →
      flagFile (args a dest (some b)) (options dest dbg) path w=writeOutput ⟨dest⟩ out next} := do
  let ⟨elf32⟩ ← demand ((src[4]? == some 1)=true) "expected ELF32"
  let ⟨im⟩ ← demand (linuxMips32 src=false) "expected i386"
  let ⟨v,seen⟩ ← getRead (view src)
  let ⟨d,elected⟩ ← getRead (v.section src ".dynamic")
  let ⟨_,pages⟩ ← getRead ((v.i386Pages src).elim (.error "missing i386 pages") Except.ok)
  let ⟨full⟩ ← demand (PriorAdd.Full v src d) "existing dependency row capacity"
  let ⟨(_,rs),old⟩ ← getRead ((StoredNeeded.noRuntimeCache src.size).run src)
  match norm : nameSet [a,b] with
  | [] => throw "empty request"
  | head::more =>
    let ⟨out,chosen,effect,kept,cache⟩ ← winner src head 4096 more
    return ⟨out,⟨head,more,rfl,effect⟩,kept,by
      have pg := pages
      cases h : v.i386Pages src with
      | none => simp [h,Option.elim] at pg
      | some ls =>
        cases rev : (nameSet [a,b]).reverse with
        | nil => simp [norm] at rev
        | cons first rest =>
          obtain ⟨why,no⟩ := PriorAdd.many_blocked src [a,b] 4096 false v d seen elected h full rev
          have pick : addForeign src src [a,b] 4096 false true=.ok out := by
            simp only [addForeign,no,norm,ite_true,bind,Except.bind,chosen,Except.mapError]
          exact ⟨fun _ ha => registeredWinner ha pick,pick, fun dest dbg path w next read => reached_add src out a (some b) dest dbg path w next read elf32 im pick ⟨rs,old⟩ cache⟩⟩
end AcceptedAdd
#print axioms AcceptedAdd.fromPair
