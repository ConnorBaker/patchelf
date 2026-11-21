import BaseRead
import PublicAdd
open Patchelf Elf CLI ClassView I386Image OrderedAdd OrderedAddRetention
namespace Reissue
local instance (v : View) (src : ByteArray) (d : ClassView.Section) : Decidable (PriorAdd.Full v src d) := by unfold PriorAdd.Full; infer_instance

def publishWith (src name : ByteArray) (P : ByteArray → Prop)
    (observe : (p : Plan src name (AcceptedAdd.policy src) []) → Except String (PLift (P p.image.out))) : Except String {out : ByteArray //
    Nonempty (Witness src name out (AcceptedAdd.policy src)) ∧ Nonempty (Retained src out) ∧ P out ∧
    ∀ dest dbg path w next, IO.FS.readBinFile path w=.ok src next →
      flagFile (AcceptedAdd.args name dest) (AcceptedAdd.options dest dbg) path w=AcceptedAdd.writeOutput ⟨dest⟩ out next} := do
  let ⟨elf32⟩ ← demand ((src[4]? == some 1)=true) "expected ELF32"
  let ⟨im⟩ ← demand (linuxMips32 src=false) "expected i386"
  let ⟨v,seen⟩ ← getRead (view src)
  let ⟨d,elected⟩ ← getRead (v.section src ".dynamic")
  let ⟨_,pages⟩ ← getRead ((v.i386Pages src).elim (.error "missing i386 pages") Except.ok)
  let ⟨full⟩ ← demand (PriorAdd.Full v src d) "existing dependency row capacity"
  let ⟨(_,rs),old⟩ ← getRead ((StoredNeeded.noRuntimeCache src.size).run src)
  let ⟨out,won,layout,kept,cache,compiled⟩ ← AcceptedAdd.winnerWith src name 4096 [] P observe
  return ⟨out, layout, kept, compiled, by
    cases h : v.i386Pages src with
    | none => simp [h,Option.elim] at pages
    | some ls =>
      obtain ⟨_,no⟩ := PriorAdd.add_blocked src name 4096 false v d seen elected h full
      intro dest dbg path w next read
      exact AcceptedAdd.reached src out name dest dbg path w next read elf32 im no won ⟨rs,old⟩ cache⟩
def publish (src name : ByteArray) : Except String {out : ByteArray //
    Nonempty (Witness src name out (AcceptedAdd.policy src)) ∧ Nonempty (Retained src out) ∧ CompiledRead src out [name] ∧
    ∀ dest dbg path w next, IO.FS.readBinFile path w=.ok src next →
      flagFile (AcceptedAdd.args name dest) (AcceptedAdd.options dest dbg) path w=AcceptedAdd.writeOutput ⟨dest⟩ out next} :=
  publishWith src name (fun out => CompiledRead src out [name]) atPlan
end Reissue
