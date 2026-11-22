import OrderedOffers
import ObjectReadFrame
import Published
import ExactFramed
import WordSource
open Patchelf Elf ClassView StoredNeeded NeededReplacement JointIndex
namespace CacheFile
local instance : DecidableEq Auxiliary := inferInstanceAs (DecidableEq (Nat × Nat × Nat × Names))
local instance : DecidableEq VersionRequirements := inferInstanceAs (DecidableEq (List (Nat × List Auxiliary)))
def needP (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

structure Stage (mid : ByteArray) (ids : List ObjectId) (o : PackageObjectReads) (r : Request) where
  ws : Words
  wire : NeededWord.Reopen mid ws
  validWords : Licensed mid ws o.frame
  changed : emit mid ws ≠ mid
  apply : ∀ (e : ElfFile) page, r.apply mid e page false o.frame=.ok (emit mid ws)
  observed : interpret (emit mid ws)=.ok r.wanted
  fresh : packageObjectReads (emit mid ws) ids=.ok o
  same : o.meaning (emit mid ws)=o.meaning mid

def stage (src : ByteArray) (ids : List ObjectId) (o : PackageObjectReads)
    (elect : packageObjectReads src ids=.ok o) (r : Request) (runtime : r.hasRuntime=true) :
    Except String (Stage src ids o r) := do
  let ⟨(((f,sites),aux),ss),read⟩ ← marked ((requirements src.size).run src)
  let ⟨as,fields⟩ ← (EnrolledFile.sourceAssignments src r.options f (o.frame++ss) sites).mapError Subtype.val
  let ws := writes sites as
  let out := emit src ws
  let ⟨lic⟩ ← needP (Licensed src ws (o.frame++ss)) "assignments overlap elected reads"
  let owners := as.map Prod.fst
  have seen : interpret src=.ok (owners,aux) := by
    have reads := decoded fields (dst:=out) (fun _ h => emit_word lic h)
    simp [interpret,read,reads.1,owners,Bind.bind,Except.bind,pure,Except.pure]
  let ⟨want⟩ ← needP (r.wanted=(owners.map (action r.options),aux)) "unexpected original observations"
  let differs := fun (p : Span × ByteArray) => decide (p.1.bytes src ≠ p.2)
  let some ⟨p,hit⟩ := (ws.find? differs).attach | throw "no changed field"
  have changed : out≠src := fun eq => of_decide_eq_true (List.find?_some (p:=differs) hit)
    (eq ▸ (show p.1.bytes out=p.2 from emit_word lic (List.mem_of_find?_eq_some hit)))
  let wire ← NeededWord.qualify src ws (index f (p.1.bytes src)).toUInt64 (index f p.2).toUInt64
  let ⟨again⟩ ← PackageWatch.retained src ws ids o elect
  have same := PackageWatch.meaning_eq o (ws:=ws) (src:=src) ⟨lic.1,fun s h => lic.2 s (List.mem_append_left _ h)⟩
  have result (e : ElfFile) (page : Option Nat) : r.apply src e page false o.frame=.ok out ∧ interpret out=.ok r.wanted := by
    obtain ⟨b,applied,obs,_⟩ := registered r runtime seen want ⟨f,sites,aux,ss,as,read,fields,lic⟩ e page false
    cases exactFramed r runtime read fields lic applied
    exact ⟨applied,obs⟩
  return ⟨ws,wire,⟨lic.1,fun s h => lic.2 s (List.mem_append_left _ h)⟩,changed,fun e page => (result e page).1,(result wire.before.elf none).2,again,same⟩
end CacheFile
