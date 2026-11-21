import PublicTransfer
import FreshPool
import ElectPackage
open Patchelf Elf CLI ClassView StoredNeeded I386Image PoolAppend DirectRelocations I386Relocations
open I386Construction
namespace PrefixFamily

private theorem uniform (o : Source src old) (rep raw : ByteArray) (len : raw.size=rep.size)
    (r : PackageReads (atText o rep) owner tab idx tag refs code)
    (pool : r.extra.captured.x.raw.pool=o.pool.file.bytes src) :
    Nonempty (PackageReads (atText o raw) owner tab idx tag refs code) := by
  let a := atText o rep
  let b := atText o raw
  let p := numbered a owner tab idx tag
  have sz : b.move.payload.size=a.move.payload.size := by
    simp only [a,b,atText,Source.move,ByteArray.size_append,ByteArray.size_push,len]
  have row : numericRows b tab idx tag=numericRows a tab idx tag := by simp only [numericRows,sz]; rfl
  have resources : ∃ rd : ReadRights (numbered b owner tab idx tag) (numericRows b tab idx tag) b.v src,
      Nonempty (More _ _ _ _ raw code rd) := by
    rw [sameModel o rep raw len,row]
    refine ⟨transfer p b.move.payload sz r.layout.rights,⟨moreWith p _ raw sz r.layout.rights r.extra ?_⟩⟩
    rw [pool,Research.FreshPath.append_bytes]; rfl
  obtain ⟨rd,⟨extra⟩⟩ := resources
  let n := r.names
  exact ⟨⟨⟨rd,r.layout.names,r.layout.keys⟩,extra,⟨n.refs,n.linked,n.observed,n.absent,n.keys⟩,r.header,r.sameABI⟩⟩

def publicWidth (src : ByteArray) (n : Nat) (linux force : Bool) :
    Except String (PLift (∀ text : String, text.toUTF8.isEmpty=false → text.toUTF8.size=n →
      ∃ out, mainCommand src text linux force=.ok out ∧ Published src out.val text linux force)) := do
  let ⟨allocation⟩ ← certificate src
  let tag := if force then 15 else 29
  let code : UInt8 := if linux then 3 else 0
  let ⟨bound⟩ ← demand (n≤2685) "fixed RX shift"
  let o ← original src ByteArray.empty
  let ⟨refs,hrefs⟩ ← getRead (o.v.dynamicStrings src)
  let find := fun (k : Nat) i => o.v.format.field src o.v.format.dynamic (o.base i) .tag==k
  let ⟨tab,ht⟩ ← getRead (uniqueIndex o.ids (find 5) "DT_STRTAB")
  let ⟨idx,hs⟩ ← getRead (uniqueIndex o.ids (find 10) "DT_STRSZ")
  let ⟨owner,hw⟩ ← getRead (SymbolOwners.selections o.v src #[o.move])
  let rep := ByteArray.mk (Array.replicate n 0)
  let shape ← packageReads (atText o rep) owner tab idx tag refs code
  let ⟨pool⟩ ← demand (shape.extra.captured.x.raw.pool=o.pool.file.bytes src) "linked/source mapped pool"
  return ⟨by
    intro text nz length
    have mode : tag=15 ∨ tag=29 := by cases force <;> decide
    obtain ⟨t,q,found,ok,delta⟩ := allocation text.toUTF8 nz (length ▸ bound) tag mode
    have eq := Except.ok.inj (found.symm.trans (reelect o text.toUTF8)); subst t
    obtain ⟨rights⟩ := uniform o rep text.toUTF8 (by simpa only [rep,ByteArray.size,Array.size_replicate] using length) shape pool
    exact publishPrepared o text linux force owner hw q ok delta (Except.ok.inj (q.strtab.symm.trans ht))
      (Except.ok.inj (q.strsz.symm.trans hs)) (Except.ok.inj (q.reference.symm.trans hrefs)) rights⟩
end PrefixFamily
#print axioms PrefixFamily.publicWidth
