import Local
import EraseI386
import Declared
open Patchelf Elf CLI ClassView StoredNeeded I386Image OrderedAdd
namespace CacheRetry
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
def countRead (name : ByteArray) : RefReader ByteArray := fun pool rows => do
  let some (1,index) := rows[0]? | throw "expected a prepended dependency"
  return #[← requestedCString pool index name]

def post (src name : ByteArray) :
    Except String {x : Physical src //
      let ws := x.cache.val.words++x.dep
      let out := emit src ws
      eraseDedicatedCacheAfter src (emit src x.dep) true=.ok out ∧
      keepDependencyRoles src out (.request [name] ["libbar.so".toUTF8] [])=.ok () ∧
      (∃ v rs, view out=.ok v ∧ v.stringRolesWith out (countRead name)=.ok rs) ∧
      (∃ old fresh, interpret src=.ok old ∧ interpret out=.ok fresh ∧
         (old.2 == fresh.2 && fresh.1.filter Prod.fst == old.1.filter Prod.fst)=true) ∧
      ∃ before after, roleNotes src=.ok before ∧ roleNotes out=.ok after ∧
        (after == before.map fun (pg,rs) => (pg,rs.map withoutCache))=true} := do
  let ⟨x,erased,notes⟩ ← erasure src name
  let ws:=x.cache.val.words++x.dep
  let ⟨v,_⟩ ← getRead (view src)
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let oldRows ← v.format.rows src dyn.file
  let some i := storedRowOffset ⟨pool.file.bytes src⟩ name 1 | throw "not stored"
  let rows:=(oldRows.set! 0 (1,i)).set! 1 oldRows[0]!
  let ⟨roles⟩ ← originalRoles src ws pool v.format rows (.request [name] ["libbar.so".toUTF8] [])
  let ⟨lic⟩ ← demand (Licensed src ws [pool.file]) "changed linked pool"
  let p:=CompiledDependencies.stable src ws pool v.format
  have eq : p.out=emit src ws := CompiledDependencies.stable_out lic
  let ⟨frame⟩ ← p.enroll
  let g ← p.geometry frame
  let ⟨active⟩ ← p.active frame g rows
  let ⟨data,names⟩ ← allNames p frame g rows active (countRead name)
  let ⟨old,oldV⟩ ← getRead (interpret src)
  let ⟨fresh,newV⟩ ← Declared.versionEffect src ws
  let ⟨version⟩ ← demand ((old.2 == fresh.2 && fresh.1.filter Prod.fst == old.1.filter Prod.fst)=true)
    "projected version meaning differs"
  return ⟨x,erased,roles,⟨p.v,_,eq ▸ g.parsed,eq ▸ names⟩,⟨old,fresh,oldV,newV,version⟩,
    by obtain ⟨rs,before,after⟩ := notes; exact ⟨rs,_,before,after,beq_self_eq_true _⟩⟩
end CacheRetry
#print axioms CacheRetry.post
