import Write
open Patchelf Patchelf.CLI Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace CacheRetry
/-- Fixed-coordinate oracle for the upstream-generated file. Reads the rows and
    string index on the original and gives every other original byte its old value. -/
def prediction (src name : ByteArray) : Except String ByteArray := do
  let v ← view src
  let dyn ← v.section src ".dynamic"
  let pool ← v.section src ".dynstr"
  let p ← cacheErasure src true
  need (dyn.file.pos == 5032 && dyn.file.len == 192 && pool.file.pos == 888 && pool.file.len == 144)
    "different original layout"
  let rows ← v.format.rows src dyn.file
  need (rows[0]? == some (29,136) && rows[1]? == some (1,126)) "different original first pair"
  let some index := storedRowOffset ⟨pool.file.bytes src⟩ name 1 | throw "not stored"
  let first : Span := ⟨5032,8⟩
  let second : Span := ⟨5040,8⟩
  let field ← v.format.stringWord src first.pos 1 index
  return emit src (p.val.words ++ [field,(second,first.bytes src)])

private def demand (P : Prop) [Decidable P] (why : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error why
/-- Turn independently predicted bytes into a certificate of the actual ordinary
    file action, retaining the checked producer premise explicitly. -/
def checked (src name : ByteArray) : Except String {out : ByteArray //
    prediction src name = .ok out ∧ ∀ w w', IO.FS.readBinFile "INPUT" w = .ok src w' →
      flagFile (args name) opts "INPUT" w = write out w'} := do
  let ⟨out,oracle⟩ ← marked (prediction src name)
  let ⟨cls⟩ ← demand ((src[4]? == some 1)=true) "not ELF32"
  let ⟨machine⟩ ← demand (linuxMips32 src=false) "not i386"
  let ⟨cursor⟩ ← demand (OrderedAdd.dependencyCursor src=none) "cursor route"
  let ⟨stage,compacted⟩ ← marked (removeDynamicStringsBytes src libs false)
  match old : addForeign src stage [name] 4096 false false with
  | .ok _ => throw "earlier writer succeeded"
  | .error err =>
    let ⟨actual,done_⟩ ← marked (cachedStoredAddition src stage libs name)
    let ⟨same⟩ ← demand (actual=out) "actual result differs from independent source assignment"
    return ⟨out,oracle,by
      intro w w' read
      rw [toPublisher src stage out name err w w' read cls cursor compacted old (same ▸ done_)]
      exact congrFun (final_write src out name machine) w'⟩
end CacheRetry
#print axioms CacheRetry.checked
