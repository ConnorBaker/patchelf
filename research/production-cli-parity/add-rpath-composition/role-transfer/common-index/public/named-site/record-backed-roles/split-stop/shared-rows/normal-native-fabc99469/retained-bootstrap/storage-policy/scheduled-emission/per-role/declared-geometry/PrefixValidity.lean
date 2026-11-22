import PrefixLayout
open Patchelf Elf ClassView StoredNeeded EarlierRoot
namespace PrefixAdd

/-- The first two payload assignments carry the selected table and string bounds. -/
def Model.geometry (m : Model (src:=src) q) (old : ParsedElf) :
    Except String (PLift (m.elf.IsValid → validateBytes (emit src q.ws) = .ok ())) := do
  let some d := old.elf.dynamicIdx | throw "missing original dynamic section"
  let some s := old.elf.dynstrIdx | throw "missing original named strings"
  let some (pool,_) := q.ws[0]? | throw "missing prefix pool"
  let some (table,_) := q.ws[1]? | throw "missing prefix table"
  let ⟨_⟩ ← needProof (table.pos+table.len=pool.pos) "payloads not adjacent"
  let ⟨wire⟩ ← m.declared d s table.pos pool.pos (pool.pos+pool.len)
  let ⟨layout⟩ ← m.layout old.elf d s table.pos (pool.pos+pool.len)
  return ⟨by
    intro valid
    have img : parseImage (emit src q.ws)=.ok m.elf := m.image
    have parsed : parse (emit src q.ws)=.ok ⟨m.elf,valid⟩ := by
      simp [parse,img,valid,bind,Except.bind,pure,Except.pure]
    simpa only [validateBytes,parsed,wire,bind,Except.bind] using layout valid⟩

end PrefixAdd
