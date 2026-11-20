module
public import Patchelf.Elf.MappedRequirements
public import Patchelf.Elf.PathSymbolNames
@[expose] public section
namespace Patchelf.Elf.ClassView.PathVersionNeeds
open StoredNeeded

/-- Coordinates and record packing are acquisition resources; these are demands. -/
abbrev Demand := ByteArray × Nat × List (Nat × Nat × Nat × ByteArray)
def demand (provider : ByteArray) (req : Nat × List Auxiliary) : Demand :=
  (provider,req.1,req.2.map fun (hash,flags,index,names) => (hash,flags,index,names.1))

/-- Each section uses its own declared parent count and numerically linked pool. -/
def sections (src : ByteArray) (v : View) : Except String (List (List Demand)) := do
  let f := v.format
  let mut result := []
  for (sec,i) in v.sections.zipIdx do
    if sec.kind != 0x6ffffffe then continue
    let some pool := v.sections[sec.link]? | throw "missing section VERNEED pool"
    need (sec.file.within src.size && pool.kind == 3 && pool.file.within src.size)
      "invalid section VERNEED extent or pool"
    let count := f.field src f.sectionTable (v.shBase i) .info
    need (count ≤ sec.file.len/16) "section VERNEED count exceeds extent"
    let (words,_) ← (StoredNeeded.versions f sec.file sec.file.pos count).run src
    let strings : StringTable := ⟨pool.file.bytes src⟩
    let demands ← words.mapM fun word => do
      let some provider := strings.lookup (f.read src word.pos word.len)
        | throw "invalid section VERNEED provider"
      let (req,_) ← (StoredNeeded.requirement f sec.file ⟨true,word,strings,strings⟩).run src
      pure (demand provider req)
    result := result ++ [demands]
  return result

/-- Runtime parent chains follow actual vn_next even when DT_VERNEEDNUM is zero,
matching the existing foreign-NEEDED reader. Aux count/link agreement is checked. -/
def role (src : ByteArray) (v : View) (r : PathNameRole) : Except String (List Demand) := do
  let entries ← MappedRequirements.demandRows v src r.layers r.rows r.pool
  return entries.map fun e => demand e.provider e.requirement

abbrev Meaning := List (List Demand) × List (Nat × List (List Demand))
def atSource (src : ByteArray) (s : PathNameSource) : Except String Meaning := do
  let linked ← sections src s.view
  let worlds ← s.worlds.mapM fun (page,roles) => do
    return (page,← roles.mapM (role src s.view))
  return (linked,worlds)

def check (src : ByteArray) (s : PathNameSource) (out : ByteArray) (target : PathNameSource) :
    Except String Unit := do
  if out == src then return
  need ((← atSource src s) == (← atSource out target)) "retained version requirements changed"

/-- Apply a compound command's simultaneous substitution to each original provider.
All ordered auxiliary requirements and every mapping remain observable. -/
def providers (pairs : List Names) (source : Meaning) : Meaning :=
  let entries := List.map fun (d : Demand) => (StoredNeeded.rename pairs d.1, d.2)
  (source.1.map entries, source.2.map fun (page,roles) => (page, roles.map entries))

def checkAfter (src : ByteArray) (s : PathNameSource) (out : ByteArray) (target : PathNameSource)
    (pairs : List Names) : Except String Unit := do
  if pairs.all (fun (old,new) => old == new) then return ← check src s out target
  let original ← atSource src s
  let observed ← if src == out then pure original else atSource out target
  need (providers pairs original == observed) "published version requirements differ from requested replacements"

theorem check_identity (src : ByteArray) (s target : PathNameSource) :
    check src s src target = .ok () := by
  have same : (src == src) = true := by
    change (src.data == src.data) = true
    exact beq_self_eq_true _
  simp only [check,same,if_true]; rfl
end Patchelf.Elf.ClassView.PathVersionNeeds
