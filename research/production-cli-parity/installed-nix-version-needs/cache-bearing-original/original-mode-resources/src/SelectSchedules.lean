import FixedSchedules
import PairedWorlds
import LinkedPair
import ForceRoleJudge
open Patchelf.Elf ClassView StoredNeeded RuntimePathStop NameWalk MappedPathSet
open Patchelf.Research Soname CacheRoles
namespace CacheRoleMode
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq
deriving instance DecidableEq for LoadPages

private def judge (text : ByteArray) : LinkedAdmission text :=
  fun rows pool refs next fresh found oldRead newRead => do
    let ⟨changed⟩ ← demand (next=rows.map ForceRole.toRpath) "fitting changed a retained DYNAMIC row"
    let ⟨effects⟩ ← ForceRole.certify pool fresh text rows
    return ⟨by subst next; exact effects refs found oldRead newRead⟩

def selectSchedules (src text : ByteArray) (xs ys : Words) (v : View)
    (lx : Licensed src xs []) (ly : Licensed src ys []) (vx : view (emit src xs)=.ok v) (vy : view (emit src ys)=.ok v)
    : Except String ((s : PathNameSource) × (t : PathNameSource) × PLift (pathNameSource (emit src xs)=.ok (some s) ∧
      pathNameSource (emit src ys)=.ok (some t) ∧ normalize t.meaning=setMeaning s.meaning text true ∧ policies t=policies s)) := do
  let ⟨before,hb⟩ ← fixedAt src xs v lx vx
  let ⟨after,ha⟩ ← fixedAt src ys v ly vy
  let ⟨order⟩ ← demand (after=before) "fitting changed ordered PHT selections"
  let ⟨dynamic⟩ ← demand (v.segments.any (·.kind == 2)=true) "no selected DYNAMIC"
  let f := judge text
  let link ← linkedPair src text xs ys v f
  let worlds ← pairedWorlds src text xs ys v lx ly before fun _ _ u z =>
    f u.rows u.pool u.refs z.rows z.pool z.refs u.strings z.strings
  let a : PathNameSource := ⟨v,link.old.2,link.old.1,worlds.left⟩
  let b : PathNameSource := ⟨v,link.fresh.2,link.fresh.1,worlds.right⟩
  return ⟨a,b,⟨readSource hb.format hb.activeFile hb.viewOK dynamic link.oldRead hb.worlds worlds.before,
    readSource ha.format ha.activeFile ha.viewOK dynamic link.freshRead (order ▸ ha.worlds) worlds.after,
    RoleOutcome.effects link.symbols link.roles worlds.agrees⟩⟩
end CacheRoleMode
#print axioms CacheRoleMode.selectSchedules
