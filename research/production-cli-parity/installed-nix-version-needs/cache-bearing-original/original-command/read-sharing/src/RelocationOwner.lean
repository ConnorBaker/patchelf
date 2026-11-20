import ShiftedRelocations
import PhysicalOwners
import CacheProjection
import Certify
import PathScalarRecords
open Patchelf Patchelf.Elf ClassView StoredNeeded
namespace Patchelf.Elf.ResolutionCache.Phases.Relocations
open DirectRelocations Patchelf.Research.SonameAllocation Patchelf.Research.PathPublication
open Projection
def program (src : ByteArray) (ws : Words) (v : View) (i : Nat) :=
  field src ws v.format v.format.program (v.phBase i)
theorem programRead (ok : Licensed src ws []) (v : View) (i : Nat) :
    v.format.field (emit src ws) v.format.program (v.phBase i)=program src ws v i :=
  funext (field_eq ok _ _ _)
def payload (src : ByteArray) (ws : Words) (a b : View) (rows : Rows) (p : Nat × Nat)
    (valid : Licensed src ws []) : Except String (PLift (∀ va n,
      coord rows p.1=.ok (some va) → required rows p.2=.ok n → n≠0 →
      a.runtimeBytes none src va n = b.runtimeBytes none (emit src ws) va n)) := do
  let ⟨opt,hopt⟩ ← marked (coord rows p.1)
  match opt with
  | none => return ⟨by intro va _ hv; simp [hopt] at hv⟩
  | some va =>
    let ⟨n,hn⟩ ← marked (required rows p.2)
    if z : n=0 then return ⟨by intro _ _ _ eq ne; exact False.elim (ne ((Except.ok.inj (eq.symm.trans hn)).trans z))⟩
    let ⟨s,read⟩ ← marked (a.backing src va n)
    let ⟨t,read'⟩ ← marked (b.backingWith src.size (program src ws b) va n)
    let ⟨same⟩ ← Patchelf.Research.Soname.demand (s=t ∧ Licensed src ws [s]) "changed mapped relocation bytes"
    have phys := (planned_backing b (emit src ws) src.size _ (emit_size ..) (fun i _ => programRead valid b i) va n).trans read'
    return ⟨by
      intro va' n' hva hn' _
      obtain rfl := Option.some.inj (Except.ok.inj (hopt.symm.trans hva))
      obtain rfl := Except.ok.inj (hn.symm.trans hn')
      simp only [View.runtimeBytes,View.runtimeOrigin,read,phys,bind,Except.bind,pure,Except.pure]
      rw [←same.1,emit_read same.2 (by simp)]⟩

def observedPair (src : ByteArray) (ws : Words) (a b : View)
    (orig : view src=.ok a) (fresh : view (emit src ws)=.ok b) (valid : Licensed src ws []) :
    Except String (PLift (∃ fmt tbl, relocationViews src View.i386ProgramRoles sample = .ok (fmt,[tbl]) ∧
      relocationViews (emit src ws) View.i386ProgramRoles sample = .ok (fmt,[tbl]))) := do
  let ⟨format⟩ ← Patchelf.Research.Soname.demand (a.format=b.format ∧ a.format.wide=true) "not shared ELF64 format"
  let ext := a.dynamicExtents src a.pht.pos
  let some e := ext[0]? | throw "no original direct DYNAMIC"
  let ds := declaredDynamics b.segments.size (program src ws b)
  let ⟨shape⟩ ← Patchelf.Research.Soname.demand (ext=#[e] ∧ ds=#[e] ∧ e.len≠0) "changed sole direct DYNAMIC extent"
  let size := e.len/a.format.dynamic.size*a.format.dynamic.size
  let ⟨u,oldBack⟩ ← marked (a.backing src e.pos size)
  let ⟨z,newBack⟩ ← marked (b.backingWith src.size (program src ws b) e.pos size)
  let ⟨rows,old⟩ ← marked (a.format.rows src u)
  let ⟨projected,newRows⟩ ← qualifyFields b.format src ws z rows.size
  let ⟨same⟩ ← Patchelf.Research.Soname.demand ((tags.all fun k =>
    rows.filter (·.1 == k) == projected.filter (·.1 == k))=true) "changed relocation coordinates"
  have coordinates (k) (mem : k ∈ tags) : coord rows k = coord projected k := by
    have equal := eq_of_beq (List.all_eq_true.mp same k mem)
    unfold coord
    rw [equal]
  let ⟨spans⟩ ← VersionSupport.allFacts (fun p => payload src ws a b rows p valid) roles
  let ⟨tables,hTables⟩ ← marked (a.observeRelocationRows src none rows sample)
  have fields := fun i (_ : i<b.segments.size) => programRead valid b i
  have newExt := (planned_extents b (emit src ws) _ fields).trans shape.2.1
  have backed := (planned_backing b (emit src ws) src.size _ (emit_size ..) fields e.pos size).trans newBack
  have oldAct : a.activeRuntimeRows src e.pos e.len none = .ok rows := by
    dsimp [size] at oldBack
    simp only [View.activeRuntimeRows,View.runtimeOrigin,oldBack,old,bind,Except.bind,pure,Except.pure]
  have newAct : b.activeRuntimeRows (emit src ws) e.pos e.len none = .ok projected := by
    dsimp [size] at backed
    rw [format.1] at backed
    simp only [View.activeRuntimeRows,View.runtimeOrigin,backed,newRows,bind,Except.bind,pure,Except.pure]
  have oldMode : a.i386Pages src = none := by simp [View.i386Pages,View.linuxI386,format.2,guard]
  have newMode : b.i386Pages (emit src ws) = none := by simp [View.i386Pages,View.linuxI386,←format.1,format.2,guard]
  have eq := observe a b src (emit src ws) rows format.1 (by
    intro va n h; obtain ⟨p,mem,addr,len,nonzero⟩ := h; exact spans p mem va n addr len nonzero)
  have first := direct a src e rows orig oldMode shape.1 shape.2.2 oldAct hTables
  have newRowsEq := DirectRelocations.observe_eq b (emit src ws) (emit src ws) rows projected
    sample coordinates (fun _ _ _ => rfl)
  have second := direct b (emit src ws) e projected fresh newMode newExt shape.2.2 newAct
    ((eq.trans newRowsEq).symm.trans hTables)
  return ⟨a.format,tables,first,by simpa only [format.1] using second⟩

def observed (src : ByteArray) (ws : Words) (a b : View)
    (orig : view src=.ok a) (fresh : view (emit src ws)=.ok b) (valid : Licensed src ws []) :
    Except String (PLift (relocationViews src View.i386ProgramRoles sample =
      relocationViews (emit src ws) View.i386ProgramRoles sample)) :=
  (observedPair src ws a b orig fresh valid).map fun h => ⟨by obtain ⟨_,_,left,right⟩ := h.down; exact left.trans right.symm⟩
end Patchelf.Elf.ResolutionCache.Phases.Relocations
