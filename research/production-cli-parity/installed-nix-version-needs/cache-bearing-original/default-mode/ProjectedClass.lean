import ClassDecline
import RelocationOwner
import FittingConversion
open Patchelf Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases ResolutionCache.Projection
open Patchelf.Research Soname SonameAllocation PathPublication
namespace OrdinaryFitting
private def backAt (src : ByteArray) (ws : Words) (v : View) :=
  v.backingWith src.size (Relocations.program src ws v)
private theorem back_eq (valid : Licensed src ws []) (v : View) :
    v.backing (emit src ws) = backAt src ws v := by
  funext a n
  exact planned_backing v _ _ _ (emit_size ..) (fun i _ => Relocations.programRead valid v i) a n
private def rowsWith (back : Nat → Nat → Except String Span) (v : View) (ds : Nat) (rows : Array (Nat × Nat)) : Except String PUnit :=
  forIn rows PUnit.unit fun row _ => do
    let code := row.1
    let value := row.2
    if code == 6 then
      let ix ← uniqueIndex v.sections (fun s => s.kind == 11) "dynamic symbol table"
      let some syms := v.sections[ix]? | throw "symbol section index"
      need (syms.link == ds && syms.addr == value && (← back value syms.file.len) == syms.file)
        "runtime symbol owner differs"
    need (code != 0x6ffffffe && (!verdefTag code || false)) "version-table observers require allocating writer"
    pure (.yield PUnit.unit)


private theorem rowEq (valid : Licensed src ws []) (v : View) (ds rows) :
    rowGate (emit src ws) v ds rows = rowsWith (backAt src ws v) v ds rows := by
  simp only [rowGate,rowsWith,back_eq valid]
  rfl

def directRefs (src : ByteArray) (ws : Words) (valid : Licensed src ws []) (v : View) :
    Except String {xs // runtimeStrings v (emit src ws)=.ok xs} := do
  let ⟨wide⟩ ← demand (v.format.wide=true) "requires ELF64"
  let ⟨i,hi⟩ ← marked (uniqueIndex v.segments (·.kind==2) "runtime DYNAMIC")
  let prog := Relocations.program src ws v i
  let ⟨table,ht⟩ ← marked (backAt src ws v (prog .address) (prog .fileSize))
  let ⟨pos⟩ ← demand ((table.pos == prog .offset)=true) "file origin differs"
  let n ← v.format.rows src table
  let ⟨rows,hr⟩ ← qualifyFields v.format src ws table n.size
  let ⟨a,ha⟩ ← marked (dynamicValue rows 5 coordinate missing)
  let ⟨n,hn⟩ ← marked (dynamicValue rows 10 coordinate missing)
  let ⟨pool,hp⟩ ← marked (backAt src ws v a n)
  let ⟨fr⟩ ← demand (Licensed src ws [pool]) "changed runtime pool"
  let ⟨refs,read⟩ ← marked (refStrings (pool.bytes src) rows)
  have pg : v.i386Pages (emit src ws)=none := by simp [View.i386Pages,View.linuxI386,wide,guard]
  have p := Relocations.programRead valid v i
  return ⟨refs,by simp [runtimeStrings,View.directStringRole,pg,hi,p,back_eq valid,ht,pos,
    need,hr,ha,hn,hp,emit_read fr (by simp : pool∈[pool]),read,bind,Except.bind,pure,Except.pure,prog] at *⟩

def projectedBlock (src : ByteArray) (ws : Words) (valid : Licensed src ws [])
    (c : Conversion (emit src ws) text) : Except String (RowsBlock c) := do
  let ⟨ns,hns⟩ ← stored (c.v.sections[c.v.names]?)
  let ⟨names⟩ ← demand (Licensed src ws [ns.file]) "changed section names"
  let ⟨runtime,read⟩ ← directRefs src ws valid c.v
  let base := c.dyn.file.pos+c.i*c.v.format.dynamic.size
  let tag := field src ws c.v.format c.v.format.dynamic base
  let roles := [c.refs,runtime]
  match gate : rowsWith (backAt src ws c.v) c.v c.ds c.active with
  | .ok _ => throw "active version gate did not decline"
  | .error why =>
    let ⟨ctx⟩ ← demand ((c.old == text)=false ∧ tag .tag=29 ∧ (c.v.section src ".note.nixos.ldcache").isOk=false ∧
      c.dyn.link=c.ds ∧ (c.ds != c.v.names)=true ∧ backAt src ws c.v c.pool.addr c.pool.file.len=.ok c.pool.file ∧
      roles.all (· == c.refs)=true ∧ 0 < tag .value ∧ text.size ≤ c.old.size ∧
      c.v.sections.any (·.kind == 0x6ffffffd)=false) "outside default class gate"
    let ⟨old,mode,note,owner,other,backing,agree,pos,fit,defs⟩ := ctx
    have pg : c.v.i386Pages (emit src ws)=none := by
      have wide := c.wide
      cases h : c.v.i386Pages (emit src ws) <;> simp_all
    have hroles : c.v.stringRoles (emit src ws)=.ok roles := by simp [View.stringRoles,c.refsRead,pg,read,roles,bind,Except.bind,pure,Except.pure]
    return ⟨roles,old,(field_eq valid _ _ _ _).trans mode,by rwa [section_same c.v src ws ns hns names],
      owner,other,by rwa [back_eq valid],hroles,agree,by rwa [field_eq valid],fit,defs,why,(rowEq valid ..).trans gate⟩
end OrdinaryFitting
