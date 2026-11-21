import ImportReadings
open Patchelf Elf CLI ClassView PathVersionNeeds I386Image I386Relocations DirectRelocations
namespace ImportPlacement
abbrev Reading (v : View) (b : ByteArray) (ls : List LoadPages) :=
  ∀ va n : Nat, Except String {raw // v.runtimeBytes (some ls) b va n=.ok raw}

def allIn {P : α → Prop} (xs : List α) (f : ∀ x ∈ xs, Except String (PLift (P x))) :
    Except String (PLift (∀ x ∈ xs, P x)) := do
  match xs with
  | [] => return ⟨by simp⟩
  | x::tail =>
    let ⟨h⟩ ← f x (by simp)
    let ⟨rest⟩ ← allIn tail (fun y hy => f y (List.mem_cons_of_mem _ hy))
    return ⟨fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ h) (rest _)⟩

private theorem useTables (p : Pair) (v : View) (bs : ByteArray) ls rows
    (sel : p.Selected rows) (word : v.format.word=4)
    (a : v.runtimeBytes (some ls) bs p.rel p.plain.size=.ok p.plain)
    (b : v.runtimeBytes (some ls) bs p.plt p.jumps.size=.ok p.jumps)
    (sizes : p.plain.size≠0 ∧ p.plain.size%8=0 ∧ p.jumps.size≠0 ∧ p.jumps.size%8=0) :
    relRead v bs ls rows = .ok (p.sampled.map fun t => i386ImportUses v.format t.1) := by
  have h7 := sel (7,none) (by simp [Pair.coordinates])
  have h17 := sel (17,some p.rel) (by simp [Pair.coordinates])
  have h18 := sel (18,some p.plain.size) (by simp [Pair.coordinates])
  have h19 := sel (19,some 8) (by simp [Pair.coordinates])
  have hcnt := sel (0x6ffffffa,none) (by simp [Pair.coordinates])
  have h23 := sel (23,some p.plt) (by simp [Pair.coordinates])
  have h2 := sel (2,some p.jumps.size) (by simp [Pair.coordinates])
  have h20 := sel (20,some 17) (by simp [Pair.coordinates])
  have h36 := sel (36,none) (by simp [Pair.coordinates])
  unfold relRead View.observeRelocationRows
  dsimp (config := {iota := false}) only
  have key (tag : Nat) :
      View.observeRelocationRows.match_1 (fun _ => Except String (Option Nat)) (rows.filter (·.1 == tag))
        (fun _ => pure none) (fun _ x => pure (some x)) (fun _ => throw "ambiguous runtime relocation coordinate") = coord rows tag := rfl
  simp (config := {iota := false}) only [key]
  simp [List.forIn_cons,h7,h17,h18,h19,hcnt,h23,h2,h20,h36,word,need,
    sizes.1,sizes.2.1,sizes.2.2.1,sizes.2.2.2,a,b,Pair.sampled,bind,Except.bind,pure,Except.pure]

def tablesAt (v : View) (b : ByteArray) (ls : List LoadPages) (rows : Tags) (read : Reading v b ls) :
    Except String {x // relRead v b ls rows=.ok x} := do
  if (← coord rows 23).isNone then
    return ← singleRead v b ls rows read (fun fmt _ t _ => i386ImportUses fmt t) false
  let val := fun k => dynamicValue rows k "many relocation coordinates" "missing"
  let r ← val 17; let nr ← val 18; let j ← val 23; let nj ← val 2
  let ⟨a,ha⟩ ← read r nr; let ⟨c,hc⟩ ← read j nj
  let p : Pair := ⟨r,j,a,c⟩
  let ⟨coords⟩ ← allIn p.coordinates fun k _ => do
    let ⟨x,h⟩ ← getRead (coord rows k.1)
    let ⟨e⟩ ← demand (x=k.2) "unsupported relocation coordinates"
    return ⟨e ▸ h⟩
  let ⟨fit⟩ ← demand (a.size=nr ∧ c.size=nj ∧ v.format.word=4 ∧
    a.size≠0 ∧ a.size%8=0 ∧ c.size≠0 ∧ c.size%8=0) "requires ordinary ELF32 REL and JMPREL"
  return ⟨_,useTables p v b ls rows coords fit.2.2.1 (fit.1.symm ▸ ha) (fit.2.1.symm ▸ hc) fit.2.2.2⟩

structure Context (b : ByteArray) where
  size : Nat
  length : b.size=size
  v : View
  role : PathNameRole
  view : view b=.ok v
  pages : v.i386Pages b=some role.layers
  origin : v.i386ProgramRoles b role.layers=.ok [role.phtOrigin,role.phtOrigin]
  declared : v.dynamicExtents b role.phtOrigin=#[role.extent]
  active : v.activeRuntimeRows b role.extent.pos role.extent.len (some role.layers)=.ok role.rows
  addr : Nat
  pool : v.mappedPool b role.layers role.rows=.ok (addr,role.pool)
  read : Reading v b role.layers

structure Captured (b : ByteArray) where
  x : Inputs b
  read : Reading x.v b x.role.layers

abbrev PlainSource := Array Use × Array (Option ByteArray) × ByteArray × Nat

def plainUses (source : PlainSource) : I386PlainUses :=
  let (uses,names,table,n) := source
  uses.map fun u => (u,names[u.2.2]?.join,table.extract (u.2.2*n) (u.2.2*n+n))

def twicePlain (data : PlainSource) : Packet :=
  List.replicate 2 ([],Sum.inl (plainUses data))

def Context.capture (c : Context b) :
    Except String (Sum {s // i386Imports b=.ok (twicePlain s)} (Captured b)) := do
  let r := c.role
  let ⟨ts,ht⟩ ← tablesAt c.v b r.layers r.rows c.read
  let uses := ts.flatten
  let ⟨on⟩ ← demand (uses.isEmpty=false) "requires active use"
  let ⟨sa,hs⟩ ← getRead (dynamicValue r.rows 6 "ambiguous SYMTAB" "missing SYMTAB")
  let ⟨n,hn⟩ ← getRead (dynamicValue r.rows 11 "ambiguous SYMENT" "missing SYMENT")
  let ⟨sz⟩ ← demand (n=c.v.format.symbol.size ∧ useCount uses*n≤c.size) "invalid symbol extent"
  let ⟨raw,read⟩ ← c.read sa (useCount uses*n)
  let ⟨names,h⟩ ← getRead (StoredRunpath.names c.v.format raw r.pool)
  have captured : i386ImportAt b c.v r.layers r.phtOrigin =
      i386ImportMeaning b c.v {r with symbols := #[], strings := #[], uses} := by
    unfold i386ImportAt
    rw [c.declared]
    have singleton {α : Sort _} (a : Span) (yes : Span → α) (no : Array Span → α) :
        CLI.i386ImportAt.match_1 (fun _ => α) #[a] yes no = yes a := rfl
    rw [singleton]; dsimp only [relRead] at ht
    simp [r,uses,c.active,ht,c.pool,bind,Except.bind]
  let observed := {r with symbols := #[], strings := #[], uses}
  have fits : useCount uses*c.v.format.symbol.size ≤ b.size := by simpa [c.length,←sz.1] using sz.2
  have tab : c.v.runtimeBytes (some r.layers) b sa
      (uses.foldl (fun n u => max n (u.2.2+1)) 0*c.v.format.symbol.size)=.ok raw := by
    simpa only [useCount,sz.1] using read
  if ver : r.rows.any (·.1 == 0x6ffffff0) = false then
    let ⟨absent⟩ ← demand ((r.rows.filter (·.1 == 0x6ffffffe)).isEmpty=true ∧
      r.rows.any (·.1 == 0x6ffffffc)=false) "requires absent runtime version declarations"
    have req : PathVersionNeeds.role b c.v observed=.ok [] := by
      simp [PathVersionNeeds.role,MappedRequirements.demandRows,observed,absent.1,bind,Except.bind,pure,Except.pure]
    let data : PlainSource := (uses,names,raw,c.v.format.symbol.size)
    have named : i386ImportMeaning b c.v observed = .ok ([],Sum.inl (plainUses data)) := by
      simp [i386ImportMeaning,req,observed,on,hs,hn,sz.1,need,(show uses.foldl (fun n u => max n (u.2.2+1)) 0 * _ ≤ _ from fits),tab,h,ver,absent.2,plainUses,data,i386Startup,
        bind,Except.bind,pure,Except.pure]
    return .inl ⟨data,by
      simp [i386Imports,c.view,c.pages,c.origin,List.mapM_cons,captured,named,observed,r,twicePlain,
        bind,Except.bind,pure,Except.pure]⟩
  else
    have verOn : r.rows.any (·.1 == 0x6ffffff0)=true := by simpa using ver
    return .inr ⟨⟨c.v,observed,names,by
      intro d imports demands selected
      have named : i386ImportMeaning b c.v observed = .ok (i386Startup d,Sum.inr imports) := by
        dsimp only [observed] at demands selected
        simp [i386ImportMeaning,observed,demands,on,hs,hn,sz.1,need,(show uses.foldl (fun n u => max n (u.2.2+1)) 0 * _ ≤ _ from fits),tab,h,verOn,selected,bind,Except.bind,pure,Except.pure]
      simp [i386Imports,c.view,c.pages,c.origin,List.mapM_cons,captured,named,observed,r,bind,Except.bind,pure,Except.pure]⟩,c.read⟩
end ImportPlacement
