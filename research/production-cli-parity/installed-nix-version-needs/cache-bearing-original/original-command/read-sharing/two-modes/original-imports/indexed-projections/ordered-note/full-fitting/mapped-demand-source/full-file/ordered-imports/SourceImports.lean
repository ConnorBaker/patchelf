import OrderedImports
open Patchelf.Elf ClassView StoredNeeded PathVersionNeeds CacheVersions VersionSupport
open Patchelf.Research.Soname
namespace OrderedImports
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

def windowAt (src : ByteArray) (ws : Words) (v w : View) (r t : PathNameRole) (a n : Nat)
    (license : ∀ z, Except String (PLift (physical src ws z))) : Except String (PLift (Window src ws v w r t a n)) := do
  let ⟨s,dest⟩ ← marked (w.runtimeOrigin (some t.layers) src a n)
  let ⟨old,read⟩ ← marked (v.runtimeBytes (some r.layers) src a n)
  let ⟨same⟩ ← demand (old = s.bytes src) "original symbol or version bytes differ at elected destination"
  let ⟨right⟩ ← license s
  return ⟨s,dest,same ▸ read,right⟩

def cellsAt (src : ByteArray) (ws : Words) (s t : PathNameSource) (r u : PathNameRole)
    (symbols : u.symbols=r.symbols) (license : ∀ z, Except String (PLift (physical src ws z))) : Except String (PLift (Cells src ws s t r u)) := do
  let ⟨shape⟩ ← demand (u.uses=r.uses ∧ roots u=roots r ∧ defRoots r=#[] ∧ defRoots u=#[])
    "changed import observations or local version definitions"
  let ⟨sym,hs⟩ ← marked (dynamicValue (roots r) 6 "ambiguous import coordinate" "missing import coordinate")
  let ⟨ver,hv⟩ ← marked (dynamicValue (roots r) 0x6ffffff0 "ambiguous import coordinate" "missing import coordinate")
  let ns := selectedNames r
  let indices := (r.uses.toList.map (·.2.2)).eraseDups
  let ⟨ok⟩ ← allFacts (P := fun i =>
    (∃ name, ns[i]? = some (some name)) ∧
    Window src ws s.view t.view r u (sym+i*s.view.format.symbol.size) s.view.format.symbol.size ∧
    Window src ws s.view t.view r u (ver+i*2) 2) (fun i => do
      let some ⟨some name,n⟩ := ns[i]?.attach | throw "missing original relocation-selected symbol name"
      let ⟨symbol⟩ ← windowAt src ws s.view t.view r u _ _ license
      let ⟨version⟩ ← windowAt src ws s.view t.view r u _ _ license
      return ⟨⟨name,n⟩,symbol,version⟩) indices
  return ⟨symbols,shape.1,shape.2.1,shape.2.2.1,shape.2.2.2,sym,ver,hs,hv,fun a ha =>
    ok _ (by simpa [indices] using (List.mem_map.mpr ⟨a,by simpa using ha,rfl⟩ : a.2.2 ∈ r.uses.toList.map (·.2.2)))⟩

def symbolWorlds (s : PathNameSource) := s.worlds.map fun (n,rs) => (n,rs.map PathNameRole.symbols)

theorem symbols_of_meaning {s t : PathNameSource} (h : MappedPathSet.normalize t.meaning=MappedPathSet.setMeaning s.meaning text force) :
    symbolWorlds s=symbolWorlds t := congrArg (fun m => m.symbols.2) h.symm

private theorem paired_keys {xs : List α} {ys : List β} {f : α → γ} {g : β → γ}
    (eqn : xs.map f=ys.map g) {a b} (hit : (a,b) ∈ xs.zip ys) : f a=g b := by
  induction xs generalizing ys with
  | nil => simp at hit
  | cons x xs ih =>
    cases ys with
    | nil => simp at hit
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj eqn
      rcases List.mem_cons.mp hit with same | rest
      · cases same; exact head
      · exact ih tail rest

def source (src : ByteArray) (ws : Words) (s t : PathNameSource) (keys : symbolWorlds s=symbolWorlds t) :
    Except String (PLift (Resources src ws s t)) := do
  let ⟨fmt⟩ ← demand (t.view.format.wide=s.view.format.wide ∧ t.view.format.msb=s.view.format.msb) "changed format"
  let license ← licensedCell src ws
  let worlds := s.worlds.zip t.worlds
  let ⟨paired⟩ ← allFacts (P := fun (q : {x // x ∈ worlds}) =>
    q.val.1.1=q.val.2.1 ∧ q.val.1.2.length=q.val.2.2.length ∧
    ∀ r v, (r,v) ∈ q.val.1.2.zip q.val.2.2 → Cells src ws s t r v) (fun ⟨(w,u),hw⟩ => do
      have ⟨page,rows⟩ := Prod.mk.inj (paired_keys keys hw)
      let pairs := w.2.zip u.2
      let ⟨roles⟩ ← allFacts (P := fun q : {x // x ∈ pairs} => Cells src ws s t q.val.1 q.val.2)
        (fun ⟨(r,v),h⟩ => cellsAt src ws s t r v (paired_keys rows h).symm license) pairs.attach
      return ⟨page,by simpa using congrArg List.length rows,fun r v h => roles ⟨(r,v),h⟩ (by simp)⟩) worlds.attach
  return ⟨by cases h : t.view.format; cases j : s.view.format; simp_all,
    by simpa only [symbolWorlds,List.length_map] using congrArg List.length keys,
    fun w u h => paired ⟨(w,u),h⟩ (by simp)⟩
end OrderedImports
#print axioms OrderedImports.source
