import ImportChains
open Patchelf Elf CLI ClassView PathVersionNeeds I386Image PoolAppend
namespace ImportPlacement
deriving instance DecidableEq for Format

def same (a : Captured old) (b : Captured new) (text : ByteArray) (larger : old.size≤new.size) :
    Except String {r : Packet // i386Imports old=.ok r ∧ i386Imports new=.ok r} := do
  let x := a.x
  let y := b.x
  let r := x.named
  let t := y.named
  let ⟨f⟩ ← demand (y.v.format=x.v.format) "file format changed"
  let ⟨e⟩ ← demand (r.symbols=t.symbols ∧ r.uses=t.uses ∧ roots r=roots t) "selected names, relocation uses or version pointers changed"
  let select := fun n => dynamicValue (roots r) n "ambiguous import coordinate" "missing import coordinate"
  let ⟨sym,hs⟩ ← getRead (select 6)
  let ⟨ver,hv⟩ ← getRead (select 0x6ffffff0)
  let ⟨cells⟩ ← allIn (P:=fun u : Use =>
    y.v.runtimeBytes (some t.layers) new (sym+u.2.2*x.v.format.symbol.size) x.v.format.symbol.size =
      x.v.runtimeBytes (some r.layers) old (sym+u.2.2*x.v.format.symbol.size) x.v.format.symbol.size ∧
    y.v.runtimeBytes (some t.layers) new (ver+u.2.2*2) 2 =
      x.v.runtimeBytes (some r.layers) old (ver+u.2.2*2) 2) r.uses.toList fun u _ => do
    let ⟨symbol⟩ ← equalRead a b (sym+u.2.2*x.v.format.symbol.size) x.v.format.symbol.size
    let ⟨version⟩ ← equalRead a b (ver+u.2.2*2) 2
    return ⟨symbol,version⟩
  let ⟨defs⟩ ← demand (r.rows.filter (·.1 == 0x6ffffffc) = #[] ∧
    t.rows.filter (·.1 == 0x6ffffffc) = #[]) "requires no local version definitions"
  let ⟨d,hd⟩ ← getRead (PathVersionNeeds.role old x.v x.raw)
  let ⟨u,hu⟩ ← getRead (roleImports old x.v r d)
  let ⟨hd'⟩ ← chains a b text f larger
  have hi := role_frame old new x.v y.v r t d f e.1.symm e.2.1.symm e.2.2.symm sym ver hs hv
    (fun u h => (cells u (by simpa using h)).1) (fun u h => (cells u (by simpa using h)).2)
    ((local_absent _ _ _ defs.2).trans (local_absent _ _ _ defs.1).symm)
  return ⟨_,x.result _ _ hd hu,y.result _ _ (hd'.trans hd) (hi.trans hu)⟩

def fromOriginal (src text : ByteArray) (a : Sum {s // i386Imports src=.ok (twicePlain s)} (Captured src)) (p : Model) (rows : Tags) (frame : p.Frame) (g : Geometry p) (active : p.v.activeRuntimeRows p.out g.ext.pos g.ext.len (some g.pages)=.ok rows) :
    Except String {r : Packet // i386Imports src=.ok r ∧ i386Imports p.out=.ok r} := do
  let b ← (← predicted p rows frame g active).capture
  let ⟨sz⟩ ← demand (src.size≤p.size) "projected image shrank"
  have ok : src.size≤p.out.size := by rw [placed_size _ _ frame.install]; exact sz
  match a, b with
  | .inr x, .inr y => same x y text ok
  | .inl ⟨x,hx⟩, .inl ⟨y,hy⟩ =>
    let ⟨kept⟩ ← demand (x=y) "unversioned relocation uses or symbol prefix changed"
    return ⟨_,hx,kept ▸ hy⟩
  | _, _ => throw "import versioning changed"

end ImportPlacement
#print axioms ImportPlacement.fromOriginal
