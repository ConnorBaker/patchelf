import SlotAction
open Patchelf Elf CLI ClassView PathVersionNeeds StoredNeeded
namespace Mixed

/-- The ordinary import observes the same fields after changing only its selected provider. -/
def SourceEffect (ps : List Names) (f : Format) (ordinal : Nat) (symbols : Array (Option ByteArray))
    (data ver : ByteArray) (provider : ByteArray) (rev : Nat) (aux : List Aux) : Prop :=
  let read := fun own => imported f symbols (slotMap [(own,rev,aux)]) ordinal data (fun _ => .ok ver)
  ∃ idx before after r, read provider = .ok (some idx,before) ∧
    read (rename ps provider) = .ok (some idx,after) ∧ before.binding = .imported r ∧
    r.provider = provider ∧ after = {before with binding := .imported {r with provider := rename ps provider}}

/-- Certify a global undefined import using source-selected rows alone. The
    two computations read the same original symbol and version word. -/
def RoleSource (src : ByteArray) (ps : List Names) (v : View) (ls : List LoadPages) (origin : Nat) : Prop :=
  ∃ extent rows tabs poolAddr useRole kind i syms verAddr pool data table ver provider rev aux,
      v.dynamicExtents src origin = #[extent] ∧
      v.activeRuntimeRows src extent.pos extent.len (some ls) = .ok rows ∧
      v.observeRelocationRows src (some ls) rows (fun f _ t _ => i386ImportUses f t) false = .ok tabs ∧
      tabs.flatten = #[(useRole,kind,i)] ∧
      v.mappedPool src ls rows = .ok (poolAddr,pool) ∧
      PathVersionNeeds.role src v ⟨extent,origin,ls,rows,pool,#[],#[],tabs.flatten⟩ =
        .ok [(provider,rev,aux)] ∧
      dynamicValue rows 6 "ambiguous SYMTAB" "missing SYMTAB" = .ok syms ∧
      dynamicValue rows 0x6ffffff0 "ambiguous VERSYM" "missing VERSYM" = .ok verAddr ∧
      v.runtimeBytes (some ls) src (syms+i*v.format.symbol.size) v.format.symbol.size = .ok data ∧
      v.runtimeBytes (some ls) src (verAddr+2*i) 2 = .ok ver ∧
      v.runtimeBytes (some ls) src syms ((i+1)*v.format.symbol.size) = .ok table ∧
      ∃ ns, StoredRunpath.names v.format table pool = .ok ns ∧
      SourceEffect ps v.format i ns data ver provider rev aux

def sourceRole (src : ByteArray) (ps : List Names) (v : View) (ls : List LoadPages) (origin : Nat) :
    Except String (PLift (RoleSource src ps v ls origin)) := do
  let ⟨extents,he⟩ ← marked (pure (v.dynamicExtents src origin) : Except String _)
  let #[extent] := extents | throw "expected DYNAMIC"
  let ⟨rows,hrows⟩ ← marked <| v.activeRuntimeRows src extent.pos extent.len (some ls)
  let ⟨tabs,htabs⟩ ← marked <| v.observeRelocationRows src (some ls) rows (fun f _ t _ => i386ImportUses f t) false
  let ⟨us,hus⟩ ← marked (pure tabs.flatten : Except String _)
  let #[(useRole,kind,i)] := us | throw "requires one import per role"
  let ⟨(poolAddr,pool),hpool⟩ ← marked (v.mappedPool src ls rows)
  let r : PathNameRole := ⟨extent,origin,ls,rows,pool,#[],#[],tabs.flatten⟩
  let ⟨demands,hrole⟩ ← marked (PathVersionNeeds.role src v r)
  let [(provider,rev,[(h1,f1,i1,n1),(h2,f2,i2,n2)])] := demands
    | throw "requires one provider and two requirements"
  let ⟨syms,hsyms⟩ ← marked <| dynamicValue rows 6 "ambiguous SYMTAB" "missing SYMTAB"
  let stride ← dynamicValue rows 11 "ambiguous SYMENT" "missing SYMENT"
  let hs ← if h : stride = v.format.symbol.size then pure (PLift.up h) else throw "invalid symbol stride"
  let ⟨address,haddress⟩ ← marked <| dynamicValue rows 0x6ffffff0 "ambiguous VERSYM" "missing VERSYM"
  let f := v.format
  let read := v.runtimeBytes (some ls) src
  let ⟨table,ht⟩ ← marked <| read syms ((i+1)*stride)
  let ⟨symbols,hnames⟩ ← marked <| StoredRunpath.names f table pool
  let ⟨data,hd⟩ ← marked <| read (syms+i*stride) stride
  let ⟨ver,hv⟩ ← marked <| read (address+2*i) 2
  match hn : symbols[i]? with
  | some (some n) =>
    if hk : f.read ver 0 2 = i1 ∧ (i1 &&& 0x7fff) ≠ (i2 &&& 0x7fff) ∧
        f.field data f.symbol 0 .link = 0 ∧ (f.field data f.symbol 0 .info)%16 ≤ 2 ∧
        (f.field data f.symbol 0 .info)/16 = 1 ∧ (f.field data f.symbol 0 .flags)%4 = 0 ∧
        1 < i1 &&& 0x7fff ∧ h1 ≠ 0 then
      have _cert := source_use f symbols i data ver n provider n1 n2 ps rev h1 f1 i1 h2 f2 i2 hn
        hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2.1 hk.2.2.2.2.2.2.1 hk.2.2.2.2.2.2.2
      return ⟨by
        obtain ⟨before,after,hb,ha,_,hreq,eq⟩ := _cert
        refine ⟨extent,rows,tabs,poolAddr,useRole,kind,i,syms,address,pool,data,table,ver,provider,rev,_,
          Except.ok.inj he,hrows,htabs,Except.ok.inj hus,hpool,hrole,hsyms,haddress,?_,hv,?_,symbols,hnames,
          _,before,after,_,hb,ha,hreq,rfl,eq⟩
        · simpa only [←hs.down] using hd
        · simpa only [←hs.down] using ht⟩
    else throw "outside first ordinary import profile"
  | _ => throw "missing import name"

def sourceRoles (src : ByteArray) (ps : List Names) (v : View) (ls : List LoadPages)
    (os : List Nat) : Except String (PLift (∀ o ∈ os, RoleSource src ps v ls o)) := do
  match os with
  | [] => return ⟨by simp⟩
  | k::ks =>
    let ⟨first⟩ ← sourceRole src ps v ls k
    let ⟨rest⟩ ← sourceRoles src ps v ls ks
    return ⟨fun o h => (List.mem_cons.mp h).elim (fun e => e ▸ first) (rest o)⟩
end Mixed
