import Role
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.MappedVersym SourceRole

private def readFact (x : Except String α) : Except String {a // x = .ok a} :=
  match x with
  | .ok a => .ok ⟨a,rfl⟩
  | .error e => .error e

private def checkFact (p : Prop) [Decidable p] (error : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error error

private theorem readName {x : Except String (Option ByteArray)} (h : x.isOk = true) :
    x = .ok x.toOption.join := by cases x <;> simp_all [Except.isOk, Except.toBool, Except.toOption]

structure Counts (rows : Rows) (f : Format) (read : Nat → Nat → Except String ByteArray)
    (limit d : Nat) where
  bound : Nat
  base : Nat
  source : HashBound rows f read limit d bound base

def counts (rows : Rows) (f : Format) (read : Nat → Nat → Except String ByteArray)
    (limit d : Nat) : Except String (Counts rows f read limit d) := do
  if hs : present rows 4 = true then
    let ⟨addr,a⟩ ← readFact (select rows 4)
    let ⟨header,h⟩ ← readFact (read addr 8)
    let declared := f.read header 4 4
    if hp : present rows 0x6ffffef5 = true then
      let ⟨g,ga⟩ ← readFact (select rows 0x6ffffef5)
      let ⟨b,ge⟩ ← readFact (gnuExportCount f read g limit)
      return ⟨b,max (max d declared) b,.both hs hp a h ga ge⟩
    else
      let ⟨b,se⟩ ← readFact (sysvExportCount f read addr (f.read header 0 4) limit)
      return ⟨b,max (max d declared) b,.sysv hs (by simpa using hp) a h se⟩
  else
    let ⟨hp⟩ ← checkFact (present rows 0x6ffffef5 = true) "missing export hash"
    let ⟨g,ga⟩ ← readFact (select rows 0x6ffffef5)
    let ⟨b,ge⟩ ← readFact (gnuExportCount f read g limit)
    return ⟨b,max d b,.gnu (by simpa using hs) hp ga ge⟩

structure Qualified (v : View) (bs : ByteArray) (ls : List LoadPages) (origin : Nat) where
  bound : Nat
  count : Nat
  table : Table
  sourceHash : ∃ d rows stride demand base, v.mappedDynamic bs ls origin = .ok (d,rows) ∧
    select rows 11 = .ok stride ∧ HashBound rows v.format (v.runtimeBytes (some ls) bs)
      (bs.size/stride) demand bound base
  actual : atRole v bs ls origin = .ok (some table)
  names : table.names.size = count
  bytes : table.indices.size = count*2
  reached : ∀ i < bound, 2*i+1 < table.indices.size ∧ i < table.names.size

def qualifyAt (v : View) (bs : ByteArray) (ls : List LoadPages) (origin : Nat) :
    Except String (Qualified v bs ls origin) := do
  let ⟨(dyn,rows),hd⟩ ← readFact (v.mappedDynamic bs ls origin)
  let ⟨hp⟩ ← checkFact (present rows 0x6ffffff0 = true) "no VERSYM"
  let ⟨ix,hi⟩ ← readFact (uniqueIndex rows (·.1 == 0x6ffffff0) "DT_VERSYM")
  let ⟨syms,hs⟩ ← readFact (select rows 6)
  let ⟨stride,hz⟩ ← readFact (select rows 11)
  let ⟨hf⟩ ← checkFact (stride = v.format.symbol.size) "bad stride"
  let ⟨demands,hr⟩ ← readFact (v.observeRelocationRows bs (some ls) rows
    (fun fmt _ t _ => demandedCount fmt t))
  let read := v.runtimeBytes (some ls) bs
  let c ← counts rows v.format read (bs.size/stride) (demands.foldl max 0)
  let es := associated v syms
  let ⟨hv⟩ ← checkFact (∀ e ∈ es.toList, valid v bs stride e = true) "bad section extent"
  let n := countFrom es.toList stride c.base
  let ⟨fit⟩ ← checkFact (n*stride ≤ bs.size) "bad count"
  let ⟨data,hdata⟩ ← readFact (read syms (n*stride))
  let ⟨(poolAddr,pool),hpool⟩ ← readFact (v.mappedPool bs ls rows)
  let lookup := nameAt v.format data pool stride
  let val := fun i => (lookup i).toOption.join
  let ⟨hnames⟩ ← checkFact (∀ i : Fin n, (lookup i).isOk = true) "unreadable symbol name"
  let ptr := v.format.dynamic.locate .value (dyn+ix*v.format.dynamic.size)
  let ⟨word,hword⟩ ← readFact (v.runtimeOrigin (some ls) bs ptr.pos ptr.len)
  let ⟨addr,ha⟩ ← readFact (select rows 0x6ffffff0)
  let ⟨halign⟩ ← checkFact (addr%2 = 0) "unaligned version words"
  let ⟨raw,hraw⟩ ← readFact (read addr (n*2))
  let table := Table.mk word data ((Array.range n).map val) raw
  have h := atRole_observes v bs ls origin dyn rows ix syms stride c.bound c.base addr poolAddr
    demands data pool raw word val hd hp hi hs hz hf hr c.source
    (fun e he => hv e (Array.mem_toList_iff.mpr he)) n rfl fit hdata hpool
    (fun i hi => readName (hnames ⟨i,by simpa using hi⟩)) hword ha halign hraw
  have facts : atRole v bs ls origin = .ok (some table) ∧ table.names.size = n ∧
      table.indices.size = n*2 ∧ (∀ i < c.bound, 2*i+1 < table.indices.size ∧ i < table.names.size) := by
    obtain ⟨t,a,p,d,names,hn,_,rawEq,hw,_,ret⟩ := h
    have ht : t = table := by
      cases t
      dsimp at p d names rawEq
      simp only [table, p, d, names, rawEq]
    rw [ht] at a hn hw ret
    exact ⟨a,hn,hw,ret⟩
  return ⟨c.bound,n,table,⟨dyn,rows,stride,_,_,hd,hz,c.source⟩,facts.1,facts.2.1,facts.2.2.1,facts.2.2.2⟩

