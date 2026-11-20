module
public import Patchelf.Elf.MappedVersym
@[expose] public section
namespace Patchelf.Elf.ClassView

/-- Independent acquisition bounds. Only a SysV nchain is a declared cardinality.
The other fields are leading intervals sufficient to cover the selected uses. -/
structure RuntimeNameCounts64 where
  sysvDeclared : Option Nat
  sysvExports : Option Nat
  gnuExports : Option Nat
  rela : Nat
  jmprel : Nat
  uses : Array (Nat × Nat × Nat) := #[]
  deriving Repr, BEq

/-- An ELF64 RELA has three 64-bit words. The upper half of the second is the
symbol ordinal. NONE (including the LP64 spelling 256), RELATIVE and IRELATIVE
do not take a named symbol as an input. Other nonzero symbols are included
conservatively; this acquisition does not evaluate the relocation's result. -/
def relaNameUses64 (f : Format) (records : ByteArray) (role : Nat) (collect : Bool) := Id.run do
  let mut bound := 0
  let mut uses := #[]
  for i in [:records.size / 24] do
    let info := f.read records (i*24+8) 8
    let kind := info % 2^32
    let sym := info >>> 32
    if sym != 0 && !([0,256,1027,1032] : List Nat).contains kind then
      bound := max bound (sym+1)
      if collect then uses := uses.push (role,kind,sym)
  return (bound,uses)

def relaNameBound64 (f : Format) (records : ByteArray) : Nat :=
  (relaNameUses64 f records 0 false).1

def View.runtimeNameCounts64 (v : View) (bs : ByteArray) (layers : List LoadPages)
    (rows : Array (Nat × Nat)) : Except String RuntimeNameCounts64 := do
  let f := v.format
  need (f.wide && f.field bs f.header 0 .machine == 183) "expected AArch64 ELF64 symbol demands"
  need (!rows.any (fun r => ([17,18,19,0x6000000f,0x60000010,0x60000011,0x60000012] : List Nat).contains r.1))
    "unsupported AArch64 relocation encoding"
  let read := v.runtimeBytes (some layers) bs
  let select := fun tag => dynamicValue rows tag "runtime symbol-count coordinate" "missing runtime symbol-count coordinate"
  let limit := bs.size / f.symbol.size
  let (declared,sysv) ← if rows.any (·.1 == 4) then do
    let addr ← select 4
    let h ← read addr 8
    let n := f.read h 4 4
    need (n ≤ limit) "invalid declared runtime symbol count"
    let reachable ← MappedVersym.sysvExportCount f read addr (f.read h 0 4) limit
    pure (some n, some reachable)
  else pure (none,none)
  let gnu ← if rows.any (·.1 == 0x6ffffef5) then do
    let (n,_) ← MappedVersym.gnuLookup f read (← select 0x6ffffef5) limit f.word
    pure (some n)
  else pure none
  if rows.any (·.1 == 23) then need ((← select 20) == 7) "expected AArch64 PLT RELA"
  let collect := rows.any (·.1 == 0x6ffffff0)
  let tables ← v.observeRelocationRows bs (some layers) rows (fun fmt _ t _ =>
    (t.role, if t.kind == 7 then relaNameUses64 fmt t.records t.role collect else (0,#[]))) false
  let bound := fun tag => tables.foldl (fun n t => if t.1 == tag then max n t.2.1 else n) 0
  let main := bound 7
  let plt := bound 23
  need (max main plt ≤ limit) "invalid relocation symbol ordinal"
  return ⟨declared,sysv,gnu,main,plt,tables.foldl (fun acc t => acc ++ t.2.2) #[]⟩

end Patchelf.Elf.ClassView
