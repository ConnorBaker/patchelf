import PublicSites
import ReadElection
open Patchelf Elf CLI ClassView StoredNeeded I386Image PoolAppend DirectRelocations I386Relocations
open ImportPlacement PathVersionNeeds VersionSupport.PoolRecords MappedRequirements
namespace PrefixFamily
open Lean in
local macro "sourceRecord" : term => pure (mkIdent (mkPrivateNameCore `ReadElection `PrefixFamily.record))

def selectWindow (a : Captured src) (p : Model) (pages : List LoadPages) (va n : Nat) :
    Except String (PLift (SourceWindow a p pages va n)) := do
  let ⟨raw,h⟩ ← getRead (bytesRead a va n)
  let ⟨new,r⟩ ← sourceRecord p pages va n
  let ⟨e,z⟩ ← demand (new=raw ∧ raw.size=n) "source version window"
  return ⟨⟨raw,h,z,⟨e ▸ r⟩⟩⟩

def symWindows (p : Model) (pages : List LoadPages) (rows : Tags) (pair : Pair) (a : Captured src) (text : ByteArray) :
    Except String (CaptureWindows p pages rows pair a text) := do
  let ⟨addr,sa⟩ ← getRead (dynamicValue rows 6 "ambiguous SYMTAB" "missing SYMTAB")
  let ⟨sz,en⟩ ← getRead (dynamicValue rows 11 "ambiguous SYMENT" "missing SYMENT")
  let ⟨used,len⟩ ← demand ((usesOf p.format pair).isEmpty=false ∧ sz=p.format.symbol.size) "original symbol uses/entry"
  let n := useCount (usesOf p.format pair)*p.format.symbol.size
  let ⟨data,rec⟩ ← sourceRecord p pages addr n
  let ⟨names,sr⟩ ← getRead (StoredRunpath.names p.format data a.x.raw.pool)
  let ⟨width,bound,eq,pool,vers⟩ ← demand (data.size=n ∧ data.size≤p.size ∧ names=a.x.names ∧
      p.move.payload=((StringTable.mk a.x.raw.pool).appendPathBytes text).bytes ∧
      rows.any (·.1 == 0x6ffffff0)=true) "symbol pool append and versions"
  return ⟨addr,data,used,sa,en.trans (congrArg Except.ok len),width,bound,rec,sr.trans (congrArg Except.ok eq),pool,vers⟩

def versionWindows (p : Model) (pages : List LoadPages) (a : Captured src) (role : PathNameRole) :
    Except String (VersionWindows p pages a role) := do
  let r := a.x.raw
  let ⟨same,uses,roots,defs⟩ ← demand (p.format=a.x.v.format ∧ r.uses=role.uses ∧
    PathVersionNeeds.roots r=PathVersionNeeds.roots role ∧ (r.rows.filter (·.1 == 0x6ffffffc)=#[] ∧ role.rows.filter (·.1 == 0x6ffffffc)=#[])) "source version selectors"
  let select := fun k => dynamicValue (PathVersionNeeds.roots r) k "ambiguous import coordinate" "missing import coordinate"
  let ⟨sa,table⟩ ← getRead (select 6)
  let ⟨vr,vread⟩ ← getRead (select 0x6ffffff0)
  let ⟨cells⟩ ← allIn (P:=fun u : Use => SourceWindow a p pages (sa+u.2.2*a.x.v.format.symbol.size) a.x.v.format.symbol.size ∧ SourceWindow a p pages (vr+u.2.2*2) 2) r.uses.toList fun u _ => do
    let ⟨cell⟩ ← selectWindow a p pages (sa+u.2.2*a.x.v.format.symbol.size) a.x.v.format.symbol.size
    let ⟨half⟩ ← selectWindow a p pages (vr+u.2.2*2) 2
    return ⟨cell,half⟩
  let ⟨d,rd⟩ ← getRead (PathVersionNeeds.role src a.x.v r)
  let ⟨u,ru⟩ ← getRead (roleImports src a.x.v a.x.named d)
  let ⟨base,ch⟩ ← getRead (dynamicValue r.rows 0x6ffffffe "ambiguous version root" "missing version root")
  let ⟨root₀,root₁⟩ ← demand (Root r base ∧ Root role base) "source roots"
  let ⟨es,walk⟩ ← getRead (readDemandChain a.x.v src r.layers ⟨r.pool⟩ base)
  let ⟨rights⟩ ← allIn (P:=fun e => ∀ s∈e.reads, (base≤s.pos ∧ s.pos%4=0 ∧ s.pos+16≤256^p.format.word) ∧ SourceWindow a p pages s.pos 16)
    es fun e _ => allIn e.reads fun s _ => do
      let ⟨bounds⟩ ← demand (base≤s.pos ∧ s.pos%4=0 ∧ s.pos+16≤256^p.format.word) "version record bounds"
      let ⟨mem⟩ ← selectWindow a p pages s.pos 16
      return ⟨bounds,mem⟩
  return ⟨same,uses,roots,sa,vr,table,vread,fun u hu => cells u (by simpa only [Array.mem_toList_iff] using hu),
    defs,⟨d,u,rd,ru⟩,base,ch,root₀,root₁,⟨es,walk,rights⟩⟩
end PrefixFamily
