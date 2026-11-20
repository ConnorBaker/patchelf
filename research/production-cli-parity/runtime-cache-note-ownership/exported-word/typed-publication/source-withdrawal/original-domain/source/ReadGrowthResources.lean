import GrowthResources
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.Elf.Writer Patchelf.Elf.StoredNeeded Patchelf.CLI VersionSupport VersionSupport.MovedPool
namespace Patchelf.Research.FreshPath
open MappedWire

private def fact (p : Prop) [Decidable p] := demand p "source resource differs"
private def seen (x : Except ε α) := witness x "source acquisition failed"
private def present (x : Option α) := needSome x "missing source component"

private def allIn (P : α → Prop) (get : (x : α) → Except String (PLift (P x))) :
    (xs : List α) → Except String (PLift (∀ x ∈ xs, P x))
  | [] => pure ⟨by simp⟩
  | x::xs => do
    let ⟨head⟩ ← get x
    let ⟨tail⟩ ← allIn P get xs
    return ⟨fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ head) (tail y)⟩

def sourceEdit (src text : ByteArray) (opts : Options) : Except String (SourceEdit src text opts) := do
  let ⟨pe,hp⟩ ← seen (parse src)
  let e := pe.elf
  let ⟨v,hv⟩ ← seen (Adapter.ofElfFile e)
  let ⟨dyn,hd⟩ ← present v.dynamic
  let ⟨pool,ht⟩ ← present e.dynstr
  let ⟨_,hw⟩ ← seen (requirePathPool src e)
  let ⟨nz⟩ ← fact (e.dynstr.any (·.bytes.isEmpty) = false ∧
    (e.dynamic.getD #[]).any (fun r => r.tag == .strsz && r.value == 0) = false)
  let rows := (e.dynamic.getD #[]).filter (·.isRpathish)
  let ⟨row,first⟩ ← present rows[0]?
  let ⟨count⟩ ← fact (rows.size = 1)
  have one : rows = #[row] := by
    apply Array.ext (by simpa using count)
    intro j hj _
    have : j = 0 := by omega
    subst j
    simpa using (getElem?_eq_some_iff.mp first).2
  let ⟨diff⟩ ← fact (((e.dynstr.bind (·.lookup row.value.toNat)) == some text) = false)
  let ⟨mode⟩ ← fact ((row.tag != (if opts.forceRpath then DynTag.rpath else .runpath) &&
    (e.dynstr.bind (·.lookup row.value.toNat)).any (fun old => text.size ≤ old.size)) = false)
  let ⟨noDefs⟩ ← fact (e.sections.any (·.type == Layout.ShType.SHT_GNU_VERDEF) = false)
  let ⟨i,hi⟩ ← present e.dynamicIdx
  let ⟨sec,hs⟩ ← present e.sections[i]?
  let ⟨before,hb⟩ ← seen (refs pool.bytes (slice src (sec.offset.val,sec.encodedSize)))
  let ⟨clear⟩ ← fact ((sizeOwners src e i sec).isEmpty = true)
  let ⟨long⟩ ← fact (((exclusiveSlotAt? src e v row none (some text)).bind Prod.snd).all
    (fun p => decide (p.stop < text.size)) = true)
  return ⟨pe,hp,v,hv,dyn,hd,pool,ht,hw,nz,row,one,diff,mode,noDefs,i,sec,hi,hs,before,hb,clear,long⟩

def headerRead (t : ElfFile) : Except String (HeaderRead t) := do
  let ⟨coh⟩ ← fact t.dynStrszCoherent
  let ⟨apart⟩ ← fact t.spliceRegionsDisjoint
  let f : Format := ⟨true,false⟩
  let ⟨fmt,read⟩ ← seen (identify t.header.write)
  let ⟨eq⟩ ← fact (fmt = f)
  let g := f.field t.header.write f.header 0
  let ⟨fields⟩ ← fact (g .phoff = t.header.phoff.val ∧ g .shoff = t.header.shoff.val ∧
    g .phnum = t.phdrs.size ∧ g .shnum = t.sections.size ∧ g .phentsize = Layout.phdrSize ∧
    g .shentsize = Layout.shdrSize)
  let ⟨v,pv⟩ ← seen (MovedHeaders.projected t)
  let ⟨base⟩ ← fact (v.pht = ⟨t.header.phoff.val,t.phdrs.size*Layout.phdrSize⟩)
  let ⟨width⟩ ← fact (v.segments.size*v.format.program.size ≤ v.pht.len)
  let ⟨ws,worlds⟩ ← seen (phtWorlds v (ph v (phtWire t)) .both)
  let ⟨live⟩ ← fact (!ws.isEmpty = true)
  return ⟨v,ws,coh,apart,read.trans (congrArg Except.ok eq),fields,pv,base,width,worlds,live⟩

private local instance (a b c d : Nat) : Decidable (IntervalDisjoint a b c d) := by
  unfold IntervalDisjoint; infer_instance

def localSection (t : ElfFile) (o : Option Nat) : Except String (LocalSection t o) := do
  let ⟨i,idx⟩ ← present o
  let ⟨hi⟩ ← fact (i < t.sections.size)
  let s := t.sections[i]
  let ⟨backed⟩ ← fact (s.type ≠ Layout.ShType.SHT_NOBITS ∧ s.type ≠ Layout.ShType.SHT_NULL)
  let ⟨apart⟩ ← fact (∀ j : Fin t.sections.size, i ≠ j.val → let other := t.sections[j]
    other.type = Layout.ShType.SHT_NOBITS ∨ other.type = Layout.ShType.SHT_NULL ∨
      IntervalDisjoint other.offset.val (other.offset.val+other.encodedSize) s.offset.val (s.offset.val+s.encodedSize))
  return ⟨⟨i,hi⟩,idx,backed,apart⟩

def watchRead (src : ByteArray) (q : Span) (hdr : HeaderRead t) : Except String (WatchRead src q hdr) := do
  let ⟨w,hw⟩ ← present hdr.ws.head?
  let ⟨pos,page⟩ ← present (pageOrigin w.2.1 q)
  let ⟨nz⟩ ← fact (q.len ≠ 0)
  let ⟨same⟩ ← fact (∀ w ∈ hdr.ws, pageOrigin w.2.1 q = some pos)
  let ⟨fits⟩ ← fact (pos+q.len ≤ encodedFileSize t)
  let owner ← localSection t (payloadAt t pos q.len)
  let ⟨inside⟩ ← fact (owner.sec.offset.val ≤ pos ∧ pos+q.len ≤ owner.sec.offset.val+owner.sec.encodedSize)
  let ⟨old,read⟩ ← seen (Apps.observe src [q])
  let ⟨eq⟩ ← fact (old = hdr.ws.map fun w => (w.1,[owner.sec.writeContent.extract
    (pos-owner.sec.offset.val) (pos-owner.sec.offset.val+q.len)]))
  return ⟨w,pos,hw,page,nz,same,fits,owner,inside,read.trans (congrArg Except.ok eq)⟩

def pairRead (src : ByteArray) (t : ElfFile) (before : PathStrings) (text : ByteArray) (force : Bool)
    (hdr : HeaderRead t) : Except String (PairRead src t before text force) := do
  let ⟨ws,wm⟩ ← seen (electedWorlds src)
  let ⟨live⟩ ← fact (ws ≠ [])
  let ⟨old⟩ ← allIn (fun (w : Nat × List LoadPages × List Nat) => w.2.2 ≠ [] ∧
    ∀ o ∈ w.2.2, ∃ rs, refsAt src w.2.1 o = .ok rs ∧ Retains before rs) (fun w => do
    let ⟨ne⟩ ← fact (w.2.2 ≠ [])
    let ⟨all⟩ ← allIn _ (fun o => do
      let ⟨rs,read⟩ ← seen (refsAt src w.2.1 o)
      let ⟨same⟩ ← fact (rs.withoutPaths = before.withoutPaths)
      return ⟨rs,read,same⟩) w.2.2
    return ⟨ne,all⟩) ws
  let ⟨dyn,dy⟩ ← seen (sectionSource t t.dynamicIdx)
  let ⟨pool,st⟩ ← seen (sectionSource t t.dynstrIdx)
  let ⟨results⟩ ← allIn (fun (w : Nat × List LoadPages × List Nat) => ∃ p,
      plannedRole hdr.v (phtWire t) w.2.1 dyn.1 pool.1 dyn.2.1 pool.2.1 = .ok p ∧
      (w.2.2 ≠ [] ∧ ∀ o ∈ w.2.2, o = hdr.v.pht.pos) ∧
      PrintPath.fromPool p.val.poolBytes p.val.rows = .ok text ∧
      ∃ rs, pathRoleStrings p.val.poolBytes p.val.rows = .ok rs ∧ Retains before rs ∧ Requested text force rs)
    (fun w => do
      let ⟨p,hp⟩ ← seen (plannedRole hdr.v (phtWire t) w.2.1 dyn.1 pool.1 dyn.2.1 pool.2.1)
      let ⟨origins⟩ ← fact (w.2.2 ≠ [] ∧ ∀ o ∈ w.2.2, o = hdr.v.pht.pos)
      let ⟨path,out⟩ ← seen (PrintPath.fromPool p.val.poolBytes p.val.rows)
      let ⟨pathEq⟩ ← fact (path = text)
      let ⟨rs,read⟩ ← seen (pathRoleStrings p.val.poolBytes p.val.rows)
      let ⟨same⟩ ← fact (rs.withoutPaths = before.withoutPaths ∧ MappedPathSet.paths rs = #[(if force then 15 else 29,some text)])
      return ⟨p,hp,origins,out.trans (congrArg Except.ok pathEq),rs,read,same⟩) hdr.ws
  return ⟨⟨ws,wm,live,old⟩,hdr,dyn,pool,dy,st,results⟩

def growthResources (src : ByteArray) (text : String) (opts : Options) (q : Span) :
    Except String (GrowthResources src text opts q) := do
  let s ← sourceEdit src text.toUTF8 opts
  let ⟨new,ns⟩ ← present s.edit.sections[s.i]?
  let t := s.placement
  let pool ← localSection t t.dynstrIdx
  let dyn ← localSection t t.dynamicIdx
  let ⟨linked⟩ ← fact (t.dynstrIdx = some dyn.sec.link.toNat)
  let ⟨rs,read⟩ ← seen (refs pool.sec.writeContent dyn.sec.writeContent)
  let ⟨same⟩ ← fact (rs.withoutPaths = s.before.withoutPaths ∧
      MappedPathSet.paths rs = #[(if opts.forceRpath then 15 else 29,some text.toUTF8)])
  let hdr ← headerRead t
  let mapped ← pairRead src t s.before text.toUTF8 opts.forceRpath hdr
  let app ← watchRead src q mapped.hdr
  return ⟨s,⟨new,ns⟩,pool,dyn,linked,⟨rs,read,same⟩,mapped,app⟩

end Patchelf.Research.FreshPath
