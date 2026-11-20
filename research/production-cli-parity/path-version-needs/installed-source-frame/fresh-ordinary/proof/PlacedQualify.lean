import PlacedMapped
import Patchelf.Elf.PrintedRunpath
namespace Patchelf.Research.MappedWire
open Elf Elf.ClassView Elf.Encoder Elf.Writer Elf.StoredNeeded VersionSupport
deriving instance DecidableEq for Span
deriving instance DecidableEq for Format
private def checkFact (p : Prop) [Decidable p] (why : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error why

def sectionSource (t : ElfFile) (k : Option Nat) : Except String
    ((s : Span) × (bs : ByteArray) × SectionWindow t s bs) := do
  let some i := k | throw "missing section index"
  if hi : i < t.sections.size then
    let obj := t.sections[i]
    let ⟨valid⟩ ← checkFact (obj.type ≠ Layout.ShType.SHT_NOBITS ∧ obj.type ≠ Layout.ShType.SHT_NULL) "unbacked section"
    return ⟨⟨obj.offset.val,obj.encodedSize⟩,obj.writeContent,⟨i,hi⟩,rfl,rfl,valid.1,valid.2⟩
  else throw "missing section"

def plannedRole (v : View) (wire : ByteArray) (ls : List LoadPages) (d s : Span)
    (db sb : ByteArray) : Except String {p : Plan v wire ls //
      p.dynamic = d ∧ p.dynBytes = db ∧ p.pool = s ∧ p.poolBytes = sb} := do
  let es := extents v wire
  let some e := es[0]? | throw "missing DYNAMIC"
  let ⟨one⟩ ← checkFact (es = #[e]) "multiple DYNAMIC"
  let ⟨dep⟩ ← checkFact (e.len/v.format.dynamic.size*v.format.dynamic.size = d.len) "DYNAMIC length"
  let ⟨dm⟩ ← checkFact (pageOrigin ls ⟨e.pos,d.len⟩ = some d.pos) "DYNAMIC origin"
  let rs ← v.format.rows db ⟨0,db.size⟩
  let ⟨addr,tag⟩ ← marked (dynamicValue rs 5 "runtime string-table coordinate" "missing tag")
  let ⟨len,lenTag⟩ ← marked (dynamicValue rs 10 "runtime string-table coordinate" "missing tag")
  let ⟨leq⟩ ← checkFact (len = s.len) "pool length"
  let ⟨pm⟩ ← checkFact (pageOrigin ls ⟨addr,s.len⟩ = some s.pos) "pool origin"
  let stride := v.format.dynamic.size
  let row := fun i => v.format.field db v.format.dynamic (i*stride)
  let ⟨shape⟩ ← checkFact (d.len%stride = 0 ∧ rs.size < d.len/stride) "DYNAMIC terminator room"
  let ⟨live⟩ ← checkFact (∀ i : Fin rs.size, rs[i].1 ≠ 0 ∧ row i .tag = rs[i].1 ∧ row i .value = rs[i].2) "DYNAMIC rows"
  let ⟨stop⟩ ← checkFact (row rs.size .tag = 0) "missing terminator"
  return ⟨⟨e,d,s,addr,rs,db,sb,one,dep,dm,pm,shape.1,shape.2,live,stop,tag,leq ▸ lenTag⟩,rfl,rfl,rfl,rfl⟩
end Patchelf.Research.MappedWire
namespace Patchelf.Research.MappedWire
open Elf Elf.ClassView Elf.Encoder Elf.Writer Elf.StoredNeeded VersionSupport
abbrev Worlds := List (Nat × List LoadPages × List Nat)
def mappedPathAt (b : ByteArray) (layers : List LoadPages) (origin : Nat) := do
  let (rs,_,pool) ← (do let v ← view b; v.mappedStringTable b layers origin)
  PrintPath.fromPool pool rs

private def every (P : α → Prop) (check : (a : α) → Except String (PLift (P a))) :
    (xs : List α) → Except String (PLift (∀ x ∈ xs, P x))
  | [] => pure ⟨by simp⟩
  | x::xs => do
    let ⟨first⟩ ← check x
    let ⟨rest⟩ ← every P check xs
    return ⟨fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ first) (rest y)⟩

def Captured (b text : ByteArray) : Prop :=
  ∃ ws : Worlds, electedWorlds b = .ok ws ∧ ws ≠ [] ∧
    ∀ w ∈ ws, w.2.2 ≠ [] ∧ ∀ o ∈ w.2.2, mappedPathAt b w.2.1 o = .ok text

def AllRoles (b : ByteArray) (P : List LoadPages → Nat → Prop) : Prop :=
  ∃ ws : Worlds, electedWorlds b = .ok ws ∧ ws ≠ [] ∧
    ∀ w ∈ ws, w.2.2 ≠ [] ∧ ∀ o ∈ w.2.2, P w.2.1 o

def refsAt (b : ByteArray) (ls : List LoadPages) (o : Nat) : Except String PathStrings := do
  let (rs,_,pool) ← (do let v ← view b; v.mappedStringTable b ls o)
  pathRoleStrings pool rs

def Retains (before refs : PathStrings) := refs.withoutPaths = before.withoutPaths

def Requested (text : ByteArray) (force : Bool) (refs : PathStrings) : Prop :=
  refs.filter (fun r => r.1 == 15 || r.1 == 29) = #[(if force then 15 else 29,some text)]

def Paired (src out : ByteArray) (before : PathStrings) (text : ByteArray) (force : Bool) : Prop :=
  Captured out text ∧
  AllRoles src (fun ls o => ∃ refs, refsAt src ls o = .ok refs ∧ Retains before refs) ∧
  AllRoles out (fun ls o => ∃ refs, refsAt out ls o = .ok refs ∧ Retains before refs ∧ Requested text force refs)

private def captureWith (t : ElfFile) (text : ByteArray) (P : List LoadPages → Nat → Prop)
    (qualify : (pool : ByteArray) → (rs : Array (Nat × Nat)) → Except String (PLift
      (∀ ls o addr, (do let v ← view (encodeBody t); v.mappedStringTable (encodeBody t) ls o) =
        .ok (rs,addr,pool) → P ls o))) :
    Except String (PLift (Captured (encodeBody t) text ∧ AllRoles (encodeBody t) P)) := do
  let ⟨coh⟩ ← checkFact t.dynStrszCoherent "DT_STRSZ"
  let ⟨apart⟩ ← checkFact t.spliceRegionsDisjoint "separation"
  let ⟨fmt,fmtRead⟩ ← marked (identify t.header.write)
  let little : Format := ⟨true,false⟩
  let get := little.field t.header.write little.header 0
  let ⟨proper⟩ ← checkFact (fmt = little) "expected little ELF64"
  let ⟨nums⟩ ← checkFact (get .phoff = t.header.phoff.val ∧ get .shoff = t.header.shoff.val ∧
    get .phnum = t.phdrs.size ∧ get .shnum = t.sections.size ∧ get .phentsize = Layout.phdrSize ∧
    get .shentsize = Layout.shdrSize) "header fields"
  have hf : MovedHeaders.HeaderFields t := ⟨fmtRead.trans (congrArg Except.ok proper),nums⟩
  let ⟨v,header⟩ ← marked (MovedHeaders.projected t)
  let ⟨base⟩ ← checkFact (v.pht = ⟨t.header.phoff.val,t.phdrs.size*Layout.phdrSize⟩) "PHT origin"
  let ⟨width⟩ ← checkFact (v.segments.size*v.format.program.size ≤ v.pht.len) "PHT width"
  let ⟨ws,wm⟩ ← marked (phtWorlds v (ph v (phtWire t)) .both)
  let ⟨nonempty⟩ ← checkFact (!ws.isEmpty = true) "no mapping"
  let ⟨d,db,dw⟩ ← sectionSource t t.dynamicIdx
  let ⟨s,sb,sw⟩ ← sectionSource t t.dynstrIdx
  let ⟨all⟩ ← every (fun (w : Nat × List LoadPages × List Nat) => w.2.2 ≠ [] ∧
    ∀ o ∈ w.2.2, mappedPathAt (encodeBody t) w.2.1 o = .ok text ∧ P w.2.1 o) (fun w => do
    let ⟨p,h1,h2,h3,h4⟩ ← plannedRole v (phtWire t) w.2.1 d s db sb
    let ⟨present⟩ ← checkFact (w.2.2 ≠ []) "missing role"
    let ⟨path,selected⟩ ← marked (PrintPath.fromPool p.poolBytes p.rows)
    let ⟨meaning⟩ ← checkFact (path = text) "path mismatch"
    let ⟨extra⟩ ← qualify p.poolBytes p.rows
    let ⟨each⟩ ← every _ (fun o => do
      let ⟨canonical⟩ ← checkFact (o = v.pht.pos) "PHT copy"
      have r := placed_role t v coh apart hf header base width wm p (h1 ▸ h2 ▸ dw) (h3 ▸ h4 ▸ sw) canonical
      return ⟨⟨by rw [mappedPathAt,r.2]; exact selected.trans (congrArg Except.ok meaning),extra _ _ _ r.2⟩⟩) w.2.2
    return ⟨present,each⟩) ws
  have vh := (MovedHeaders.view_projected t coh apart hf).trans header
  have fit : v.pht.pos+v.pht.len ≤ (encodeBody t).size := by rw [base,encodeBody_size_eq]; exact phdr_end_le_encodedFileSize t
  have raw : v.pht.bytes (encodeBody t) = phtWire t := by rw [base]; exact (MovedHeaders.headers t coh apart).2.1
  have rhs := (elections v _ _ (ph_fields v _ _ fit width raw)).1.trans wm
  have seen : electedWorlds (encodeBody t) = .ok ws := by
    simpa only [electedWorlds,vh,Bind.bind,Except.bind] using rhs
  have live : ws ≠ [] := fun bad => by simp [bad] at nonempty
  return ⟨⟨⟨ws,seen,live,fun w hw => ⟨(all w hw).1,fun o ho => ((all w hw).2 o ho).1⟩⟩,
    ⟨ws,seen,live,fun w hw => ⟨(all w hw).1,fun o ho => ((all w hw).2 o ho).2⟩⟩⟩⟩

def capture (t : ElfFile) (text : ByteArray) : Except String (PLift (Captured (encodeBody t) text)) := do
  let ⟨paths,_⟩ ← captureWith t text (fun _ _ => True) (fun _ _ => pure ⟨fun _ _ _ _ => trivial⟩)
  return ⟨paths⟩

def capturePair (input : ByteArray) (t : ElfFile) (before : PathStrings) (text : ByteArray) (force : Bool) :
    Except String (PLift (Paired input (encodeBody t) before text force)) := do
  let ⟨ws,seen⟩ ← marked (electedWorlds input)
  let ⟨live⟩ ← checkFact (ws ≠ []) "no original mapping"
  let ⟨source⟩ ← every (fun (w : Nat × List LoadPages × List Nat) => w.2.2 ≠ [] ∧
    ∀ o ∈ w.2.2, ∃ refs, refsAt input w.2.1 o = .ok refs ∧ Retains before refs) (fun w => do
    let ⟨present⟩ ← checkFact (w.2.2 ≠ []) "no original role"
    let ⟨each⟩ ← every _ (fun o => do
      let ⟨refs,read⟩ ← marked (refsAt input w.2.1 o)
      let ⟨same⟩ ← checkFact (refs.withoutPaths = before.withoutPaths) "original retained names"
      return ⟨⟨refs,read,same⟩⟩) w.2.2
    return ⟨present,each⟩) ws
  let ⟨paths,after⟩ ← captureWith t text _ (fun pool rs => do
    let ⟨refs,read⟩ ← marked (pathRoleStrings pool rs)
    let ⟨same⟩ ← checkFact (refs.withoutPaths = before.withoutPaths) "retained names"
    let ⟨request⟩ ← checkFact
      (refs.filter (fun r => r.1 == 15 || r.1 == 29) = #[(if force then 15 else 29,some text)]) "requested tag"
    return ⟨fun ls o _ raw => ⟨refs,by rw [refsAt,raw]; exact read,same,request⟩⟩)
  return ⟨paths,⟨ws,seen,live,source⟩,after⟩
end Patchelf.Research.MappedWire
#print axioms Patchelf.Research.MappedWire.capturePair
