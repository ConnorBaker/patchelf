import GrowSource
import Apps
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.Elf.Writer VersionSupport
namespace Patchelf.Research.FreshPath
open MappedWire
def worldSource (t : ElfFile) : Except String {ws : Worlds // electedWorlds (encodeBody t) = .ok ws ∧ ws ≠ []} := do
  let ⟨coh⟩ ← demand t.dynStrszCoherent "DT_STRSZ"
  let ⟨apart⟩ ← demand t.spliceRegionsDisjoint "separation"
  let ⟨fmt,fmtRead⟩ ← StoredNeeded.marked (identify t.header.write)
  let little : Format := ⟨true,false⟩
  let get := little.field t.header.write little.header 0
  let ⟨proper⟩ ← demand (fmt = little) "expected little ELF64"
  let ⟨nums⟩ ← demand (get .phoff = t.header.phoff.val ∧ get .shoff = t.header.shoff.val ∧
    get .phnum = t.phdrs.size ∧ get .shnum = t.sections.size ∧ get .phentsize = Layout.phdrSize ∧
    get .shentsize = Layout.shdrSize) "header fields"
  have hf : MovedHeaders.HeaderFields t := ⟨fmtRead.trans (congrArg Except.ok proper),nums⟩
  let ⟨v,header⟩ ← StoredNeeded.marked (MovedHeaders.projected t)
  let ⟨base⟩ ← demand (v.pht = ⟨t.header.phoff.val,t.phdrs.size*Layout.phdrSize⟩) "PHT origin"
  let ⟨width⟩ ← demand (v.segments.size*v.format.program.size ≤ v.pht.len) "PHT width"
  let ⟨ws,wm⟩ ← StoredNeeded.marked (phtWorlds v (ph v (phtWire t)) .both)
  let ⟨nonempty⟩ ← demand (!ws.isEmpty = true) "no mapping"
  have vh := (MovedHeaders.view_projected t coh apart hf).trans header
  have fit : v.pht.pos+v.pht.len ≤ (encodeBody t).size := by rw [base,encodeBody_size_eq]; exact phdr_end_le_encodedFileSize t
  have raw : v.pht.bytes (encodeBody t) = phtWire t := by rw [base]; exact (MovedHeaders.headers t coh apart).2.1
  have rhs := (elections v _ _ (ph_fields v _ _ fit width raw)).1.trans wm
  have seen : electedWorlds (encodeBody t) = .ok ws := by
    simpa only [electedWorlds,vh,Bind.bind,Except.bind] using rhs
  return ⟨ws,seen,fun bad => by simp [bad] at nonempty⟩

private def oneWorld (v : View) (b : ByteArray) (q : Span) (w : Nat × List LoadPages × List Nat) :
    Except String (Nat × List Span) := do
  let spans ← [q].mapM fun a => do
    need (a.len != 0) "expected nonempty application read"
    v.runtimeOrigin (some w.2.1) b a.pos a.len
  return (w.1,spans)

private theorem singleOrigin {q : Span} (nonzero : q.len ≠ 0) (w : Nat × List LoadPages × List Nat)
    (v : View) (b : ByteArray) (page : pageOrigin w.2.1 q = some pos) (bound : pos+q.len ≤ b.size) :
    oneWorld v b q w = .ok (w.1,[⟨pos,q.len⟩]) := by
  cases q with | mk a n =>
    simp [oneWorld,View.runtimeOrigin,need,page,bound,nonzero,bind,Except.bind,pure,Except.pure]

private theorem sequence (v : View) (b : ByteArray) (q : Span) (ws : Worlds)
    (each : ∀ w ∈ ws, oneWorld v b q w = .ok (w.1,[⟨pos,q.len⟩])) :
    ws.mapM (oneWorld v b q) = .ok (ws.map fun w => (w.1,[⟨pos,q.len⟩])) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp [List.mapM_cons,each w (by simp),ih (fun x hx => each x (by simp [hx])),bind,Except.bind,pure,Except.pure]

theorem origins_single (b : ByteArray) (q : Span) (ws : Worlds) (seen : electedWorlds b = .ok ws)
    (nonzero : q.len ≠ 0) (live : ws ≠ []) (pages : ∀ w ∈ ws, pageOrigin w.2.1 q = some pos)
    (fit : pos+q.len ≤ b.size) :
    Apps.origins b [q] = .ok (ws.map fun w => (w.1,[⟨pos,q.len⟩])) := by
  cases h : view b with
  | error err => simp [electedWorlds,h,bind,Except.bind] at seen
  | ok v =>
    simp only [electedWorlds,h,bind,Except.bind] at seen
    unfold Apps.origins
    rw [h]
    change (do let worlds ← phtWorlds v _ .both; need (_ || !worlds.isEmpty) _; worlds.mapM (oneWorld v b q)) = _
    rw [seen]
    have ne : ws.isEmpty = false := by cases ws <;> simp_all
    simpa [ne,need,bind,Except.bind,pure,Except.pure] using
      (sequence v b q ws (fun w hw => singleOrigin nonzero w v b (pages w hw) fit))
private theorem subwindow {b : ByteArray} {payload : ByteArray} {off width i n : Nat}
    (whole : b.extract off (off+width) = payload) (inside : i+n ≤ width) :
    b.extract (off+i) (off+i+n) = payload.extract i (i+n) := by
  rw [← whole,ByteArray.extract_extract]
  congr 1
  omega

def watch (src : ByteArray) (t : ElfFile) (q : Span) :
    Except String (PLift (Apps.observe (encodeBody t) [q] = Apps.observe src [q])) := do
  let ⟨ws,seen,live⟩ ← worldSource t
  let ⟨w,_⟩ ← needSome ws.head? "no LOAD world"
  let ⟨pos,_⟩ ← needSome (pageOrigin w.2.1 q) "first LOAD world has no full file read"
  let ⟨nz⟩ ← demand (q.len ≠ 0) "empty application word"
  let ⟨pages⟩ ← demand (∀ w ∈ ws, pageOrigin w.2.1 q = some pos) "worlds disagree on watched span"
  let ⟨fit⟩ ← demand (pos+q.len ≤ encodedFileSize t) "watched read exceeds planned file"
  let owner := t.sections.findIdx? fun s => s.type != Layout.ShType.SHT_NULL && s.type != Layout.ShType.SHT_NOBITS &&
    decide (s.offset.val ≤ pos ∧ pos+q.len ≤ s.offset.val+s.encodedSize)
  let ⟨s,whole⟩ ← region t owner
  let ⟨inside⟩ ← demand (s.offset.val ≤ pos ∧ pos+q.len ≤ s.offset.val+s.encodedSize) "no planned payload for watched read"
  let bytes := s.writeContent.extract (pos-s.offset.val) (pos-s.offset.val+q.len)
  let ⟨old,read⟩ ← StoredNeeded.marked (Apps.observe src [q])
  let ⟨same⟩ ← demand (old = ws.map (fun w => (w.1,[bytes]))) "application contents or world list changed"
  have windows := origins_single (encodeBody t) q ws seen nz live pages (by simpa only [encodeBody_size_eq] using fit)
  have h := subwindow (i:=pos-s.offset.val) (n:=q.len) whole (by omega)
  have back : (Span.mk pos q.len).bytes (encodeBody t) = bytes := by
    unfold Span.bytes
    simpa only [Nat.add_sub_of_le inside.1] using h
  return ⟨by
    rw [read,same]
    simp [Apps.observe,windows,Apps.sampled,back,Functor.map,Except.map]⟩
end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.watch
