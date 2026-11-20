import PreparedReopen
import ParseReady
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.Elf.Writer VersionSupport
namespace Patchelf.Research.FreshPath
open MappedWire
private theorem guard_ok {p : Prop} [Decidable p] (hp : p) (msg : String) :
    demand p msg = .ok ⟨hp⟩ := by simp [demand,hp]
private theorem marked_ok {r : Except String α} (h : r = .ok a) :
    StoredNeeded.marked r = .ok ⟨a,h⟩ := by cases h; rfl
private theorem simple {x : Except String α} {k : α → Except String β} {a : α}
    (hx : x = .ok a) {goal : β → Prop} (rest : ∃ b, k a = .ok b ∧ goal b) :
    ∃ b, (x >>= k) = .ok b ∧ goal b := by simpa only [hx,bind,Except.bind] using rest

private theorem step {x : Except String α} {k : α → Except String β} {a : α}
    (hx : x = .ok a) (rest : ∃ b, k a = .ok b) : ∃ b, (x >>= k) = .ok b := by
  simpa only [hx,bind,Except.bind] using rest

structure PayloadBacking (src : ByteArray) (t : ElfFile) (q : Span) (i : Fin t.sections.size) : Prop where
  chosen : (t.sections.findIdx? fun s => s.type != Layout.ShType.SHT_NULL &&
    s.type != Layout.ShType.SHT_NOBITS && s.offset.val == q.pos && s.encodedSize == q.len) = some i.val
  active : t.sections[i].type ≠ Layout.ShType.SHT_NOBITS ∧ t.sections[i].type ≠ Layout.ShType.SHT_NULL
  apart : ∀ j : Fin t.sections.size, i.val ≠ j.val →
    let s := t.sections[i]; let other := t.sections[j]
    other.type = Layout.ShType.SHT_NOBITS ∨ other.type = Layout.ShType.SHT_NULL ∨
      IntervalDisjoint other.offset.val (other.offset.val+other.encodedSize) s.offset.val (s.offset.val+s.encodedSize)
  extent : q.pos = t.sections[i].offset.val ∧ q.len = t.sections[i].encodedSize
  bytes : t.sections[i].writeContent = q.bytes src

theorem PayloadBacking.read (h : PayloadBacking src t q i) :
    ∃ b, contentAt t q = .ok b ∧ b.val = q.bytes src := by
  have ready : ∃ b, region t (some i.val) = .ok b ∧ b.val = t.sections[i] := by
    unfold region
    apply simple (show needSome (some i.val) _ = .ok ⟨i.val,rfl⟩ from rfl)
    apply simple (guard_ok i.isLt _)
    apply simple (guard_ok h.active _)
    apply simple (guard_ok h.apart _)
    exact ⟨_,rfl,rfl⟩
  obtain ⟨⟨sec,win⟩,got,rfl⟩ := ready
  unfold contentAt
  dsimp only
  rw [h.chosen]
  apply simple got
  apply simple (guard_ok h.extent _)
  exact ⟨_,rfl,h.bytes⟩

structure HeaderShape (t : ElfFile) (v : View) : Prop where
  fields : MovedHeaders.HeaderFields t
  projected : MovedHeaders.projected t = .ok v
  base : v.pht = ⟨t.header.phoff.val,t.phdrs.size*Layout.phdrSize⟩
  width : v.segments.size*v.format.program.size ≤ v.pht.len

theorem header_ready (s : HeaderShape t v) (coh : t.dynStrszCoherent) (apart : t.spliceRegionsDisjoint) :
    ∃ p, placedHeader t = .ok p ∧ p.v = v := by
  unfold placedHeader
  apply simple (guard_ok coh _)
  apply simple (guard_ok apart _)
  apply simple (marked_ok s.fields.1)
  apply simple (guard_ok rfl _)
  apply simple (guard_ok s.fields.2 _)
  apply simple (marked_ok s.projected)
  apply simple (guard_ok s.base _)
  apply simple (guard_ok s.width _)
  exact ⟨_,rfl,rfl⟩

theorem preserved_ready (reads : ∀ a ∈ as, ∃ b, contentAt t a.area = .ok b ∧ b.val = a.area.bytes src) :
    ∃ x, preserved src t as = .ok x := by
  induction as with
  | nil => exact ⟨_,rfl⟩
  | cons a as ih =>
    obtain ⟨b,seen,bytes⟩ := reads a (by simp)
    obtain ⟨tail,ok⟩ := ih (fun x hx => reads x (by simp [hx]))
    unfold preserved
    exact step (marked_ok seen) (step (guard_ok bytes _) (step ok ⟨_,rfl⟩))

structure OwnerShape (src : ByteArray) (s t : ElfFile) (old new : View) (as : List RuntimeNoteArea) : Prop where
  noName : s.findIdxByName ResolutionCache.sectionName.toUTF8 = none
  names : t.shstrtab = s.shstrtab
  count : t.sections.size = s.sections.size
  indices : ∀ i : Fin t.sections.size, t.sections[i].name = (s.sections[i.val]'(count ▸ i.isLt)).name
  before : view src = .ok old
  format : new.format = old.format
  areas : runtimeNoteAreas old src.size (fun i => old.format.field src old.format.program (old.phBase i)) = .ok as
  absent : RuntimeNoteArea.readAll old.format src as = .ok []
  backed : runtimeNoteAreas new (encodedFileSize t) (ph new (phtWire t)) = .ok as
  support : ∀ a ∈ as, ∃ i, PayloadBacking src t a.area i

theorem owner_ready (p : PlacedHeader t) (s : OwnerShape src before t v p.v as) :
    ∃ x, preparedOwner src before t p = .ok x := by
  obtain ⟨_,ok⟩ := preserved_ready (fun a ha => (s.support a ha).elim fun _ h => h.read)
  unfold preparedOwner
  apply step (guard_ok s.noName _)
  apply step (guard_ok s.names _)
  apply step (guard_ok s.count _)
  apply step (guard_ok s.indices _)
  apply step s.before
  apply step (guard_ok s.format _)
  apply step s.areas
  apply step (marked_ok s.absent)
  apply step (guard_ok rfl _)
  apply step (marked_ok s.backed)
  apply step (guard_ok rfl _)
  exact step ok ⟨_,rfl⟩

theorem Growth.reopenPrepared_ready (g : Growth src text opts q) (header : HeaderShape g.placed v)
    (s : OwnerShape src g.parsed.elf g.placed old v as) (valid : g.placed.IsValid)
    (coh : g.placed.dynStrszCoherent) (pre : EncodePreconditions g.placed) :
    ∃ x, g.reopenPrepared = .ok x := by
  obtain ⟨p,hp,rfl⟩ := header_ready header coh pre.spliceDisjoint
  obtain ⟨ok,ho⟩ := owner_ready p s
  obtain ⟨result,hr⟩ := MovedParse.qualified_ready valid coh pre
  unfold Growth.reopenPrepared
  rcases result with ⟨pe,r,rp⟩
  exact step hp (step ho (step hr ⟨_,rfl⟩))
end Patchelf.Research.FreshPath
#print axioms Patchelf.Research.FreshPath.Growth.reopenPrepared_ready
