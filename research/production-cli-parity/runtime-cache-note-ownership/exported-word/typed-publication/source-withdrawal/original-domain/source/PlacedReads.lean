import TypedGrown
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.CLI Patchelf.Elf.Encoder Patchelf.Elf.Writer VersionSupport
namespace Patchelf.Research.FreshPath
open MappedWire

structure HeaderRead (t : ElfFile) where
  v : View
  ws : Worlds
  coherent : t.dynStrszCoherent
  separate : t.spliceRegionsDisjoint
  fmt : identify t.header.write = .ok ⟨true,false⟩
  fields : let f : Format := ⟨true,false⟩
    let g := f.field t.header.write f.header 0
    g .phoff = t.header.phoff.val ∧ g .shoff = t.header.shoff.val ∧
    g .phnum = t.phdrs.size ∧ g .shnum = t.sections.size ∧ g .phentsize = Layout.phdrSize ∧
    g .shentsize = Layout.shdrSize
  projected : MovedHeaders.projected t = .ok v
  origin : v.pht = ⟨t.header.phoff.val,t.phdrs.size*Layout.phdrSize⟩
  width : v.segments.size*v.format.program.size ≤ v.pht.len
  elected : phtWorlds v (ph v (phtWire t)) .both = .ok ws
  live : !ws.isEmpty = true

theorem marked_at (h : r = .ok a) : StoredNeeded.marked r = .ok ⟨a,h⟩ := by cases h; rfl
theorem some_at (h : opt = some a) : needSome opt msg = .ok ⟨a,h⟩ := by cases h; rfl
theorem witness_at {r : Except α β} (h : r = .ok a) : witness r msg = .ok ⟨a,h⟩ := by cases h; rfl
theorem demand_at (p : Prop) [Decidable p] (h : p) (msg : String) :
    demand p msg = .ok ⟨h⟩ := dif_pos h
theorem ok_next (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl

theorem foundBy {α : Type} {P : α → Prop} {a : α} (r : Except String (Subtype P))
    (hit : r.toOption.map Subtype.val = some a) : ∃ h : P a, r = .ok ⟨a,h⟩ := by
  cases r with
  | error e => contradiction
  | ok x => obtain ⟨y,hy⟩ := x; cases Option.some.inj hit; exact ⟨hy,rfl⟩

theorem HeaderRead.worlds (h : HeaderRead t) : ∃ proof, worldSource t = .ok ⟨h.ws,proof⟩ := by
  apply foundBy (worldSource t)
  simp only [worldSource,demand_at _ h.coherent,demand_at _ h.separate,ok_next,
    marked_at h.fmt, demand_at _ rfl, demand_at _ h.fields,marked_at h.projected,
    demand_at _ h.origin,demand_at _ h.width,marked_at h.elected,demand_at _ h.live]
  rfl

structure LocalSection (t : ElfFile) (idx : Option Nat) where
  i : Fin t.sections.size
  index : idx = some i.val
  backed : t.sections[i.val].type ≠ Layout.ShType.SHT_NOBITS ∧ t.sections[i.val].type ≠ Layout.ShType.SHT_NULL
  clear : ∀ j : Fin t.sections.size, i.val ≠ j.val →
    let other := t.sections[j]
    other.type = Layout.ShType.SHT_NOBITS ∨ other.type = Layout.ShType.SHT_NULL ∨
      IntervalDisjoint other.offset.val (other.offset.val + other.encodedSize)
        t.sections[i.val].offset.val (t.sections[i.val].offset.val + t.sections[i.val].encodedSize)

abbrev LocalSection.sec (h : LocalSection t idx) := t.sections[h.i.val]

theorem LocalSection.read (h : LocalSection t idx) : ∃ proof, region t idx = .ok ⟨h.sec,proof⟩ := by
  apply foundBy (region t idx)
  simp only [region,some_at h.index,ok_next,demand_at _ h.i.isLt,demand_at _ h.backed]
  rw [demand_at _ h.clear,ok_next]
  rfl

def payloadAt (t : ElfFile) (pos width : Nat) := t.sections.findIdx? fun s =>
  s.type != Layout.ShType.SHT_NULL && s.type != Layout.ShType.SHT_NOBITS &&
    decide (s.offset.val ≤ pos ∧ pos+width ≤ s.offset.val+s.encodedSize)

structure WatchRead (src : ByteArray) (q : Span) (hdr : HeaderRead t) where
  first : Nat × List LoadPages × List Nat
  pos : Nat
  head : hdr.ws.head? = some first
  page : pageOrigin first.2.1 q = some pos
  nonempty : q.len ≠ 0
  same : ∀ w ∈ hdr.ws, pageOrigin w.2.1 q = some pos
  fits : pos+q.len ≤ encodedFileSize t
  owner : LocalSection t (payloadAt t pos q.len)
  inside : owner.sec.offset.val ≤ pos ∧ pos+q.len ≤ owner.sec.offset.val+owner.sec.encodedSize
  original : Apps.observe src [q] = .ok (hdr.ws.map fun w =>
    (w.1,[owner.sec.writeContent.extract (pos-owner.sec.offset.val) (pos-owner.sec.offset.val+q.len)]))

theorem WatchRead.acquire {hdr : HeaderRead t} (h : WatchRead src q hdr) : ∃ x, watch src t q = .ok x := by
  obtain ⟨⟨p1,p2⟩,hw⟩ := hdr.worlds
  obtain ⟨_,hr⟩ := h.owner.read
  unfold payloadAt at hr
  simp only [watch, hw,ok_next,some_at h.head,some_at h.page,demand_at _ h.nonempty,
    demand_at _ h.same,demand_at _ h.fits,hr,demand_at _ h.inside,marked_at h.original,demand_at _ rfl]
  exact ⟨_,rfl⟩
