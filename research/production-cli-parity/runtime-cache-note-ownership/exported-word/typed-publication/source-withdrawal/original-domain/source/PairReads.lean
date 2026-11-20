import PlacedReads
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.Encoder Patchelf.Elf.Writer Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.FreshPath
open MappedWire
open Lean in
local macro "mw" t:ident : term => do
  let root := Name.str (Name.str (Name.str (Name.num `_private.PlacedQualify 0) "Patchelf") "Research") "MappedWire"
  return mkIdent (root ++ t.getId)

abbrev Success (r : Except String α) := ∃ x, r = .ok x

private theorem every_ok {P : α → Prop} (get : (x : α) → Except String (PLift (P x))) (xs : List α)
    (h : ∀ x ∈ xs, Success (get x)) : Success ((mw every) P get xs) := by
  induction xs with
  | nil => exact ⟨_,rfl⟩
  | cons a xs ih =>
    obtain ⟨⟨_⟩,ha⟩ := h a (by simp)
    obtain ⟨⟨_⟩,ht⟩ := ih fun x hx => h x (by simp [hx])
    simp only [mw every.eq_2,ha,ht,ok_next]
    exact ⟨_,rfl⟩

private theorem go {a : Except String α} {k : α → Except String β}
    (h : Success a) (f : ∀ x, a = .ok x → Success (k x)) : Success (a >>= k) := by
  obtain ⟨x,hx⟩ := h
  simpa only [hx,ok_next] using f x hx

private theorem check_at (p : Prop) [Decidable p] (ok : p) (msg : String) :
    (mw checkFact) p msg = .ok ⟨ok⟩ := dif_pos ok

abbrev SectionInput (t : ElfFile) := (s : Span) × (bs : ByteArray) × SectionWindow t s bs

structure PairRead (src : ByteArray) (t : ElfFile) (before : PathStrings) (text : ByteArray) (force : Bool) where
  original : AllRoles src (fun ls o => ∃ rs, refsAt src ls o = .ok rs ∧ Retains before rs)
  hdr : HeaderRead t
  dyn : SectionInput t
  pool : SectionInput t
  dynamic : sectionSource t t.dynamicIdx = .ok dyn
  stringTable : sectionSource t t.dynstrIdx = .ok pool
  role : ∀ w ∈ hdr.ws, ∃ p, plannedRole hdr.v (phtWire t) w.2.1 dyn.1 pool.1 dyn.2.1 pool.2.1 = .ok p ∧
    (w.2.2 ≠ [] ∧ ∀ o ∈ w.2.2, o = hdr.v.pht.pos) ∧
    PrintPath.fromPool p.val.poolBytes p.val.rows = .ok text ∧
    ∃ rs, pathRoleStrings p.val.poolBytes p.val.rows = .ok rs ∧ Retains before rs ∧ Requested text force rs

theorem PairRead.acquire (h : PairRead src t before text force) :
    Success (capturePair src t before text force) := by
  obtain ⟨old,hws,live,original⟩ := h.original
  simp only [capturePair,marked_at hws,ok_next,check_at _ live]
  refine go (every_ok _ old ?_) (fun ⟨_⟩ _ => ?_)
  · intro w hw
    obtain ⟨nonempty,each⟩ := original w hw
    simp only [check_at _ nonempty,ok_next]
    refine go (every_ok _ _ ?_) (fun ⟨_⟩ _ => ⟨_,rfl⟩)
    intro o ho
    obtain ⟨rs,read,same⟩ := each o ho
    unfold Retains at same
    simp only [marked_at read,check_at _ same,ok_next]
    exact ⟨_,rfl⟩
  ·
    obtain ⟨hdr,dyn,pool,dy,st,roles⟩ := (show ∃ (hdr : HeaderRead t) (dyn pool : SectionInput t), sectionSource t t.dynamicIdx = .ok dyn ∧
        sectionSource t t.dynstrIdx = .ok pool ∧ ∀ w ∈ hdr.ws, ∃ p,
          plannedRole hdr.v (phtWire t) w.2.1 dyn.1 pool.1 dyn.2.1 pool.2.1 = .ok p ∧
          (w.2.2 ≠ [] ∧ ∀ o ∈ w.2.2, o = hdr.v.pht.pos) ∧
          PrintPath.fromPool p.val.poolBytes p.val.rows = .ok text ∧ ∃ rs,
          pathRoleStrings p.val.poolBytes p.val.rows = .ok rs ∧ Retains before rs ∧ Requested text force rs
        from ⟨h.hdr,h.dyn,h.pool,h.dynamic,h.stringTable,h.role⟩)
    obtain ⟨d,db,dw⟩ := dyn
    obtain ⟨s,sb,sw⟩ := pool
    refine go ?_ (fun ⟨p⟩ _ => by cases p; exact ⟨_,rfl⟩)
    simp only [mw captureWith.eq_1,check_at _ hdr.coherent,check_at _ hdr.separate,ok_next,
      marked_at hdr.fmt,check_at _ rfl,check_at _ hdr.fields,marked_at hdr.projected,
      check_at _ hdr.origin,check_at _ hdr.width,marked_at hdr.elected,check_at _ hdr.live,dy,st]
    refine go (every_ok _ _ ?_) (fun ⟨_⟩ _ => ⟨_,rfl⟩)
    intro w hw
    obtain ⟨⟨p,eqs⟩,hp,⟨ne,canonical⟩,path,rs,read,same,request⟩ := roles w hw
    obtain ⟨h1,h2,h3,h4⟩ := eqs
    unfold Retains at same
    unfold Requested at request
    simp only [hp,check_at _ ne,ok_next,marked_at path,check_at _ rfl,marked_at read,
      check_at _ same,check_at _ request,pure_bind]
    refine go (every_ok _ _ ?_) (fun ⟨_⟩ _ => ⟨_,rfl⟩)
    intro o ho
    simp only [check_at _ (canonical o ho),ok_next]
    exact ⟨_,rfl⟩
