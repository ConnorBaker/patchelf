import GrowthResources
import TransferSource
import FinishResources
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded Patchelf.Elf.Encoder VersionSupport
namespace Patchelf.Research.WatchedPublication
open FreshPath

/-- Independent data on the original preparation and the chosen typed layout. -/
structure FinishDomain (src prepared : ByteArray) (text : String) (q : Span) (keys : CacheWord.Keys) where
  grow : GrowthResources prepared text {} q
  original : OriginalRoles src grow.source.before
  notes : UniformNotes.Source prepared grow.source.placement grow.mapped.hdr.v
  owner : OwnerShape prepared grow.source.pe.elf grow.source.placement notes.v grow.mapped.hdr.v notes.areas
  valid : grow.source.placement.IsValid
  encoding : EncodePreconditions grow.source.placement
  widths : keys.old.size = 32 ∧ keys.live.size = 32
  writes : Licensed (zeroBytes (encodedFileSize grow.source.placement)) (NixReference.EncodedWords.schedule grow.source.placement) []
  cover : NixReference.Covered (zeroBytes (encodedFileSize grow.source.placement))
    (NixReference.EncodedWords.schedule grow.source.placement) keys.old []
  live : ∃ i, i ∈ NixReference.starts grow.pool.sec.writeContent keys.live

private theorem finish_step {r : Except String α} (h : r = .ok a) {f : α → Except String β}
    {P : β → Prop} (next : ∃ b, f a = .ok b ∧ P b) : ∃ b, (r >>= f) = .ok b ∧ P b := by
  simpa only [h,bind,Except.bind] using next

theorem FinishDomain.useful (s : FinishDomain src prepared text q keys)
    (before : Apps.observe src [q] = .ok r) (intermediate : Apps.observe prepared [q] = .ok r)
    (preparedNotes : roleNotes prepared = .ok desired) :
    ∃ e, finish src prepared text q keys excluded desired r before intermediate preparedNotes = .ok e ∧ e.path.placed = s.grow.source.placement := by
  obtain ⟨g,arg,placement,parsed,retained⟩ := s.grow.useful
  let hdr := s.grow.mapped.hdr
  have geometry : HeaderShape g.placed hdr.v := by
    rw [placement]
    exact ⟨⟨hdr.fmt,hdr.fields⟩,hdr.projected,hdr.origin,hdr.width⟩
  have valid : g.placed.IsValid := placement.symm ▸ s.valid
  have coh : g.placed.dynStrszCoherent := placement.symm ▸ hdr.coherent
  have pre : EncodePreconditions g.placed := placement.symm ▸ s.encoding
  have owner : OwnerShape prepared g.parsed.elf g.placed s.notes.v hdr.v s.notes.areas := by
    rw [parsed,placement]; exact s.owner
  obtain ⟨p,header,view⟩ := header_ready geometry coh pre.spliceDisjoint
  have numeric : UniformNotes.Source prepared g.placed p.v := by rw [view,placement]; exact s.notes
  obtain ⟨notes,notesOk⟩ := UniformNotes.transfer_from p numeric
  obtain ⟨⟨co,read,absentOwner⟩,coOk⟩ := g.reopenPrepared_ready geometry owner valid coh pre
  have noKey : ∃ pr, exclude g.placed keys.old excluded = .ok pr := by
    rw [placement]; exact exclude_ok s.widths.1 s.writes s.cover
  obtain ⟨⟨absent⟩,old⟩ := noKey
  have inPool : ∃ pr, NixReference.EncodedWords.liveInPool g.placed keys.live = .ok ⟨pr⟩ := by
    rw [placement]
    obtain ⟨_,hr⟩ := s.grow.pool.read
    exact NixReference.EncodedWords.live_ok s.widths.2 hr s.live
  obtain ⟨live,found⟩ := inPool
  unfold finish
  apply finish_step arg
  apply finish_step (original_ok (retained.symm ▸ s.original))
  apply finish_step header
  apply finish_step notesOk
  apply finish_step coOk
  apply finish_step old
  exact finish_step found ⟨_,rfl,placement⟩
end Patchelf.Research.WatchedPublication
#print axioms Patchelf.Research.WatchedPublication.FinishDomain.useful
