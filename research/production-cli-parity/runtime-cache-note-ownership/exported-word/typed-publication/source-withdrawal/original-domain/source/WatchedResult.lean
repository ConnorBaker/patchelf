import SourceNotes
import TransportNotes
import EncodedAbsence
import EncodedPresence
import PreparedReopen
import OriginalRoles
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.WatchedPublication

structure Effects (src prepared : ByteArray) (text : String) (q : Span) (keys : CacheWord.Keys) (desired : RoleNotes) where
  path : FreshPath.Growth prepared text {} q
  original : FreshPath.OriginalRoles src path.before
  notes : roleNotes (encodeBody path.placed) = .ok desired
  owner : ∃ pe : ParsedElf, parse (encodeBody path.placed) = .ok pe ∧ ResolutionCache.cacheOwner (encodeBody path.placed) pe.elf = .ok none
  observed : Apps.observe (encodeBody path.placed) [q] = Apps.observe src [q]
  acquired : ∃ r, Apps.observe (encodeBody path.placed) [q] = .ok r
  live : NixReference.query (encodeBody path.placed) keys.live = true
  absent : ¬ keys.old.data.toList <:+: (encodeBody path.placed).data.toList

def exclude (t : ElfFile) (key : ByteArray) (first : UInt8) :
    Except String (PLift (¬ key.data.toList <:+: (encodeBody t).data.toList)) := do
  if h : first ∈ key.data then
    if let .ok ⟨absent⟩ := EncodedAbsence.admit t first then
      return ⟨EncodedAbsence.noInfix h absent⟩
  NixReference.EncodedWords.exclude t key

def finish (src prepared : ByteArray) (text : String) (q : Span) (keys : CacheWord.Keys) (excluded : UInt8)
    (desired : RoleNotes) (r : Apps.Reading) (before : Apps.observe src [q] = .ok r)
    (intermediate : Apps.observe prepared [q] = .ok r) (preparedNotes : roleNotes prepared = .ok desired) :
    Except String (Effects src prepared text q keys desired) := do
  let path ← FreshPath.typedGrown prepared text {} q
  let ⟨original⟩ ← FreshPath.originalRoles src path.before
  let header ← FreshPath.placedHeader path.placed
  let transported ← UniformNotes.transfer prepared path.placed header
  have notes := transported.after.trans (transported.before.symm.trans preparedNotes)
  let ⟨pe,read,noneLeft⟩ ← path.reopenPrepared
  let ⟨noKey⟩ ← exclude path.placed keys.old excluded
  let ⟨live⟩ ← NixReference.EncodedWords.liveInPool path.placed keys.live
  let target := path.watched.trans intermediate
  return ⟨path,original,notes,⟨pe,read,noneLeft⟩,target.trans before.symm,⟨r,target⟩,live,noKey⟩

def deactivate (src : ByteArray) (text : String) (q : Span) (keys : CacheWord.Keys) (excluded : UInt8) :
    Except String ((p : CacheWord.Plan src [q]) × PLift ((∃ old, roleNotes src = .ok old ∧ p.notes = CacheWord.changeGroups old) ∧
      roleNotes (emit src (CacheWord.erase p.n)) = .ok p.notes) ×
      Effects src (emit src (CacheWord.erase p.n)) text q keys p.notes) := do
  let ⟨p,certified⟩ ← marked (CacheWord.certifiedPlan src [q] (some keys))
  return ⟨p.val,⟨CacheWord.certifiedGroups certified,p.property⟩,
    ← finish src _ text q keys excluded p.val.notes p.val.watch p.val.originalRead p.val.preparedRead p.property⟩
end Patchelf.Research.WatchedPublication
#print axioms Patchelf.Research.WatchedPublication.deactivate
