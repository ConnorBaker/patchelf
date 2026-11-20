import WatchedResult
import MappedWord
import WithdrawMeaning
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
namespace Patchelf.Research.WatchedPublication

def withdraw (src : ByteArray) (reclassify : Bool) (text : String) (q : Span)
    (keys : CacheWord.Keys) (excluded : UInt8) :
    Except String ((p : CacheOmit.Prepared src reclassify [q]) × (old : RoleNotes) ×
      PLift (roleNotes src = .ok old ∧ roleNotes (emit src p.words) = .ok (CacheOmit.expectedRoles old)) ×
      Effects src (emit src p.words) text q keys (CacheOmit.expectedRoles old)) := do
  let ⟨p, ⟨transport⟩⟩ ← CacheOmit.watch src reclassify [q]
  let n ← CacheWord.note src
  need (p.areas.any fun (_,areas) => areas.any (·.overlaps n.record)) "monitored read does not share the cache record"
  CacheWord.keySource src n keys
  have original : Apps.observe src [q] = .ok (Apps.sampled src p.areas) := by rw [Apps.observe,p.read]; rfl
  let ⟨old,reading,prepared⟩ ← CacheOmit.withdrawal src p.words
  return ⟨p,old,⟨reading,prepared⟩,
    ← finish src _ text q keys excluded (CacheOmit.expectedRoles old) _
      original (transport.trans original) prepared⟩

def output (src : ByteArray) (mode text : String) (q : Span) (keys : CacheWord.Keys) (b : UInt8) :
    Except String ByteArray := do
  match mode with
  | "owner" => return encodeBody (← deactivate src text q keys b).2.2.path.placed
  | "withdraw" | "reclassify" =>
    return encodeBody (← withdraw src (mode == "reclassify") text q keys b).2.2.2.path.placed
  | _ => throw "expected owner, withdraw or reclassify"

def publish (src : ByteArray) (mode text : String) (q : Span) (keys : CacheWord.Keys) (b : UInt8)
    (dest : System.FilePath) : IO Unit := do
  IO.FS.writeBinFile dest (← IO.ofExcept (output src mode text q keys b))

theorem write_selected (selected : output src mode text q keys b = .ok out) :
    publish src mode text q keys b dest = IO.FS.writeBinFile dest out := by
  unfold publish
  rw [selected]
  rfl

theorem deactivate_read (acquired : deactivate src text q keys b = .ok r) :
    output src "owner" text q keys b = .ok (encodeBody r.2.2.path.placed) ∧
    publish src "owner" text q keys b dest = IO.FS.writeBinFile dest (encodeBody r.2.2.path.placed) := by
  have result : output src "owner" text q keys b = .ok (encodeBody r.2.2.path.placed) := by simp [output, acquired, bind, Except.bind, pure, Except.pure]
  exact ⟨result,write_selected result⟩

theorem withdraw_read (acquired : withdraw src reclassify text q keys b = .ok r) :
    let mode := if reclassify then "reclassify" else "withdraw"
    output src mode text q keys b = .ok (encodeBody r.2.2.2.path.placed) ∧
    publish src mode text q keys b dest = IO.FS.writeBinFile dest (encodeBody r.2.2.2.path.placed) := by
  cases reclassify <;> constructor
  all_goals first | apply write_selected | skip
  all_goals simp [output, bind, Except.bind, pure, Except.pure, acquired] 

end Patchelf.Research.WatchedPublication
#print axioms Patchelf.Research.WatchedPublication.withdraw
#print axioms Patchelf.Research.WatchedPublication.write_selected

#print axioms Patchelf.Research.WatchedPublication.deactivate_read
#print axioms Patchelf.Research.WatchedPublication.withdraw_read
