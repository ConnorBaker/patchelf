import Editor.StringPool

namespace CachedSectionName
open Editor.StringPool

/-- An existing-index result carries the caller's original-pool equation. -/
example (pool name : ByteArray) (i : Nat)
    (hit : (stored pool name).map Subtype.val = some i) : lookup pool i = .ok name := by
  cases found : stored pool name with
  | none => simp [found] at hit
  | some selected =>
    have eq : selected.val = i := by simpa [found] using hit
    exact eq ▸ selected.property

/-- The caller with a clean spelling immediately after an arbitrary prefix
    knows the original reading from that offset, including when it is a suffix. -/
example (pre name : ByteArray) (clean : 0 ∉ name.data) :
    lookup (pre ++ name.push 0) pre.size = .ok name := allocated _ _ clean

private def target := ".note.nixos.ldcache".toUTF8
private def one := target.push 0
#guard (stored ("prefix".toUTF8 ++ one) target).map Subtype.val == some 6
#guard (stored (one ++ one) target).map Subtype.val == some 0
#guard (stored "other\x00".toUTF8 target).isNone
#guard (stored ("prefix".toUTF8 ++ target) target).isNone
#guard (lookup ("prefix".toUTF8 ++ target) 6) matches .error "invalid string-table reference"
end CachedSectionName
