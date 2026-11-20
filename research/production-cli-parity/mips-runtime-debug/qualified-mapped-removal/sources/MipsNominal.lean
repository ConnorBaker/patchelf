import MipsLinked
import Relocations
namespace MipsRemoval
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded ClassView.MipsPrelude ClassView.DirectRelocations

theorem backing_frame (v : View) (h : Licensed src ws (phtReads v v.pht.pos)) (a n : Nat) :
    v.backing (emit src ws) a n = v.backing src a n := by
  unfold View.backing View.backingWith
  rw [emit_size]
  have bindSame {α β : Type} {x y : Except String α} (k : α → Except String β)
      (eq : x = y) : (x >>= k) = (y >>= k) := congrArg (· >>= k) eq
  apply bindSame
  rw [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.forIn_eq_forIn_range']
  apply List.forIn'_congr rfl rfl
  intro i member acc
  have eq := fields_frame h (i:=i) (by simpa [Std.Legacy.Range.size] using member)
  change v.format.field (emit src ws) v.format.program (v.phBase i) =
    v.format.field src v.format.program (v.phBase i) at eq
  simp only [eq]

def nominalReads (v : View) (src : ByteArray) (area : Span) (r : Rows) :=
  [v.format.header.locate .machine 0] ++ phtReads v v.pht.pos ++ dynReads v.format area ++ supports v src r

theorem same_nominal (v : View) (src : ByteArray) (ws : Words) (d area : Span) (rows : Rows)
    (header : view src = .ok v) (header' : view (emit src ws) = .ok v)
    (machine : v.format.field src v.format.header 0 .machine = 8)
    (extent : v.dynamicExtents src v.pht.pos = #[d]) (positive : d.len ≠ 0)
    (back : v.backing src d.pos (d.len/v.format.dynamic.size*v.format.dynamic.size) = .ok area)
    (entries : v.format.rows src area = .ok rows)
    (tables : Array (RelocationTable × Bool)) (seen : v.observeRelocationRows src none rows sample = .ok tables)
    (h : Licensed src ws (nominalReads v src area rows)) :
    retainRuntimeRelocations src (emit src ws) = .ok () := by
  have sub (l : List Span) (incl : ∀ s ∈ l, s ∈ nominalReads v src area rows) :
      Licensed src ws l := ⟨h.1,fun s hs => h.2 s (incl s hs)⟩
  have hp := sub (phtReads v v.pht.pos) (fun _ hm => by simp [nominalReads,hm])
  have backed := backing_frame v hp
  have targetEntries := rows_frame v.format area (sub _ (fun _ hm => by simp [nominalReads,hm])) true
  have obs := observe_eq v src (emit src ws) rows rows sample (fun _ _ => rfl)
    (framed_bytes v src ws rows (sub _ (fun _ hm => by simp [nominalReads,hm])) backed)
  have m' : v.format.field (emit src ws) v.format.header 0 .machine = 8 :=
    (DormantFrame.read_licensed src ws _ h _ (by simp [nominalReads]) v.format).trans machine
  have nop (b : ByteArray) (m : v.format.field b v.format.header 0 .machine = 8) : v.i386Pages b = none := by
    simp [View.i386Pages,View.linuxI386,m,guard]
  have active (b : ByteArray)
      (hb : v.backing b d.pos (d.len/v.format.dynamic.size*v.format.dynamic.size) = .ok area)
      (hr : v.format.rows b area = .ok rows) : v.activeRuntimeRows b d.pos d.len none = .ok rows := by
    have origin : v.runtimeOrigin none b d.pos (d.len/v.format.dynamic.size*v.format.dynamic.size) = .ok area := hb
    simp [View.activeRuntimeRows,origin,hr,bind,Except.bind,pure,Except.pure]
  apply retain_eq_sample v.format tables
  · exact direct v src d rows header (nop _ machine) extent positive (active _ back entries) seen
  · apply direct v (emit src ws) d rows header' (nop _ m') ((extents_frame hp).trans extent) positive
    · exact active _ ((backed _ _).trans back) (targetEntries.trans entries)
    · exact obs.symm.trans seen
end MipsRemoval
