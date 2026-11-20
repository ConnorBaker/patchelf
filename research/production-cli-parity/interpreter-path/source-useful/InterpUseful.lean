import NoteMemoryView
namespace Patchelf.Elf.ClassView.InterpUseful
open StoredNeeded

def payload (s : Span) (path : ByteArray) := path ++ ByteArray.mk (Array.replicate (s.len-path.size) 0)
def words (s : Span) (path : ByteArray) : Words := [(s,payload s path)]

structure Source (src path : ByteArray) (v : View) (s names : Section) (p : Segment) : Prop where
  viewed : view src = .ok v
  format : identify src = .ok v.format
  named : v.section src ".interp" = .ok s
  nameTable : v.sections[v.names]? = some names
  first : v.segments.find? (·.kind == 3) = some p
  unique : v.segments.filter (·.kind == 3) = #[p]
  changed : (s.file.bytes src == path.push 0) = false
  storage : (s.kind == 1 && (v.sections.filter (· == s)).size == 1 &&
    s.file == p.file && path.size < s.file.len) = true
  shared : s.file = p.file
  safe : (!v.ehdr.overlaps s.file && !v.pht.overlaps s.file && !v.sht.overlaps s.file &&
      v.exclusive s.file (some s) (some p)) = true
  license : Licensed src (words s.file path) (names.file :: DormantFrame.footprint src v.format)
  length : 2 ≤ s.file.len ∧ s.file.len ≤ 4096
  terminal : (payload s.file path)[s.file.len - 1]? = some 0
  visible : (StringTable.mk (payload s.file path)).lookup 0 = some (InterpSection.visible path)

private theorem singletonCase (m : Array Segment → Sort u) (p : Segment) (yes : (q : Segment) → m #[q]) (no : (a : Array Segment) → m a) :
    View.setInterpreter.match_1 m #[p] yes no = yes p := rfl

private theorem bind_ok (x : α) (k : α → Except String β) : (Except.ok x >>= k) = k x := rfl
private theorem ok_pure (x : α) : (pure x : Except String α) = .ok x := rfl
theorem useful (h : Source src path v s names p) :
    ∃ out, v.setInterpreter src path = .ok out ∧ view out = .ok v ∧
      (view out >>= (·.kernelInterpreter out)) = .ok (InterpSection.visible path) ∧
      (view out >>= (·.interpreter out)) = .ok (InterpSection.visible path) := by
  let ws := words s.file path
  let text := payload s.file path
  let out := emit src ws
  have mem : (s.file,text) ∈ ws := by simp [ws, words, text]
  obtain ⟨fit,len,_⟩ := h.license.1 _ mem
  change s.file.pos+s.file.len ≤ src.size at fit
  change s.file.len = text.size at len
  have outsize : out.size = src.size := emit_size
  have win : s.file.bytes out = text := emit_word h.license mem
  have license : Licensed src ws (DormantFrame.footprint src v.format) :=
    ⟨h.license.1, fun t ht => h.license.2 t (List.mem_cons_of_mem _ ht)⟩
  have viewed : view out = .ok v := (DormantFrame.view_emit_footprint _ _ _ h.format license).trans h.viewed
  have namesKept : names.file.bytes out = names.file.bytes src := emit_read h.license (List.mem_cons_self ..)
  have named : v.section out ".interp" = .ok s := by
    have old := h.named
    unfold View.section at old ⊢
    simpa only [h.nameTable,namesKept] using old
  have sect : v.interpreter out = .ok (InterpSection.visible path) := by
    simp [View.interpreter, named, win, text, h.visible, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have last := congrArg (fun b : ByteArray => b[s.file.len-1]?) win
  have lo := h.length.1
  change ((out.extract s.file.pos (s.file.pos+s.file.len))[s.file.len-1]?) = _ at last
  rw [DormantFrame.extract_at _ _ _ _ (by omega)] at last
  have last' : out[s.file.pos+s.file.len-1]? = some 0 := by
    rw [show s.file.pos+s.file.len-1 = s.file.pos+(s.file.len-1) by omega]
    exact last.trans h.terminal
  have bound : s.file.within out.size = true := by simp [Span.within,outsize,fit]
  have kernel : v.kernelInterpreter out = .ok (InterpSection.visible path) := by
    simp [View.kernelInterpreter,h.first,← h.shared,bound,h.length.1,h.length.2,last',win,text,h.visible,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  have output : text.copySlice 0 src s.file.pos text.size = out := by
    change _ = oneCopy src s.file.pos text
    simp [oneCopy,Nat.min_eq_left (show text.size ≤ src.size-s.file.pos by omega)]
  have wrote : (path ++ ByteArray.mk (Array.replicate (s.file.len-path.size) 0)).copySlice 0 src s.file.pos
      (path ++ ByteArray.mk (Array.replicate (s.file.len-path.size) 0)).size = out := output
  have self : (InterpSection.visible path == InterpSection.visible path) = true := by
    cases InterpSection.visible path with | mk a => exact beq_self_eq_true a
  refine ⟨out,?_,viewed,?_,?_⟩
  · delta View.setInterpreter
    rw [h.named,h.unique]
    simp (config := { iota := false }) only [↓singletonCase,↓bind_ok,ok_pure, h.changed,Bool.false_and,
      Bool.false_eq_true,if_false,if_true,h.storage,h.safe,wrote,viewed,sect,kernel,self,Bool.true_and]
  · simp [viewed,kernel,Bind.bind,Except.bind]
  · simp [viewed,sect,Bind.bind,Except.bind]

end Patchelf.Elf.ClassView.InterpUseful
