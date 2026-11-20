import CommonSupport
namespace Patchelf.Elf.ClassView.CommonPool
open StoredRunpath

private theorem min_result (run : ByteArray → Except String α)
    (grow : ∀ {small large : Nat}, small ≤ large →
      run (strings src pos small).bytes = .ok result → run (strings src pos large).bytes = .ok result)
    (a b : Nat) : run (strings src pos (min a b)).bytes = .ok result ↔
      run (strings src pos a).bytes = .ok result ∧ run (strings src pos b).bytes = .ok result := by
  constructor
  · intro seen
    exact ⟨grow (Nat.min_le_left _ _) seen,grow (Nat.min_le_right _ _) seen⟩
  · rintro ⟨l,r⟩
    rcases Nat.le_total a b with ha | hb
    · simpa only [Nat.min_eq_left ha] using l
    · simpa only [Nat.min_eq_right hb] using r

theorem Support.names (s : Support h size rows) (src sym : ByteArray) (result : Array (Option ByteArray)) :
    StoredRunpath.names h.v.format sym ((h.commonPool rows).bytes src) = .ok result ↔
    StoredRunpath.names h.v.format sym (h.pool.file.bytes src) = .ok result ∧
    StoredRunpath.names h.v.format sym (s.runtime.bytes src) = .ok result := by
  simpa only [Header.commonPool,s.strsz,Except.toOption,Option.getD_some,strings,Span.bytes,s.origin,s.width] using
    (min_result (src:=src) (pos:=h.pool.file.pos) (result:=result) (StoredRunpath.names h.v.format sym)
      (fun bound read => names_extend bound read) h.pool.file.len s.extent)

theorem Support.refs (s : Support h size rows) (src : ByteArray) (result : Array (Nat × ByteArray)) :
    refStrings ((h.commonPool rows).bytes src) rows.toArray = .ok result ↔
    refStrings (h.pool.file.bytes src) rows.toArray = .ok result ∧
    refStrings (s.runtime.bytes src) rows.toArray = .ok result := by
  simpa only [Header.commonPool,s.strsz,Except.toOption,Option.getD_some,strings,Span.bytes,s.origin,s.width] using
    (min_result (src:=src) (pos:=h.pool.file.pos) (result:=result) (fun pool => refStrings pool rows.toArray)
      (fun bound read => refs_extend bound read) h.pool.file.len s.extent)

theorem read_names (reading : read src = .ok (r,ss)) :
    ∃ s : Support r.head src.size r.rows,
      StoredRunpath.names r.head.v.format (r.sym.file.bytes src) (r.head.pool.file.bytes src) = .ok r.names ∧
      StoredRunpath.names r.head.v.format (r.sym.file.bytes src) (s.runtime.bytes src) = .ok r.names := by
  obtain ⟨_,_,sym,n⟩ := read_parts reading
  obtain ⟨s⟩ := symbol_support sym
  exact ⟨s,(s.names _ _ _).mp n⟩

def ReadsBoth (src : ByteArray) (refs : Array (Nat × ByteArray)) (syms : Array (Option ByteArray)) : Prop :=
    ∃ (r : Read) (ss : List Span) (s : Support r.head src.size r.rows), read src = .ok (r,ss) ∧
      StoredRunpath.names r.head.v.format (r.sym.file.bytes src) (r.head.pool.file.bytes src) = .ok syms ∧
      StoredRunpath.names r.head.v.format (r.sym.file.bytes src) (s.runtime.bytes src) = .ok syms ∧
      refStrings (r.head.pool.file.bytes src) r.rows.toArray = .ok refs ∧
      refStrings (s.runtime.bytes src) r.rows.toArray = .ok refs

theorem observed (ok : observe src = .ok (refs,syms)) : ReadsBoth src refs syms := by
  unfold ReadsBoth
  unfold observe at ok
  cases e : read src with
  | error why => simp [e,bind,Except.bind] at ok
  | ok pair =>
    obtain ⟨r,ss⟩ := pair
    obtain ⟨s,l,m⟩ := read_names e
    cases f : refStrings ((r.head.commonPool r.rows).bytes src) r.rows.toArray with
    | error why => simp [e,f,bind,Except.bind] at ok
    | ok ns =>
      obtain ⟨rfl,rfl⟩ := (by simpa [e,f,bind,Except.bind,pure,Except.pure] using ok : ns = refs ∧ r.names = syms)
      exact ⟨r,ss,s,rfl,l,m,(s.refs src _).mp f⟩
end Patchelf.Elf.ClassView.CommonPool
