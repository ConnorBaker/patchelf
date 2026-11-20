import FittingRoots
import PrefixParser
open Patchelf.Elf ClassView StoredNeeded ResolutionCache.Phases CacheRoles
namespace CacheFitImage

private theorem extendLicense {src : ByteArray} {e : ElfFile} {ws : Words} {reads : List Span}
    (old : Licensed (FileTrailer.split src e).body ws reads) (valid : Licensed src ws []) :
    Licensed src ws reads := by
  let body := (FileTrailer.split src e).body
  obtain ⟨le,eq⟩ := splitBodyBytes src e
  refine ⟨valid.1,?_⟩
  intro r hr
  obtain ⟨room,keep⟩ := old.2 r hr
  refine ⟨Nat.le_trans room le,?_⟩
  intro w hw j lo hi
  have val := keep w hw j lo hi
  rw [eq,DormantFrame.extract_at _ _ _ _ (by omega),Nat.zero_add] at val
  exact val

/-- Combine the same actual VERNEED walk on the source body and the erased body,
    extending to the full original only inside its licensed read windows. -/
theorem fittingLive {src : ByteArray} {e : ElfFile} {erase fit : Words} {f : Format} {r : NeedRoot}
    (join : Licensed src (fit++erase) []) (ev : Licensed src erase [])
    (eb : Licensed (FileTrailer.split src e).body erase [])
    (old : ∃ pool, r.linked=some (3,pool) ∧ Licensed (FileTrailer.split src e).body erase [pool] ∧
      LiveRoot (FileTrailer.split src e).body erase f r)
    (next : LiveRoot (emit (FileTrailer.split src e).body erase) fit f r) :
    LiveRoot src (fit++erase) f r := by
  let body := (FileTrailer.split src e).body
  let clean := emit body erase
  obtain ⟨less,pre⟩ := splitBodyBytes src e
  change body.size ≤ src.size at less
  have window (s : Span) (h : s.pos+s.len ≤ body.size) : s.bytes src = s.bytes body :=
    slice_prefix src body body.size pre h
  have scalar (s : Span) (h : s.pos+s.len ≤ body.size) : f.read src s.pos s.len = f.read body s.pos s.len := by
    change f.read src (s.pos+0) s.len = f.read body (s.pos+0) s.len
    rw [← s.read_bytes src (Nat.le_trans h less) f 0 s.len (by omega),window s h,
      s.read_bytes body h f 0 s.len (by omega)] <;> simp
  have both {ss : List Span} (first : Licensed body erase ss) (second : Licensed clean fit ss) :
      Licensed src (fit++erase) ss := joinedWindows join eb (extendLicense first ev) second
  obtain ⟨p,hp,pk,pool,ws,rs,hp',ar,pr,walk,rights,each⟩ := old
  obtain ⟨p',ws',rs',hp'',_,_,walk',rights',each'⟩ := next
  obtain rfl := (Prod.mk.inj (Option.some.inj (hp'.symm.trans hp))).2
  obtain rfl := (Prod.mk.inj (Option.some.inj (hp'.symm.trans hp''))).2
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj
    (((versions f r.area r.area.pos r.count).replay walk (fun s hs => emit_read rights hs)).symm.trans walk'))
  have pw := window pool ((pk.2 pool (by simp)).1)
  have pc : pool.bytes clean = pool.bytes body := emit_read pk (by simp)
  have name {i : Nat} (a : LiveName body erase pool i) (b : LiveName clean fit pool i) :
      LiveName src (fit++erase) pool i := by
    obtain ⟨n,hn,ka⟩ := a
    obtain ⟨m,hm,kb⟩ := b
    rw [pc,hn] at hm
    cases hm
    exact ⟨n,by rwa [pw],both ka kb⟩
  have larger {s : Span} (h : s.within body.size = true) : s.within src.size = true := by
    simpa only [Span.within,decide_eq_true_eq] using (Nat.le_trans (of_decide_eq_true h : s.pos+s.len≤body.size) less)
  refine ⟨pool,ws,rs,hp',larger ar,larger pr,(versions _ _ _ _).replay walk (fun s h => window s (rights.2 s h).1),
    both rights rights',?_⟩
  intro w hw
  obtain ⟨kw,nw,req,tr,rd,kt,aux⟩ := each w hw
  obtain ⟨kw',nw',req',tr',rd',kt',aux'⟩ := each' w hw
  have ww := (kw.2 w (by simp)).1
  have cv := w.read_congr (emit_read kw (by simp)) ww (by simp) f w.pos w.len (by omega) (by omega)
  change f.read clean w.pos w.len = _ at cv
  change (requirementAt f r.area ⟨true,w,⟨pool.bytes clean⟩,⟨pool.bytes clean⟩⟩).run clean = _ at rd'
  rw [pc] at rd'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj
    (((requirementAt _ _ _).replay rd (fun s hs => emit_read kt hs)).symm.trans rd'))
  refine ⟨both kw kw',?_,req,tr,?_,both kt kt',?_⟩
  · rw [scalar w ww]; apply name nw
    simpa only [← cv] using nw'
  · rw [pw]
    exact (requirementAt _ _ _).replay rd (fun s hs => window s (kt.2 _ hs).1)
  · intro s hs
    have mem := List.mem_of_mem_drop hs
    rw [window s (kt.2 _ mem).1]
    apply name (aux s hs)
    have one := aux' s hs
    rw [← emit_read kt mem]
    exact one
end CacheFitImage
#print axioms CacheFitImage.fittingLive
