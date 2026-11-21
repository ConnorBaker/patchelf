import TargetSupport
open Patchelf Elf ClassView StoredNeeded MappedPathSet I386Image PoolIndex PoolSource
set_option linter.unusedSimpArgs false
namespace MovedVersions
open MappedRequirements
abbrev File := SourceReads.File
def word (fetcher : Span → Q ByteArray) (f : Format) (s : Span) : Q Nat := do
  return f.read (← fetcher s) 0 s.len
def vers (fetcher : Span → Q ByteArray) (f : Format) (v : Span) (pos : Nat) : Nat → Q (List Span)
  | 0 => pure []
  | n+1 => do
    guardQ (pos+16 ≤ v.pos+v.len) "truncated version header"
    let next ← word fetcher f ⟨pos+12,4⟩
    guardQ (if n == 0 then next == 0 else next ≥ 16 && next%4 == 0) "version count or link differs"
    return ⟨pos+4,4⟩ :: (← vers fetcher f v (pos+next) n)

def aux (fetcher : Span → Q ByteArray) (f : Format) (extent : Span) (s : Site) (pos : Nat) :
    Nat → Q (List (Nat × Auxiliary))
  | 0 => pure []
  | n+1 => do
    guardQ (extent.pos ≤ pos && pos+16 ≤ extent.pos+extent.len) "version auxiliary outside elected extent"
    let raw ← fetcher ⟨pos,16⟩
    let (item,stride) ← liftE (auxiliaryAt f s raw (n == 0))
    return item :: (← aux fetcher f extent s (pos+stride) n)

def req (fetcher : Span → Q ByteArray) (f : Format) (extent : Span) (s : Site) : Q (Nat × List (Nat × Auxiliary)) := do
  let base := s.word.pos-4
  let first ← fetcher ⟨base,4⟩
  let off ← word fetcher f ⟨base+8,4⟩
  let (rev,count) ← liftE (descriptor f first off extent.len)
  return (rev,← aux fetcher f extent s (base+off) count)



def fixed (bs : ByteArray) (q : Q α) : Q α :=
  ⟨fun _ => q.run bs,by intro _ _ _ _ h _; exact h⟩
theorem fixed_bind (bs : ByteArray) (q : Q α) (k : α → Q β) :
    fixed bs (q >>= k) = (fixed bs q >>= fun x => fixed bs (k x)) := rfl
def slice (b : File) (s : Span) : Q ByteArray :=
  ⟨fun _ => .ok (b.window s,[s]),by intro _ _ _ _ h _; exact h⟩
theorem flift (b : ByteArray) (x : Except String α) : fixed b (liftE x) = liftE x := by cases x <;> rfl
theorem fguard (b : ByteArray) (x : Bool) (e : String) : fixed b (guardQ x e) = guardQ x e := flift ..
theorem fpure (b : ByteArray) (x : α) : fixed b (pure x : Q α) = pure x := rfl
theorem ff (b : ByteArray) (s : Span) : fixed b (fetch s) = slice (SourceReads.actual b) s := rfl
theorem fw (b : ByteArray) (f : Format) (s : Span) :
    fixed b (scalar f s) = word (slice (SourceReads.actual b)) f s := rfl
theorem vers_actual (b f v p n) : vers (slice (SourceReads.actual b)) f v p n = fixed b (versions f v p n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [vers,versions,fixed_bind,ih,fguard,flift,fpure,ff,fw]
theorem aux_actual (b f v s p n) : aux (slice (SourceReads.actual b)) f v s p n = fixed b (chainAt f v s p n) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [aux,chainAt,fixed_bind,ih,fguard,flift,fpure,ff,fw]
theorem req_actual (b f v s) : req (slice (SourceReads.actual b)) f v s = fixed b (requirementAt f v s) := by
  simp only [req,requirementAt,aux_actual,fixed_bind,fw,ff,flift,fpure]
end MovedVersions
