import FileRealization
open Editor Header Dynamic
open private Image Image.ps Image.pool Image.strtab Image.references Image.editReads Reference readings
  image keepDynamicObjects windows require hasProgram assign retainIndices pathRetirement place from Editor.Dynamic
namespace Fit
def assignWords (f : Editor.Header.Format) (pool : ByteArray) (rs : List _) (req : Editor.Dynamic.Request) (keep : Bool) := do
  let (p,os) ← assign f pool rs req keep
  return (p,os.map Prod.fst)
theorem assignWords_some {f pool rs req keep p ws} (h : assignWords f pool rs req keep = .ok (p,ws)) :
    ∃ os, assign f pool rs req keep = .ok (p,os) ∧ os.map Prod.fst = ws := by
  cases a : assign f pool rs req keep with
  | error _ => simp [assignWords,a,bind,Except.bind] at h
  | ok v =>
    obtain ⟨p',os⟩ := v
    obtain ⟨rfl,rfl⟩ : p' = p ∧ os.map Prod.fst = ws := by simpa [assignWords,a,bind,Except.bind,pure,Except.pure] using h
    exact ⟨_,rfl,rfl⟩
theorem fileRealization {src req page v rs support clean pool indices moves fresh again ws}
    (input : image src = .ok v) (refs : Image.references v src = .ok rs) (program : hasProgram (Image.ps v) = true)
    (reads : Image.editReads v src rs req = .ok support) (retire : pathRetirement v src support.2 rs req false = .ok clean)
    (chosen : assignWords (format src) (emit (Image.pool v) clean) rs req false = .ok (pool,indices))
    (unmarked : cacheMarker src = false) (permitted : preserves src support.2 indices = true)
    (placed : place v src pool page (some support) false = .ok moves)
    (ordered : indices ++ clean.map (fun (i,b) => ((Image.strtab v).file.pos+i,b)) ++ moves = ws)
    (geom : image (emit src ws) = .ok fresh) (objects : keepDynamicObjects v fresh src (emit src ws) = .ok ())
    (reference : Image.references fresh (emit src ws) = .ok again) (names : readings again = (readings rs).map req)
    (store : (windows v fresh (emit src ws) clean).all (fun w => decide (w.2.1 = w.1 ∧ w.2.2 = w.1)) = true)
    (fixed : (!clean.isEmpty && !moves.isEmpty) = false) :
    edit src req page = .ok (emit src ws) := by
  obtain ⟨offered,h,he⟩ := assignWords_some chosen
  apply licensedRealization input refs program reads retire h unmarked _ placed ordered geom objects reference names store fixed
  rw [←he] at permitted ⊢
  simp [retainIndices,permitted]; rfl
end Fit
