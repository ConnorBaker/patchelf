import VersionFields
import Editor.ResolutionNote
open Editor Header ResolutionNote
open private Retains from Editor.ResolutionNote

theorem originalSize {src out pt ps st ss e} (retained : Retains src out)
    (dir : readDirectory src = .ok ((pt,ps),(st,ss))) (row : e ∈ ss.toList) (file : e.kind ≠ 8) :
    src.size ≤ out.size :=
  retained dir row file (fun b => src.size ≤ b.size)
    (fun _ _ h => Nat.le_trans h (Fit.emit_grows _ _)) (Nat.le_refl _)
#print axioms originalSize
