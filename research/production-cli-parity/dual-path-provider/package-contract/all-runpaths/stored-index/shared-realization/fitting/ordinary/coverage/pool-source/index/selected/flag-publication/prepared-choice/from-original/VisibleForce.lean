import NormalForce
import TwoCandidates
import RejectPayload
open Patchelf Elf ClassView MappedPathSet PoolSource StoredNeeded I386Image CLI PackageRpath.Publication
namespace Moved.Publication

def DifferentOS (src out : ByteArray) : Prop :=
  out ≠ src ∧ ∃ old new, osPathPayloads src=.ok old ∧ osPathPayloads out=.ok new ∧ (old == new)=false

def Visible (src raw out : ByteArray) (pe : ParsedElf) : Prop :=
  ∀ (dest file : String) (opts : Options) (wp w₀ w₁ w₂ : Void IO.RealWorld) (x y : ByteArray),
    let a := forceArgs raw dest #[file]
    opts.forceRpath=true → opts.pageSize=none →
    IO.FS.readBinFile ⟨file⟩ wp=.ok src w₀ →
    preferredPathOutput a opts src w₀=.ok x w₁ → DifferentOS src x →
    ordinaryPathBody a opts src false pe w₁=.ok y w₂ → DifferentOS src y →
    flagFile a opts ⟨file⟩ wp =
      (do writeOutput (opts.outputPath.getD ⟨file⟩) out; warnKeptSymbol src out : IO Unit) w₂

def visible (src raw : ByteArray) : E {r : Requested.Result src raw //
    ∃ pe, parse src=.ok pe ∧ Requested.validation r.move.clean=.ok r.move.clean ∧ Visible src raw r.move.clean pe} := do
  let ⟨r,witness⟩ ← normal src raw
  return ⟨r,by
    obtain ⟨pe,parsed,valid,⟨cls,little,arch⟩,dispatch⟩ := witness
    refine ⟨pe,parsed,valid,?_⟩
    intro d f opts w w₀ w₁ w₂ x y _ force page read preferred hx typed hy
    obtain ⟨dx,_,_,ox,nx,bx⟩ := hx
    obtain ⟨dy,_,_,oy,ny,by'⟩ := hy
    obtain ⟨_,p⟩ := rejectPayload raw src x d #[f] opts ⟨f⟩ cls little arch dx ox nx bx
    obtain ⟨_,t⟩ := rejectPayload raw src y d #[f] opts ⟨f⟩ cls little arch dy oy ny by'
    exact (dispatch d f opts w w₀ force page read).trans (twoDenied _ _ _ _ _ _ _ _ _ preferred p typed t)⟩
end Moved.Publication
