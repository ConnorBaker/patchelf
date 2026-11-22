import StoredPolicy
import TrailerTransport
open Patchelf Elf ClassView MappedPathSet CLI FileTrailer
namespace StoredPolicy
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private theorem ioLeft (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl

def StableHoles (src body : ByteArray) (parts : Input) : Prop :=
  (parts.holes.filter (hasData src)).isEmpty=true ∨ ∃ t, parse body=.ok t ∧
    (ownership body t.elf).stop ≤ body.size ∧ ∀ r ∈ parts.holes.filter (hasData src),
      (ownership body t.elf).ranges.any (fun s => r.start < s.stop && s.start < r.stop)=false ∧
      r.stop ≤ body.size ∧ src.extract r.start r.stop = body.extract r.start r.stop

theorem restoreStable (whole : parts.body=src) (holes : StableHoles src body parts) :
    restorePathOutput a opts src e parts body=pure body := by
  by_cases same : body=src
  · simp [restorePathOutput,same]
  · have proof : restore src e parts body=.ok body := by
      rcases holes with clear | ⟨t,parsed,bound,keep⟩
      · simp [restore,whole,clear,same,pure,Except.pure,bind,Except.bind]
      · have h := Research.CacheTrailer.restore_tail (original:=e) (whole ▸ same) parsed bound keep
        simpa [whole,ByteArray.copySlice_eq_append] using h
    simp [restorePathOutput,same,proof,whole,IO.ofExcept,ioLeft]

/-- The preferred FILE decision runs the actual stored result and its actual restoration.
A full original body with empty nonzero-hole support needs no target measurement. -/
theorem preferred (input : ordinaryPathInput a src=pure pe)
    (mode : a.has "--no-clobber-old-sections"=false)
    (chosen : storedMode? src ((a.pathValue "--set-rpath").getD ByteArray.empty) pe.elf opts.forceRpath=some body)
    (original : pathNameSource src=.ok (some s))
    (holes : body ≠ src → StableHoles src body (split src pe.elf)) :
    preferredPathOutput a opts src=pure body ∧
    (body=src ∨ (validateBytes body).isOk=true) ∧ ∃ t, pathNameSource body=.ok (some t) ∧ (policies t==policies s)=true := by
  obtain ⟨d,roles,_⟩ := equations original chosen
  have restoreOK : restorePathOutput a opts src pe.elf (split src pe.elf) body=pure body := by
    by_cases eq : body=src
    · simp [restorePathOutput,eq]
    · exact restoreStable (d.resolve_left eq).1 (holes eq)
  exact ⟨by simp [preferredPathOutput,input,ioLeft,mode,chosen,restoreOK],d.imp_right And.right,roles⟩
end StoredPolicy
