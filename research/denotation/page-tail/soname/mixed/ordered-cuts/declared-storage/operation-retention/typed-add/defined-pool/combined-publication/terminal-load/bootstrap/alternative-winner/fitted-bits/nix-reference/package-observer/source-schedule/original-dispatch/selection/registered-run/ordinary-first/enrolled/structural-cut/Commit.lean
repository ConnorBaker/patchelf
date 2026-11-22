import Shared
open Patchelf Elf ClassView MappedPathSet CLI
namespace StructuralSet
structure Original (src raw : ByteArray) : Prop where
  header : src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183
  roles : ∃ s, pathNameSource src = .ok (some s) ∧
    PathOccurrences.evidence src raw false = .ok (.registered (some s)) ∧ hasRequestRole s raw = true
  cache : ∃ p, parse src = .ok p ∧ ResolutionCache.cacheOwner src p.elf = .ok none

/-- Acquire original facts where the incumbent caller has not exposed them. -/
def fromOriginal (src raw : ByteArray) : Option (PLift (Original src raw)) := do
  if h : src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183 then
    match hp : parse src with
    | .ok p =>
      match hc : ResolutionCache.cacheOwner src p.elf with
      | .ok none =>
        match hs : pathNameSource src with
        | .ok (some s) =>
          if hr : s.worlds.any (fun (_,rs) => rs.any (fun role =>
              role.strings.any (fun (tag,x) => pathTag tag && x.isNone))) = false ∧ hasRequestRole s raw = true then
            return ⟨⟨h,⟨s,hs,by simp [PathOccurrences.evidence,hs,hr.1,pure,Except.pure];rfl,hr.2⟩,p,hp,hc⟩⟩
          else none
        | _ => none
      | _ => none
    | _ => none
  else none

/-- Replace the actual successful preflight's commit, with the original refusal continuation. -/
def commit (src raw proposed : ByteArray) (dest file : String) (keep : Bool) (cfg : Options)
    (mode : cfg.forceRpath = false) (enrolled : cfg.consumers = [PackageSet.observe raw])
    (path : System.FilePath) (ready : ByteArray × Option ByteArray)
    (ok : pathOrNeededBytes (OrdinaryRun.args raw dest file keep) cfg src proposed = .ok ready)
    (refuse : IO.Error → IO Unit) : IO Unit :=
  let a := OrdinaryRun.args raw dest file keep
  if eq : ready.1 = proposed ∧ proposed ≠ src then
    match fromOriginal src raw with
    | some ⟨cert⟩ => commitChecked a cfg path src ready (by
        obtain ⟨s,hs,elected,hr⟩ := cert.roles
        obtain ⟨p,hp,hc⟩ := cert.cache
        rw [checkFileContext,enrolled]
        change ((PackageSet.observe raw).check src ready.1 >>= fun _ => Except.ok ()) = _
        have pair : ready = (proposed,ready.2) := Prod.ext eq.1 rfl
        rw [eq.1,registered src raw proposed dest file keep cfg cert.header.1 cert.header.2.1
          cert.header.2.2 mode hs elected hp hc hr eq.2 (ok.trans (congrArg Except.ok pair))]
        rfl)
    | none => commitPrepared a cfg path src ready refuse
  else commitPrepared a cfg path src ready refuse

theorem commit_eq (src raw proposed dest file keep cfg mode enrolled path ready ok refuse) :
    commit src raw proposed dest file keep cfg mode enrolled path ready ok refuse =
      commitPrepared (OrdinaryRun.args raw dest file keep) cfg path src ready refuse := by
  unfold commit
  split
  · split
    · symm; apply OrdinaryChoice.approved
    · rfl
  · rfl
end StructuralSet
