import OneChoose
import SourceCertificate
import RoleReloc
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.ClassView.MappedPathSet Patchelf.Elf.Encoder Patchelf.CLI FirstStage
namespace ChangedRole
deriving instance DecidableEq for LoadPages
deriving instance DecidableEq for Segment
deriving instance DecidableEq for View
deriving instance DecidableEq for PathNameRole
deriving instance DecidableEq for PathNameSource

def candidate (opts : Options) (src path : ByteArray) (p : ParsedElf) : Except String ByteArray := do
  match ← (replacePathRowsBytes opts src p.elf path).mapError CliError.message with
  | .bytes b => return b
  | _ => throw "expected search-path bytes"

def Effect (opts : Options) (src path : ByteArray) : Prop :=
  ∃ pe before target out, parse src = .ok pe ∧ pathNameSource src = .ok (some before) ∧
    chooseSet src (some before) path opts.forceRpath (candidate opts src path pe) = .ok out ∧
    src ≠ out ∧ pathNameSource out = .ok (some target) ∧
    normalize target.meaning = setMeaning before.meaning path opts.forceRpath

def useful (opts : Options) (src path : ByteArray) : Except String (PLift (Effect opts src path)) := do
  let q ← prepareCertificate opts src path
  let pe := q.parsed
  let t := syncDtStrszInFile (placed src pe.elf q.edit)
  let v := electedView t
  let out := encodeEditWith opts.pageSize pe.elf q.edit (some src)
  let roots := v.sections.toList.filter (fun s => s.kind == 6 || s.kind == 11)
  let ⟨kinds⟩ ← requireFact "independent DYNSYM/DYNAMIC owners" (roots = [q.dyn,q.sym] ∨ roots = [q.sym,q.dyn])
  let ⟨empty⟩ ← requireFact "empty path" (path.isEmpty = false)
  let ⟨absent⟩ ← requireFact "placed DYNAMIC" (∀ i : Fin v.segments.size, plannedProgram t i .kind ≠ 2)
  match sv : view src, initial : pathNameSource src with
  | .ok svw, .ok (some before) =>
    let some role := before.linked[0]? | throw "missing linked DYNAMIC"
    let some hash := role.rows[0]? | throw "missing hash"
    let some p := role.rows[1]? | throw "missing pool"
    let some sy := role.rows[2]? | throw "missing symbols"
    let some n := role.rows[3]? | throw "missing size"
    let obj := roleAt role.extent role.pool (originalRows hash.2 p.2 sy.2 n.2) #[]
    let ⟨original⟩ ← requireFact "additional original name or runtime roles" (before = single svw obj)
    let ⟨direct⟩ ← requireFact "class or runtime" (svw.format = little ∧ svw.dynamicExtents src svw.pht.pos = #[])
    let .ok [(r,area)] := pools src before | throw "additional original pool owner"
    let ⟨ps⟩ ← requireFact "original cleanup role" (pools src before = .ok [(obj,area)])
    return ⟨by
      obtain ⟨sz,bytes,after⟩ := q.roles ⟨kinds⟩
      obtain ⟨written,_,_⟩ := q.result
      have act : candidate opts src path pe = .ok out := by simp [candidate,pe,out,written,Except.mapError,Bind.bind,Except.bind,Pure.pure,Except.pure]
      have fresh := elected opts.pageSize src pe.elf q.edit q.ready.mask q.ready.fits q.ready.width q.ready.separate q.ready.geometry
      have free := noExtents v out (fun i hi => fun eq => absent ⟨i,hi⟩ ((emittedKind opts.pageSize src pe.elf q.edit q.ready i hi).symm.trans eq))
      have retained := keepsRelocs src out svw v sv fresh direct.1 rfl direct.2 free
      rw [original] at ps initial
      obtain ⟨run,different,effect⟩ := changedChoice src out path svw v role.extent q.dyn.file role.pool bytes
        hash.2 p.2 sy.2 n.2 q.hash q.poolVA q.symbolsVA sz opts.forceRpath area (candidate opts src path pe)
        empty initial after ps retained act
      exact ⟨pe,_,_,out,q.original,initial,run,different,after,effect⟩⟩
  | _, _ => throw "not an acquired object"
end ChangedRole
#print axioms ChangedRole.useful
