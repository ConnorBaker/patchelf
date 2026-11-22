import Accepted
import NamedValidation
open Patchelf Elf CLI ClassView MappedPathSet StoredNeeded StoredPreflight
namespace RoleAppend
attribute [local instance] ClassView.byteArrayLawfulBEq

def options (dest : String) : Options := {outputPath:=some dest}

structure Offer (src arg out : ByteArray) (dest file : String) where
  original : Receipt src arg out
  target : PathNameSource
  after : pathNameSource out = .ok (some target)
  requested : normalize target.meaning = expected arg original.source
  retained : acceptMeaning src out original.source target (expected arg original.source) = .ok ()
  typed : TypedNames out original.elf original.named
  chosen : addPathRequest? (args arg dest file) src original.elf = some (.perRole original.source arg original.named)
  ready : storedRoleAppend (args arg dest file) (options dest) src original.elf original.source arg original.named = .ok out

private theorem lane (q : Receipt src arg out) (dest file : String) (run rp : List ByteArray)
    (hr : Run.dynStrings q.elf .runpath=.ok run) (hp : Run.dynStrings q.elf .rpath=.ok rp)
    (enrol : (!q.source.linked.isEmpty && !q.source.worlds.isEmpty && q.source.worlds.all (fun (_,rs) => !rs.isEmpty))=true)
    (old := run.getLast? <|> rp.getLast?) (ho : old = (run.getLast? <|> rp.getLast?) := by rfl)
    (agrees := fun (r : PathNameRole) => (ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1 == old.map some)
    (ha : agrees = (fun r => (ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1 == old.map some) := by rfl)
    (different : (q.source.linked.all agrees && q.source.worlds.all (fun (_,rs) => rs.all agrees))=false)
    (hn : appendPathComponent (old.getD {}) arg=q.named) :
    addPathRequest? (args arg dest file) src q.elf = some (.perRole q.source arg q.named) := by
  subst agrees old
  have one : (args arg dest file).values.filter (fun kv => kv.1 == "--add-rpath") = [("--add-rpath",.inr arg)] := rfl
  have noSet : (args arg dest file).pathValue "--set-rpath"=none := rfl
  have pureSet : ({(args arg dest file) with values := ("--set-rpath",.inr arg) :: ((args arg dest file).values.filter (fun kv => kv.1 != "--add-rpath"))}).ordinaryPathSet=true := rfl
  simp only [addPathRequest?,one,noSet,pureSet,hr,hp,q.elected,Except.toOption,Option.isNone_none,guard,
    if_true,Option.bind_eq_bind,Option.bind_some,enrol,different,Bool.false_eq_true,if_false,hn]
  rfl

private theorem returns (q : Receipt src arg out) (dest file : String) (t : PathNameSource)
    (model : TypedNames out q.elf q.named) (nod : noDefs q.source=true) (nt : noDefs t=true)
    (after : pathNameSource out=.ok (some t)) (acc : acceptMeaning src out q.source t (expected arg q.source)=.ok ())
    (prepared : pathOrNeededBytes (args arg dest file) (options dest) src out=.ok (out,none))
    (plain : (!arg.isEmpty && !arg.data.contains 0)=true)
    (role : (rolesOf q.source).all (fun r => (paths r.strings).size == 1 &&
      (ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1.join.isSome)=true) :
    storedRoleAppend (args arg dest file) (options dest) src q.elf q.source arg q.named=.ok out := by
  obtain ⟨nd,n₁,n₂⟩ := model.dependencies .needed (by simp)
  obtain ⟨sn,s₁,s₂⟩ := model.dependencies .soname (by simp)
  have first : (!((options dest).forceRpath) && (args arg dest file).flags.isEmpty &&
      (args arg dest file).values.all (fun (k,_) => k == "--add-rpath" || k == "--output") &&
      !arg.isEmpty && !arg.data.contains 0)=true := plain
  simp only [noDefs,←rolesOf.eq_def] at nod nt
  unfold storedRoleAppend
  rw [first]
  simp only [nod,←rolesOf.eq_def,role,q.electedNamed,q.prepared,q.sharedField,need,
    if_true,bind,Except.bind,pure,Except.pure]
  rw [← q.extended]
  change (storedFromPlan src arg q.plan ((goalsFor q.source arg).push q.named) >>= _) = _
  rw [q.stored]
  change (pathOrNeededBytes (args arg dest file) (options dest) src out >>= _) = _
  rw [prepared]
  simp only [bind,Except.bind,model.validated,Except.mapError,after,nt,if_true,
    ← expected.eq_def,acc,model.exactParse,model.runpath,model.rpath]
  simp [n₁,n₂,s₁,s₂,bind,Except.bind,pure,Except.pure]

def offer (src arg : ByteArray) (dest file : String) : Except String ((out : ByteArray) × Offer src arg out dest file) := do
  let ⟨out,q,t,after,effect,same⟩ ← fresh src arg
  let model ← typedNames src q
  let ⟨nod,nt,acc⟩ ← retained q t after effect same
  let ⟨narrow⟩ ← check (src[4]?=some 2 ∧ src[5]?=some 1 ∧ src[18]?=some 183 ∧ Licensed src q.words [⟨4,1⟩]) "expected retained ELF64 little-endian AArch64 identification"
  let ⟨plain⟩ ← check ((!arg.isEmpty && !arg.data.contains 0)=true) "expected a plain component"
  let ⟨role⟩ ← check ((rolesOf q.source).all (fun r => (paths r.strings).size == 1 &&
    (ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1.join.isSome) = true) "requires one readable path per role"
  let ⟨run,hr⟩ ← marked (Run.dynStrings q.elf .runpath)
  let ⟨rp,hp⟩ ← marked (Run.dynStrings q.elf .rpath)
  let old := run.getLast? <|> rp.getLast?
  let agrees := fun (r : PathNameRole) => (ShrinkPath.occurrences r.strings Prod.fst Prod.snd).1 == old.map some
  let ⟨enrol⟩ ← check ((!q.source.linked.isEmpty && !q.source.worlds.isEmpty &&
    q.source.worlds.all (fun (_,rs) => !rs.isEmpty)) = true) "missing original path roles"
  let ⟨different⟩ ← check ((q.source.linked.all agrees && q.source.worlds.all (fun (_,rs) => rs.all agrees))=false) "uniform named path belongs to SET"
  have hn : appendPathComponent (old.getD {}) arg = q.named := by
    simpa [old,hr,hp,bind,Except.bind,pure,Except.pure] using q.namedRequest
  have chosen := lane q dest file run rp hr hp enrol old rfl agrees rfl different hn
  have prepared := RoleAppend.ready q dest file (options dest) narrow.1 narrow.2.1 narrow.2.2.1 narrow.2.2.2
  have done' := returns q dest file t model nod nt after acc prepared plain role
  return ⟨out,q,t,after,effect,acc,model,chosen,done'⟩
end RoleAppend
#print axioms RoleAppend.offer
