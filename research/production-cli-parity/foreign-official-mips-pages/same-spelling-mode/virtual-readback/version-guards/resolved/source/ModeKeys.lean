import Patchelf.Elf.ClassPathSlot
open Patchelf Elf ClassView MappedRequirements StoredNeeded
namespace Fields.VersionGrowth
def entryKey (e : MappedRequirements.Entry) := (e.provider,e.requirement)
def confirm (P : Prop) [Decidable P] (err : String) : Except String (PLift P) :=
  if h : P then .ok ⟨h⟩ else .error err
def readOk (x : Except String α) : Except String {v // x=.ok v} :=
  match x with | .error e => throw e | .ok v => return ⟨v,rfl⟩

private def nonpaths (r : Role) := r.strings.filter (fun (k,_) => !pathTag k)
abbrev roleKey (r : Role) := (nonpaths r, r.requirements.map entryKey, r.definitions,
  r.symbols, !(r.dynamic.2.any (·.1 == 0x6ffffffc)))

theorem group_eq {as bs : List Role} (f : Format) (h : as.map roleKey=bs.map roleKey) :
    (as.map nonpaths,rolesMeaning f as [])=(bs.map nonpaths,rolesMeaning f bs []) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have eq := List.cons.inj h
      have tail := ih eq.2
      have head := eq.1
      simp only [roleKey,Prod.mk.injEq] at head
      obtain ⟨strings,req,defs,symbols,active⟩ := head
      change (as.map nonpaths,rolesMeaning f as [])=(bs.map nonpaths,rolesMeaning f bs []) at tail
      simp only [rolesMeaning,meaning,MappedDefinitions.meaning,Prod.mk.injEq] at tail ⊢
      obtain ⟨names,dem,ds,sym,ix⟩ := tail
      have aKeys : a.requirements.map (fun e => (rename [] e.provider,e.requirement))=
                   b.requirements.map (fun e => (rename [] e.provider,e.requirement)) := by
        change a.requirements.map entryKey=b.requirements.map entryKey
        exact req
      have slots : a.requirements.map (fun e => (e.provider,e.requirement.2))=
                   b.requirements.map (fun e => (e.provider,e.requirement.2)) := by
        simpa only [List.map_map,Function.comp_def,entryKey] using congrArg (List.map (fun x => (x.1,x.2.2))) req
      simp only [List.map_cons,strings,names,aKeys,dem,defs,ds,symbols,sym,slots,active,ix,and_self]


end Fields.VersionGrowth
