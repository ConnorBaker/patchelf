import DataRoles
open Patchelf Elf ClassView MappedPathSet CLI PackageRpath.Publication
namespace Winner
local instance : LawfulBEq ByteArray := byteArrayLawfulBEq

private theorem ex (x : α) : (pure x : Except String α) = .ok x := rfl
private theorem eb (x : α) (f : α → Except String β) : (Except.ok x >>= f) = f x := rfl
private theorem ip (x : α) : (pure x : Id α) = x := rfl
private theorem ib (x : α) (f : α → Id β) : (x >>= f : Id β) = f x := rfl
attribute [local irreducible] pathNameSource initialObjectsAt PathVersionNeeds.checkAfter osPathPayloads
  PathOccurrences.evidence PathOccurrences.goal keptUnnamedSymbol? normalize mapStrings
  retainObjectValues retainRuntimeRelocations warnKeptSymbol ordinaryI386Imports policies

private theorem pieces {x : Except String α} {f : α → Except String β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,h⟩

private theorem failBind (why : String) (f : α → Except String β) :
    (throw why >>= f : Except String β) = .error why := rfl
private theorem unfilter (m : PathNameMeaning) :
    mapStrings (fun refs => refs.filter (fun x => !(x.1 == 1 && (!true || false || false)) && !(x.1 == 14 && false))) m = m := by
  have k (r : PathStrings) : r.filter (fun x => !(x.1 == 1 && (!true || false || false)) && !(x.1 == 14 && false)) = r := by
    apply Array.filter_eq_self.mpr
    simp
  unfold mapStrings
  simp only [k,Array.map_id_fun',List.map_id_fun',id_eq]


def Observed (src text : ByteArray) (s : PathNameSource) (force : Bool)
    (pair : ByteArray × Option ByteArray) : Prop :=
  ∃ t, pathNameSource pair.1 = .ok (some t) ∧ normalize t.meaning = setMeaning s.meaning text force ∧
    PathVersionNeeds.check src s pair.1 t = .ok () ∧
    (∃ old new, initialObjectsAt src s = .ok old ∧ initialObjectsAt pair.1 t = .ok new ∧
      retainObjectValues src pair.1 old new = .ok ()) ∧
    (∃ a b, osPathPayloads src = .ok a ∧ osPathPayloads pair.1 = .ok b ∧ (a == b)=true) ∧
    pair.2 = some pair.1

structure Source (src text : ByteArray) (s : PathNameSource) (force : Bool) : Prop where
  cls : src[4]? = some 2
  little : src[5]? = some 1
  machine : src[18]? = some 183
  plain : text.data.contains 0 = false
  single : PathOccurrences.multiple s = false
  original : pathNameSource src = .ok (some s)
  enrolled : PathOccurrences.evidence src text force = .ok (.registered (some s))
  diff : (normalize s.meaning == setMeaning s.meaning text force) = false

theorem readWinner (p : Source src text s opts.forceRpath)
    (ready : pathBytes (forceArgs text dest files) opts src out=.ok pair) :
    Observed src text s opts.forceRpath pair := by
  obtain ⟨cls,little,machine,plain,single,original,enrolled,diff⟩ := p
  have lower : lowerExecHeaders src out (opts.pageSize.getD 4096) = none := by
    unfold lowerExecHeaders
    change Option.bind (guard (src[16]? == some 2 && src[18]? == some 62)) _ = none
    have off : (guard (src[16]? == some 2 && src[18]? == some 62) : Option Unit) = none := by
      simp [machine,guard]; rfl
    rw [off]; rfl
  have keep : retainStartupTable src out opts.pageSize = .ok out := by
    simp [retainStartupTable,machine,ex]
  have noNul : (0 : UInt8) ∉ text.data := by simpa using plain
  have requested : PathOccurrences.goal src s text opts.forceRpath = .ok (setMeaning s.meaning text opts.forceRpath) := by
    simp [PathOccurrences.goal,single,visible_of_plain text plain,setMeaning,ex]
  simp [pathBytes,flagBytes,cls,little,
    ordinaryI386Imports,ordinaryI386Set,publishedMipsRoles,retainMipsRoles,linuxMips32,checkPathStringRoles,
    forceArgs,FlagArgs.ordinaryPathSet,FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,FlagArgs.bytesValue,
    FlagArgs.byteStrings,List.lookup,keep,lower,requested,enrolled,PathOccurrences.checkCounted,
    noNul,eb,ex,Id.run,ip,ib] at ready

  by_cases same : out = src
  · subst out
    simp [original,eb] at ready
    obtain ⟨_,read,_⟩ := pieces ready
    simp only [unfilter,diff,Bool.false_eq_true,if_false,failBind] at read
    split at read
    · obtain ⟨_,_,bad⟩ := pieces read
      contradiction
    · simp at read
  · simp [same,Ne.symm same] at ready
    obtain ⟨a,osOld,ready⟩ := pieces ready
    obtain ⟨b,osNew,ready⟩ := pieces ready
    obtain ⟨bytes,accepted,returned⟩ := pieces ready
    simp only [unfilter] at accepted
    split at accepted
    next os =>
      split at accepted
      next has =>
        obtain ⟨e,target,accepted⟩ := pieces accepted
        obtain _ | t := e
        · contradiction
        obtain ⟨u,version,accepted⟩ := pieces accepted
        cases u
        obtain ⟨old,oldRead,accepted⟩ := pieces accepted
        obtain ⟨new,newRead,accepted⟩ := pieces accepted
        obtain ⟨u,objects,accepted⟩ := pieces accepted
        cases u
        split at accepted
        next names =>
          have ver : PathVersionNeeds.check src s out t=.ok () := by
            simpa [PathVersionNeeds.checkAfter] using version
          cases Except.ok.inj accepted
          cases Except.ok.inj returned
          exact ⟨t,target,eq_of_beq names,ver,⟨old,new,oldRead,newRead,objects⟩,⟨a,b,osOld,osNew,os⟩,rfl⟩
        next => simp [failBind] at accepted
      next => simp [failBind] at accepted
    next => simp [failBind] at accepted
theorem readFull (p : Source src text s opts.forceRpath)
    (ready : pathOrNeededBytes (forceArgs text dest files) opts src out=.ok pair) :
    Observed src text s opts.forceRpath pair := by
  simp [pathOrNeededBytes,cacheRemovalPublication,cachePublication,p.cls,p.little,forceArgs,
    FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,List.lookup,ex,eb] at ready
  obtain ⟨_,_,narrow⟩ := pieces ready
  exact readWinner p narrow
end Winner
