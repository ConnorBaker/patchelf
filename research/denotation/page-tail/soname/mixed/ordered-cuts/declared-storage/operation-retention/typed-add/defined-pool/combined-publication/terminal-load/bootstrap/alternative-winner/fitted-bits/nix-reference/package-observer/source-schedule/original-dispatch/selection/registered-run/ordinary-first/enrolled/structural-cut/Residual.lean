import Meaning
import RunProgress
open Patchelf Elf ClassView MappedPathSet CLI
namespace StructuralSet
attribute [local instance] byteArrayLawfulBEq

deriving instance ReflBEq, LawfulBEq for PathNameMeaning

private theorem visible (m : PathNameMeaning) : mapStrings (fun refs => refs.filter (fun _ => true)) m = m := by
  have all (x : PathStrings) : x.filter (fun _ => true) = x := Array.filter_eq_self.mpr (by simp)
  cases m; simp [mapStrings,all]

theorem bindOK {a : Except ε α} {f : α → Except ε β} :
    a >>= f = .ok y ↔ ∃ x, a = .ok x ∧ f x = .ok y := by
  cases a <;> simp [Bind.bind,Except.bind]

private theorem noCache (parseOK : parse src = .ok p)
    (absent : ResolutionCache.cacheOwner src p.elf = .ok none)
    (kept : retainObjectValues src out old fresh = .ok ()) : (old == fresh) = true := by
  by_cases eq : (old == fresh) = true
  · exact eq
  · simp [retainObjectValues,eq,parseOK,absent,throw] at kept

attribute [local irreducible] pathNameSource InitialLoadTail.fromImage InitialLoadTail.placeWith
  retainStartupTable PathOccurrences.evidence PathOccurrences.goal PathVersionNeeds.check
  initialObjectsAt osPathPayloads retainObjectValues retainRuntimeRelocations hasRequestRole

/-- A successful ordinary preparation has already computed the first five registered
reads when its actual output changed and its elected original has no resolution cache. -/
theorem remaining (src proposed raw final : ByteArray) (dest file : String) (keep : Bool)
    (opts : Options) (wide : src[4]? = some 2) (mode : opts.forceRpath = false)
    (original : pathNameSource src = .ok (some s))
    (basis : PathOccurrences.evidence src raw false = .ok (.registered (some s)))
    (parseOK : parse src = .ok p) (cache : ResolutionCache.cacheOwner src p.elf = .ok none)
    (has : hasRequestRole s raw = true) (moved : proposed ≠ src) (changed : final ≠ src)
    (demand : InitialLoadTail.fromImage src = .ok ds)
    (placed : InitialLoadTail.placeWith true ds proposed = .ok laid)
    (startup : retainStartupTable src laid opts.pageSize = .ok final)
    (prepared : flagBytes (OrdinaryRun.args raw dest file keep) opts src proposed none en none = .ok final) :
    (PackageSet.observe raw).check src final = retainRuntimeRelocations src final := by
  let a := OrdinaryRun.args raw dest file keep
  change flagBytes a opts src proposed none en none = _ at prepared
  have edits : a.editsSearchPath = true := by cases keep <;> rfl
  have getPath : a.pathValue "--set-rpath" = some raw := rfl
  have getAdded : a.pathValue "--add-rpath" = none := rfl
  have interp : a.bytesValue "--set-interpreter" = none := rfl
  have son : a.bytesValue "--set-soname" = none := rfl
  have addition : a.bytesValue "--add-needed" = none := rfl
  have removal : a.bytesValue "--remove-needed" = none := rfl
  have noRemove : a.has "--remove-rpath" = false := by cases keep <;> rfl
  have noShrink : a.has "--shrink-rpath" = false := by cases keep <;> rfl
  have noRepl : a.replacements = [] := rfl
  have noRen : a.renames = [] := rfl
  have clearNames : a.byteStrings "--clear-symbol-version" = [] := rfl
  have tagOnly : (["--add-needed","--remove-needed"] : List String).all (fun k => (a.bytesValue k).isNone) = true := rfl
  have ck (v) : checkPathStringRoles src v (some (29,raw)) [] en = .ok () := by
    simp [checkPathStringRoles,wide];rfl
  have set : a.bytesValue "--set-rpath" = some raw := rfl
  have okbind {α β : Type} (x : α) (f : α → Except String β) : (Except.ok x >>= f) = f x := rfl
  simp [flagBytes,edits,getPath,getAdded,interp,son,addition,removal,noRemove,noShrink,noRepl,noRen,clearNames,tagOnly,mode,basis,ck,
    PathVersionNeeds.checkAfter,okbind,set,moved,changed,demand,placed,startup,has,visible] at prepared
  simp [noRepl,addition,removal,son,visible,bindOK,throw] at prepared
  obtain ⟨x,hx,y,hy,h⟩ := prepared
  split at h
  · rename_i os
    obtain ⟨t,ht,h⟩ := bindOK.mp h
    cases t with
    | none => simp [Bind.bind,Except.bind] at h
    | some t =>
      simp only [bindOK] at h
      obtain ⟨_,_,_,hv,b,hb,c,hc,_,hk,m,hm,h⟩ := h
      split at h
      · rename_i names
        have equal : normalize t.meaning = m := by
          simpa [a,OrdinaryRun.args,FlagArgs.bytesValue,List.lookup,visible] using names
        have obj := noCache parseOK cache hk
        simp [PackageSet.observe,PackageSet.role,original,ht,hm,equal,hv,hb,hc,obj,hx,hy,os,need,Bind.bind,Except.bind,Pure.pure,Except.pure]
      · simp [Bind.bind,Except.bind] at h
  · simp [Bind.bind,Except.bind] at h
end StructuralSet
