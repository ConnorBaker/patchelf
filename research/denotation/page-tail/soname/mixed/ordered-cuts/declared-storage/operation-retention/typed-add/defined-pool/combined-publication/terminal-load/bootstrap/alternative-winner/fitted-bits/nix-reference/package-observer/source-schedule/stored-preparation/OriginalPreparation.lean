import Preparation
import DirectRetention
open Patchelf Elf ClassView StoredNeeded MappedPathSet CLI SourceWindow VersionSupport
namespace StoredPreflight

private def demand (p : Prop) [Decidable p] (msg : String) : Except String (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error msg

structure Original (src text : ByteArray) (ws : Words) where
  source : PathNameSource
  acquired : pathNameSource src = .ok (some source)
  apply : ∀ t, pathNameSource (emit src ws) = .ok (some t) →
    normalize t.meaning = setMeaning source.meaning text false → SameSelectors source t →
    ∀ d f (opts : Options), opts.forceRpath = false →
      pathOrNeededBytes (args text d f) opts src (emit src ws) = .ok (emit src ws,some (emit src ws))

def fromOriginal (src text : ByteArray) (ws : Words) : Except String (Original src text ws) := do
  let ⟨some s,original⟩ ← marked (pathNameSource src) | throw "missing original roles"
  let ⟨profile⟩ ← demand (src[4]? = some 2 ∧ src[5]? = some 1 ∧ src[18]? = some 183 ∧ text.data.contains 0 = false) "outside literal AArch64 SET"
  let ⟨single⟩ ← demand (PathOccurrences.multiple s = false ∧ hasRequestRole s text = true) "missing singleton role"
  let ⟨readable⟩ ← demand (s.worlds.any (fun (_,rs) => rs.any (fun r => r.strings.any (fun (tag,text) => pathTag tag && text.isNone))) = false)
    "unreadable mapped path"
  have reg : PathOccurrences.evidence src text false = .ok (.registered (some s)) := by
    simp [PathOccurrences.evidence,original,readable,pure,Except.pure]; rfl
  let ⟨changes⟩ ← demand ((normalize s.meaning == setMeaning s.meaning text false) = false) "unchanged requested meaning"
  let ⟨v,hv⟩ ← marked (view src)
  let ⟨f,hf⟩ ← marked (identify src)
  let ⟨rights⟩ ← demand (Licensed src ws (DormantFrame.footprint src f)) "header or table overlap"
  let preserved := (DormantFrame.view_emit_footprint src ws f hf rights).trans hv
  let ⟨direct,os⟩ ← RetainedDirect.original src ws v hv preserved
  let ⟨ret⟩ ← acquire src ws s
  let ⟨ds,tail,placed⟩ ← tails src ws
  return ⟨s,original,by
    intro t elect requested geometry d f opts mode
    obtain ⟨a,b,first,last,same,_⟩ := os
    have changed : emit src ws ≠ src := by
      intro eq
      rw [eq,original] at elect
      have id : s = t := Option.some.inj (Except.ok.inj elect)
      subst t
      simp [requested] at changes
    exact prepared src text ws s t opts d f profile.1 profile.2.1 profile.2.2.1 changed profile.2.2.2 mode
      reg single.2 single.1 elect requested geometry ret ds tail placed direct ⟨a,b,first,last,same⟩⟩
end StoredPreflight
#print axioms StoredPreflight.fromOriginal
