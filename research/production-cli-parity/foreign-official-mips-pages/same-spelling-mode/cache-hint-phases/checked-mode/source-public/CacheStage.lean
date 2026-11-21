import SourceOffer
open Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
namespace CacheMode
attribute [local irreducible] noRuntimeCache
private theorem no_other {src out b : ByteArray}
    (h : cachePublication src out (fun _ => .error "") = .ok b) : b = out := by
  cases ho : (noRuntimeCache src.size).run src <;> cases hn : (noRuntimeCache out.size).run out <;>
    cases gate : ((src[4]? == some 1 || src[5]? == some 2) && src != out) <;>
    simp_all [cachePublication,bind,Except.bind,pure,Except.pure,throw]
/-- At the ordinary setter the default alternative has no second successful candidate. -/
theorem cache_choice (a : FlagArgs) (opts : Options) (src out text : ByteArray)
    (arg : a.pathValue "--set-rpath"=some text)
    (hint : (faithfulMode a opts src out text).map Subtype.val=.ok out) :
    ((match cachePublication src out (fun _ => .error "") with
    | .ok selected => .ok selected
    | .error why => match a.pathValue "--set-rpath" with
      | some t => ((faithfulMode a opts src out t).map Subtype.val).mapError (fun _ => why)
      | none => .error why) : Except String ByteArray) = .ok out := by
  cases h : cachePublication src out (fun _ => .error "") with
  | ok b => rw [no_other h]
  | error why => simp only [arg,hint,Except.mapError]
end CacheMode
