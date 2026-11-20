import Patchelf.CLI.Flags
open Patchelf.Elf Patchelf.CLI
namespace PackageWatch
local instance : LawfulMonad IO := LawfulMonad.mk' IO
  (by
    intro α x; funext w
    change EST.bind x (fun a => EST.pure (id a)) w = x w
    cases h : x w <;> simp [EST.bind,h,EST.pure])
  (by intros; rfl)
  (by
    intro α β γ x f g; funext w
    change EST.bind (EST.bind x f) g w = EST.bind x (fun a => EST.bind (f a) g) w
    cases h : x w <;> simp [EST.bind,h])

theorem preferred_publishes (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (src cand proposal final : ByteArray) (elect : SetObservation) (test : ByteArray → Except String Unit)
    (profile : singleSet a src = true) (original : elect src = .ok test)
    (placed : cachePathBytes a src cand (fun _ => .error "") = .ok proposal)
    (normalized : checkedPathBytes a opts src proposal none = .ok final) (accepted : test final = .ok ()) :
    publishObservedSet a opts path src elect (pure (some cand)) =
      writePathBytes a opts path src proposal final := by
  simp [publishObservedSet,profile,original,IO.ofExcept,placed,normalized,accepted,bind_assoc]

/-- Source-independent branch law: the first final is refused; the fit may pass or return its own diagnostic. -/
theorem withheld_fits (a : FlagArgs) (opts : Options) (path : System.FilePath)
    (src text stored p₁ final₁ fit p₂ final₂ : ByteArray) (why : String)
    (elect : SetObservation) (test : ByteArray → Except String Unit) (roles : PathOccurrences.Evidence)
    (profile : singleSet a src = true) (history : a.has "--no-clobber-old-sections" = false)
    (requested : (a.pathValue "--set-rpath").getD ByteArray.empty = text) (original : elect src = .ok test)
    (acquired : PathOccurrences.evidence src text opts.forceRpath = .ok roles)
    (old : roles.place src text opts.forceRpath opts.pageSize (fun _ => .error "ordinary placement unavailable") = .ok stored)
    (storePlan : cachePathBytes a src stored (fun _ => .error "") = .ok p₁)
    (storeFile : checkedPathBytes a opts src p₁ none = .ok final₁) (declined : test final₁ = .error why)
    (fitted : fitObservedSet opts src text = .ok fit)
    (fitPlan : cachePathBytes a src fit (fun _ => .error "") = .ok p₂)
    (fitFile : checkedPathBytes a opts src p₂ none = .ok final₂) :
    publishObservedSet a opts path src elect (pure none) =
      (match test final₂ with | .ok () => writePathBytes a opts path src p₂ final₂
                              | .error msg => throw (IO.userError msg)) := by
  have ok {α β : Type} (x : α) (k : α → Except String β) : (.ok x >>= k) = k x := rfl
  cases verdict : test final₂ <;> simp [publishObservedSet,profile,original,IO.ofExcept,history,requested,acquired,ok,old,
    storePlan,storeFile,declined,fitted,fitPlan,fitFile,verdict,bind_assoc]
end PackageWatch
#print axioms PackageWatch.preferred_publishes
#print axioms PackageWatch.withheld_fits
