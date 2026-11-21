import PublicationBound
open Patchelf.Elf ClassView StoredNeeded Patchelf.CLI
namespace CacheMode
private instance : ReflBEq ByteArray where
  rfl := by intro a; cases a with | mk arr => exact beq_self_eq_true arr
private def mark (x : Except String α) : Except String {y // x=.ok y} :=
  match x with | .ok y => .ok ⟨y,rfl⟩ | .error why => .error why

private theorem read_ok {x : Except String α} (h : x=.ok v) :
    modeRead x = .ok ⟨v,h⟩ := by cases h; rfl

private theorem raw (hw : named v bs = .ok bytes) :
    ∃ sec, v.section bs ".note.nixos.ldcache" = .ok sec ∧ sec.file.bytes bs = bytes := by
  unfold named at hw
  cases h : v.section bs ".note.nixos.ldcache" with
  | error _ => simp [h,bind,Except.bind] at hw
  | ok sec =>
    by_cases hk : sec.kind = 7
    · exact ⟨sec,rfl,by simpa [h,hk,need,bind,Except.bind,pure,Except.pure] using hw⟩
    · simp [h,hk,need,bind,Except.bind,throw] at hw

/-- The mode writer and string equations are erased inputs from the common source
    producer. This computation inspects the original descriptor and elected roles only. -/
def offer (a : FlagArgs) (opts : Options) (src text : ByteArray)
    (e : Evidence src text (if opts.forceRpath then 15 else 29))
    (write : mipsPathMode e.mode.v src text (if opts.forceRpath then 15 else 29)=.ok (emit src e.mode.ws))
    (roles : mipsModePublication src (emit src e.mode.ws) text (if opts.forceRpath then 15 else 29)=.ok ()) :
    Except String (PLift ((faithfulMode a opts src (emit src e.mode.ws) text).map Subtype.val =
      .ok (emit src e.mode.ws))) := do
  if guardEq : (a.ordinaryPathSet && linuxMips32 src && text == "$ORIGIN/libs".toUTF8 && src[18]? != some 62)=true then
    let ⟨sec,seen⟩ ← mark (e.mode.v.section src ".note.nixos.ldcache")
    let ⟨(),hint⟩ ← mark (faithfulHints e.mode.v src text sec e.opened.val)
    return ⟨by
      obtain ⟨old,oldRead,oldBytes⟩ := raw e.namedNote.property.1
      rw [seen] at oldRead
      cases oldRead
      obtain ⟨new,newRead,newBytes⟩ := raw e.namedNote.property.2
      have frames := newBytes.trans oldBytes.symm
      simp only [faithfulMode,guardEq,read_ok e.mode.seen,read_ok write,roles,seen,e.opened.property.1,hint,
        e.pages.freshView,e.opened.property.2,newRead,frames,need,bind,Except.bind,pure,Except.pure,Except.map,beq_self_eq_true,if_true,Bool.true_and]⟩
  throw "original is outside the singleton mode profile"
end CacheMode
#print axioms CacheMode.offer
