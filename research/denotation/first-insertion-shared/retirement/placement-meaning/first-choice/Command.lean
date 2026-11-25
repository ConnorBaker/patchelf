import FromGap
open Editor Header Dynamic FileReading CommandLaw CallbackSource CallbackPublic
open private CallbackPublic.Delivers CallbackPublic.Input CallbackPublic.Input.blank CallbackPublic.Input.nonempty
  CallbackPublic.selected CallbackPublic.initial CallbackPublic.finish CallbackPublic.tag CallbackPublic.page from CallbackPublic

namespace FirstChoice
def atGap (src : ByteArray) (file path : String) (force : Bool) (explicit : Page) (separate : Bool) (g : Nat) :
    Option {out : ByteArray // CallbackPublic.Delivers src file path force explicit
      (fun print => (fun _ => some out) <$> report print)} := do
  let tag := CallbackPublic.tag force
  let name := path.toUTF8
  let pg := CallbackPublic.page explicit
  let ⟨d,prepared⟩ ← Wheel.acquire (prepare src name tag)
  let ⟨r,winner⟩ ← select d separate g
  let ⟨can⟩ ← consequences src name tag pg r
  let start ← CallbackPublic.initial src name
  let ⟨early⟩ ← Prior.fromOriginal src name tag pg
  let out := emit (r.base src) r.writes
  return ⟨out,by
    obtain ⟨why,prior⟩ := early
    obtain ⟨runs,printed⟩ := publishes prepared winner can
    have diff : out ≠ src := by
      intro eq
      have e := (CallbackPublic.Input.blank start).symm.trans (eq ▸ (show printPath? out = _ from printed))
      have h : name = .empty := (Option.some.inj (Except.ok.inj e)).symm
      have hn := CallbackPublic.Input.nonempty start
      rw [h] at hn
      contradiction
    have route : (FirstRunpath.realize src name tag pg <|> Except.error why) = .ok out := by rw [runs]; rfl
    intro print after w env wr plain literal quiet read
    rw [CallbackPublic.selected file path force explicit start prior print after w env wr plain literal quiet read,route]
    congr 1
    rw [show CallbackPublic.finish src name (.ok out) = pure (some out) from by
      simp [CallbackPublic.finish,IO.ofExcept,show printPath? out = _ from printed,diff]]
    simp⟩

def noGap (src : ByteArray) (file path : String) (force : Bool) (explicit : Page) :
    Option (PLift (∃ why, CallbackPublic.Delivers src file path force explicit
      (fun print => do report print; throw (IO.userError why)))) := do
  let tag := CallbackPublic.tag force
  let name := path.toUTF8
  let ⟨d,prepared⟩ ← Wheel.acquire (prepare src name tag)
  let ⟨noneFit⟩ ← refused d
  let start ← CallbackPublic.initial src name
  let ⟨early⟩ ← Prior.fromOriginal src name tag (CallbackPublic.page explicit)
  return ⟨by
    obtain ⟨err,noneWon⟩ := noneFit
    have failed : acquire src name tag = .error err := by rw [factor,prepared]; exact noneWon
    obtain ⟨why,prior⟩ := early
    refine ⟨why,?_⟩
    intro print after w env wr plain literal quiet read
    rw [CallbackPublic.selected file path force explicit start prior print after w env wr plain literal quiet read]
    have route : (FirstRunpath.realize src name tag (CallbackPublic.page explicit) <|> Except.error why) = .error why := by
      rw [FirstRunpath.realize,failed]; rfl
    rw [route]; rfl⟩
end FirstChoice
