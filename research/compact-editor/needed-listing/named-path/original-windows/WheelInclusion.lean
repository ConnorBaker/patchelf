import NixInclusion
open Editor Header Dynamic Wheel FileReading Comparison
open private equalSize from WheelDirectory
namespace Comparison
theorem wheel_includes (src : ByteArray) (ws : Writes) (path : ByteArray) :
    (PriorWheel.retainedPath src ws path).isSome → (Wheel.retainedPath src ws path).isSome := by
  unfold PriorWheel.retainedPath
  apply getBind; rintro ⟨⟨f,original,pool⟩,orig⟩ source
  apply getBind; intro rows form
  split
  next _ head ix choice =>
    apply getBind; rintro ⟨old⟩ _
    apply getBind; rintro ⟨bound,room,fixed⟩ _
    apply getBind; rintro ⟨⟨⟩,ok⟩ _
    apply getBind; rintro ⟨sh,tableAt⟩ _
    apply getBind; rintro ⟨n,hn⟩ _
    apply getBind; rintro ⟨bn⟩ _
    apply getBind; rintro ⟨dyn,dynAt⟩ _
    apply getBind; rintro ⟨st,strAt⟩ _
    apply getBind; rintro ⟨data,db,sb,growth,ends⟩ _
    apply getBind; rintro ⟨aligned⟩ _
    apply getBind; rintro ⟨rs,read⟩ _
    apply getBind; rintro ⟨order,valid⟩ _ _
    let view := (Fit.projected src ws st.file)
    have fmt : format ((⟨0,64⟩ : Area).bytes src) = format src := head_fmt src
    obtain ⟨v,made,_,_,vpool,wds⟩ := project_complete bound room fixed ok tableAt hn bn dynAt strAt data db sb rfl ends (fmt ▸ aligned) (fmt ▸ read)
    unfold Wheel.retainedPath
    apply useBindS source
    try dsimp only
    apply useBindS form
    try dsimp only
    rw [choice]
    apply useBindS (verified_true _ old)
    apply useBindS made
    apply useBindS (verified_true _ (by simpa only [vpool] using growth))
    apply useBindS (verified_true _ (by simpa only [wds,vpool,List.span] using And.intro order valid))
    rfl
  next => simp
end Comparison
