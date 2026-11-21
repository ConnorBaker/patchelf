import I386Class
import I386Publish
import OrderedMeaning
open Patchelf Elf CLI ClassView StoredNeeded I386Image PoolAppend ClassLiteral GroupDispatch
namespace GroupNames

/-- The actual header assignment and source-computed append protect this
    grouped publication obligation. The other IO and writer obligations stay explicit. -/
def normal (input raw : ByteArray) (abi : OsAbi) (force : Bool) :
    Except String {out : ByteArray //
      ∃ refs : Array (Nat × ByteArray),
        (do (← view input).stringRoles input pathStringTag)=Except.ok [refs,refs,refs] ∧
        (do (← view out).stringRoles out pathStringTag)=Except.ok (List.replicate 3 (refs.push
          (if force then 15 else 29,InterpSection.visible raw))) ∧
        checkPathStringRoles input out (some (if force then 15 else 29,raw)) [] pathStringTag=Except.ok ()} := do
  let ⟨v,hv⟩ ← getRead (view input)
  let staged ← setClassOsAbi v input abi.encode
  let o ← original staged raw
  let q ← o.prepare (if force then 15 else 29) 4096
  let s ← q.observe o
  let ⟨refs,h⟩ ← q.orderedNames o s input v hv pathStringTag
  return ⟨(q.stage.model o).out,refs,h⟩

theorem publishes (out : ByteArray) (cert : ∃ r, normal input raw abi force=Except.ok r ∧ r.val=out)
    (dest : String) (debug : Bool) (files : Array String) (path : System.FilePath)
    (class_ : input[4]?=some 1) (os : osPathPayloads input=Except.ok payloads)
    (os' : osPathPayloads out=Except.ok payloads) (noRoles : pathNameSource input=Except.ok none) :
    publishFlagFile (pathArgs raw dest force files) (opts dest force debug) path input out
      (enrolled:=pathStringTag) = I386Process.output dest out := by
  obtain ⟨r,_,rfl⟩ := cert
  obtain ⟨_,_,_,guard⟩ := r.property
  exact I386Process.publish input r.val raw dest force files debug path class_ os os' noRoles pathStringTag guard

/-- Consume the proved names at the grouped command. Other operation
    obligations are explicit parameters of this continuation. -/
theorem phase (raw input staged out : ByteArray) (name dest : String) (abi : OsAbi)
    (force order debug : Bool) (files : Array String) (path : System.FilePath)
    (cert : ∃ r, normal input raw abi force=Except.ok r ∧ r.val=out)
    (parse : flagAbi name=pure abi) (read : view input=Except.ok v)
    (stage : setClassOsAbi v input abi.encode=Except.ok staged)
    (edit : setClassPath staged raw force none 4096 false=Except.ok out)
    (cache : out=input ∨ (∃ s, (noRuntimeCache input.size).run input=.ok ((),s)) ∧
      ∃ s, (noRuntimeCache out.size).run out=.ok ((),s))
    (code : out[7]?=some abi.encode) (old : i386PathObjects input=.ok vals) (new : i386PathObjects out=.ok vals)
    (rel : retainRuntimeRelocations input out=.ok ()) (elf32 : input[4]?=some 1)
    (os : osPathPayloads input=.ok payloads) (os' : osPathPayloads out=.ok payloads)
    (names : pathNameSource input=.ok none) :
    classOsAbiPath true (ordered order raw name dest force files) (pathArgs raw dest force files)
      (opts dest force debug) path input raw name=I386Process.output dest out :=
  (I386Process.classPhase _ _ _ _ _ _ _ _ _ _ _ _ parse read stage edit cache code old new rel).trans
    (publishes out cert dest debug files path elf32 os os' names)
end GroupNames
#print axioms GroupNames.normal
#print axioms GroupNames.publishes

#print axioms GroupNames.phase
