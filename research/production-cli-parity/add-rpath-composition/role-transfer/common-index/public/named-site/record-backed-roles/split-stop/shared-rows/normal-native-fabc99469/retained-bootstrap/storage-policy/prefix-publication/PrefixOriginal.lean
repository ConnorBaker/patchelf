import File
open Patchelf Elf CLI ClassView StoredNeeded EarlierRoot
namespace PrefixAdd
structure Original (src arg : ByteArray) (dest name : String) where
  text : ByteArray
  q : Offer src text
  r : Ready q arg dest name {outputPath:=some dest}
  parsed : ParsedElf
  source : parse src=.ok parsed
  run : ∀ final, validateBytes (emit src q.ws)=.ok () → parse (emit src q.ws)=.ok final →
    Run.dynStrings final.elf .rpath=.ok [] → Run.dynStrings final.elf .runpath=.ok [text] →
    (∀ t ∈ [DynTag.needed,.soname], ∃ ls, Run.dynStrings parsed.elf t=.ok ls ∧ Run.dynStrings final.elf t=.ok ls) →
    retainRuntimeRelocations src (emit src q.ws)=.ok () → ∀ w w', IO.FS.readBinFile ⟨name⟩ w=.ok src w' →
    flagFile (args arg dest name) {outputPath:=some dest} ⟨name⟩ [] w =
      commitPrepared (args arg dest name) {outputPath:=some dest} ⟨name⟩ src (emit src q.ws,none) w'

def original (src arg : ByteArray) (dest name : String) : Except String (Original src arg dest name) := do
  let a := args arg dest name
  let ⟨gate⟩ ← needProof (BootstrapPrefix.eligible src=true) "outside prefix file branch"
  let ⟨pe,parsed⟩ ← marked ((parse src).mapError parseErrorMessage)
  have h : parse src=.ok pe := by cases e : parse src <;> simp_all [Except.mapError]
  match req : addPathRequest? a src pe.elf with
  | some (AddPathRequest.uniform derived) =>
    let ⟨uniform⟩ ← needProof (derived.ordinaryPathSet=true) "original request is not ordinary"
    match val : derived.pathValue "--set-rpath" with
    | some text =>
      let q ← offer src text
      let r ← ready q arg dest name {outputPath:=some dest}
      return ⟨text,q,r,pe,h,fun _ => file q r pe _ derived gate h req uniform rfl val⟩
    | none => throw "missing path operand"
  | _ => throw "original request is not uniform"
end PrefixAdd
