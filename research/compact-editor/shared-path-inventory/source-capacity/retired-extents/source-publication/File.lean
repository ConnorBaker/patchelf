import NamedFrame
open Editor Header Dynamic CommandLaw FileReading
open private parsed from Public
open private fileEdit from Main
namespace Released

private theorem file (text name : String) (literal : text.startsWith "@" = false)
    (plain : name.startsWith "-" = false) (head : Header.check src = .ok ())
    (names : pathNames? src true = .ok (some [(15,old)])) 
    (unmarked : cacheMarker src = false) (actual : edit src (setSearchPath false text.toUTF8) = .ok out)
    (printed : printPath? out = .ok (some text.toUTF8)) (changed : out ≠ src)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (read : IO.FS.readBinFile name env = .ok src wr) :
    mainBytes ((Fit.argv false name text).map String.toUTF8) w = writeResult name out wr := by
  have set : edit src (setSearchPath false text.toByteArray) = .ok out := actual
  have action : fileEdit src (fileCommand (some name) false none false {} false false none (some text.toByteArray)) = pure (some out) := by
    simp [List.lookup,fileEdit,fileCommand,printed,head,names,unmarked,changed,ResolutionCache.edit,set,
      IO.ofExcept,bne,show ByteArray.empty.isEmpty = true from rfl]
  rw [mainBytes_text,singleCommand _ rfl name false false none {} false none (some text.toByteArray)
    (parsed false name text plain literal)]
  apply writeResult_of
  simp [-bind_pure_comp,fileAction,bindIO,readFileMode_quiet quiet read,action,pureIO]

structure Publication (src : ByteArray) (text : String) where
  plan : Plan src (setSearchPath false text.toUTF8)
  action : ∃ out, edit src (setSearchPath false text.toUTF8) = .ok out ∧ Realizes src out (setSearchPath false text.toUTF8) ∧
    Framed (emit src plan.writes) out plan.areas ∧ printPath? out = .ok (some text.toUTF8) ∧
    ∀ (name : String) w env wr, name.startsWith "-" = false → (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env →
      IO.FS.readBinFile name env = .ok src wr → mainBytes ((Fit.argv false name text).map String.toUTF8) w = writeResult name out wr

def publication (src : ByteArray) (text : String) : Option (Publication src text) := do
  let p ← construct src (setSearchPath false text.toUTF8)
  let ⟨name⟩ ← named src p.writes p.areas text.toUTF8
  let ⟨some [(15,old)],ns⟩ ← Wheel.acquire (pathNames? src true) | none
  let ⟨printed⟩ ← verified ((printPath? src).toOption = some (some old))
  let ⟨literal,change,uncached,h⟩ ← verified (text.startsWith "@" = false ∧ old ≠ text.toUTF8 ∧
    cacheMarker src = false ∧ (Header.check src).toOption = some ())
  return ⟨p,by
    obtain ⟨out,actual,live,physical⟩ := p.produced
    have next := name _ physical
    have distinct : out ≠ src := by
      rintro rfl
      exact change (Option.some.inj (Except.ok.inj ((okOfSome printed).symm.trans next)))
    exact ⟨out,actual,live,physical,next,fun s _ _ _ plain quiet read =>
      file text s literal plain (okOfSome h) ns uncached actual next distinct quiet read⟩⟩
end Released
#print axioms Released.publication
