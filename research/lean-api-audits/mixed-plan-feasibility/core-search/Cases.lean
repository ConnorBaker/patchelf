import Check
open Patchelf.Elf Patchelf.Elf.ClassView Patchelf.Elf.StoredNeeded
open Patchelf.Elf.MappedRequirements Patchelf.Elf.NeededReplacement
open Patchelf.Elf.NeededReplacement.Feasibility

def controls : IO Unit := do
  for f in ["both-b","busy","allbusy"] do
    let src ← IO.FS.readBinFile f
    let .ok (some s) := elect src | throw (IO.userError "original not elected")
    for provider in ["VER_2","a"] do
      let pairs := [("libchoice.so".toUTF8,provider.toUTF8)]
      let text := "$ORIGIN/a".toUTF8
      let goes := provider == "VER_2"
      let a := if goes then 31 else 29
      let b := if goes then 58 else if f == "both-b" then 39 else 49
      let codes := [a,a,a,b,b,b,b]
      let positive := (check src text pairs s 0 0 codes).isSome
      let wrong := (check src text pairs s 0 0 (0::codes.tail)).isSome
      let missing := (check src text pairs s 0 0 codes.tail).isSome
      let outside := (check src text pairs s 999 0 codes).isSome
      let b' := if goes then b else b+1
      let other := [a,a,a,b',b',b',b']
      let later := (check src text pairs s 0 1 other).isSome
      let .ok p := mixedPathChoices src text pairs s | throw (IO.userError "missing inputs")
      let some x := p.left[0]? | throw (IO.userError "missing left")
      let some y := p.right[1]? | throw (IO.userError "missing right")
      let sites := p.projected src (x++y)
      let otherWords := PathIndex.words p.m.format (sites.toList.zip other) ++ (x++y)
      let result := mixedPathPlan src text pairs s
      let actual := result.isOk
      let differs := match result with
        | .ok first => emit src first != emit src otherWords
        | .error _ => false
      IO.println s!"{f}/{provider} supplied={positive} wrong-index={wrong} missing-index={missing} outside={outside} later={later} differs={differs} actual={actual}"
      unless later && differs && positive && actual && !wrong && !missing && !outside do throw (IO.userError "control mismatch")
#eval controls

def greedy : Bool := Id.run do
  let f : Format := ⟨false,false⟩
  let src := ByteArray.mk #[0,97,0,97,0]
  let field : Span := ⟨0,1⟩
  let site : PathIndex := ⟨field,⟨src⟩,0,none⟩
  let sites := #[site]
  let fixed : Words := [(field, ByteArray.mk #[3])]
  let goals := #["a".toUTF8]
  let both := PathIndex.fits sites .empty field 1 goals && PathIndex.fits sites .empty field 3 goals
  let other := decide (Licensed src (PathIndex.words f [(site,3)] ++ fixed) [])
  let selected := PathIndex.choose sites .empty site goals == some 1
  let refusal := match planPathIndices f src .empty sites (fun _ => true) fixed [] goals with
    | .error msg => msg == "incompatible shared path-index bytes"
    | _ => false
  return both && other && selected && refusal
#guard greedy
