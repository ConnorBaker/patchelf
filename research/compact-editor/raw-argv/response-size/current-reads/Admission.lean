import AbiFile
open Editor
open private fileSize openTerminated from Editor.SearchPath
namespace BoundedInput

theorem fromOriginal (w : Void IO.RealWorld) (name : ByteArray) (cut : USize)
    (st : fileSize (name.push 0) w = .ok size w₁)
    (op : openTerminated (name.push 0) none w₁ = .ok h w₂)
    (data : h.read (min cut size) w₂ = .ok bytes w₃)
    (extent : bytes.size = (min cut size).toNat) :
    SearchPath.bounded name cut w = .ok bytes w₃ := by
  simp [SearchPath.bounded, EIO.adapt, CommandLaw.bindIO, st, op, data, extent]; rfl

theorem textFile (w : Void IO.RealWorld) (name : String)
    (bound : SearchPath.bounded name.toUTF8 (USize.ofNat (USize.size-1)) w = .ok bytes next) :
    SearchPath.readFile name w = .ok bytes next := by
  unfold SearchPath.readFile EIO.adapt
  rw [bound]

/-- Publish the ordinary changed ABI from original file metadata and the actual handle read. -/
theorem changedFile (keep : Bool) (file name : String) (plain : file.startsWith "-" = false)
    (literal : name.startsWith "@" = false) (parsed : Header.parseName name = .ok abi)
    (head : Header.check src = .ok ()) (different : Header.osAbi src ≠ some abi)
    (quiet : (IO.getEnv "PATCHELF_DEBUG" : IO _) w = .ok none env)
    (st : fileSize (file.toUTF8.push 0) env = .ok size w₁)
    (op : openTerminated (file.toUTF8.push 0) none w₁ = .ok h w₂)
    (data : h.read (min (USize.ofNat (USize.size-1)) size) w₂ = .ok src wr)
    (extent : src.size = (min (USize.ofNat (USize.size-1)) size).toNat) :
    main (OSAbi.args keep name file) w = (do
      try writeOutput file (Header.setOsAbi src abi); return 0
      catch e => (← IO.getStderr).putStrLn s!"patchelf: {e}"; return 1 : IO UInt32) wr :=
  (OSAbi.changed keep file name plain literal parsed head different quiet
    (textFile env file (fromOriginal env file.toUTF8 _ st op data extent))).2.2.2

end BoundedInput
