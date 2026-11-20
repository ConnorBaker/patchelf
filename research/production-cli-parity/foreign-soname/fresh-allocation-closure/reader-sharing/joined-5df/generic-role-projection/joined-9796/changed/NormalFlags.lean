import CacheFrame
namespace Patchelf.Research.RawNeededCommand
open Elf Elf.ClassView Elf.StoredNeeded CLI

private theorem io_pure_bind (x : α) (f : α → IO β) :
    ((pure x : IO α) >>= f) = f x := rfl
private theorem io_bind_pure (x : IO α) : (x >>= pure) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w <;> simp only [EST.bind,h] <;> rfl
private theorem io_unit_bind (x : IO Unit) : (do x; pure ()) = x := by
  funext w
  change EST.bind x _ w = x w
  cases h : x w with
  | ok a w' => cases a; simp only [EST.bind,h]; rfl
  | error e w' => simp only [EST.bind,h]
private theorem id_pure (x : α) : (pure x : Id α) = x := rfl

def operation (adding : Bool) : String := if adding then "--add-needed" else "--remove-needed"
def request (adding : Bool) (text : ByteArray) (dest : String) : FlagArgs :=
  {values := [("--output",.inl dest),(operation adding,.inr text)],files := #["input.elf"]}

/-- The byte operand is retained as bytes in the actual normal argument representation. -/
theorem request_bytes (adding : Bool) (text : ByteArray) (dest : String) :
    (request adding text dest).byteStrings (operation adding) = [text] := by
  cases adding <;> rfl

theorem publish_needed (adding : Bool) (text : ByteArray) (dest : String)
    (opts : Options) (path : System.FilePath) (src : ByteArray) (ws : Words)
    (cache : CacheFrame src ws) (machine : NonMips src) :
    publishPathOrNeeded (request adding text dest) opts path src (emit src ws) =
      publishFlagFile (request adding text dest) opts path src (emit src ws) := by
  have old := cache.source
  have new := cache.target
  rw [emit_size] at new
  have m := nonMips_skip machine (emit src ws)
  cases adding <;>
    simp [publishPathOrNeeded,publishPathFile,request,operation,
      FlagArgs.editsSearchPath,FlagArgs.has,FlagArgs.pathValue,
      FlagArgs.bytesValue,FlagArgs.byteStrings,List.lookup,Id.run,id_pure,emit_size,old,new,m,io_pure_bind,io_unit_bind,
      IO.ofExcept]

def arguments (adding : Bool) (spelling dest : String) : List String :=
  [operation adding,spelling,"--output",dest,"input.elf"]

/-- Covers the actual raw argv and counted @file operand action without decoding its bytes. -/
theorem parse_operand (adding : Bool) (spelling dest : String) (process : Bool)
    (literalDest : dest.startsWith "@" = false) :
    parseFlagArgs (arguments adding spelling dest) {} process = (do
      let bytes ← resolvePathValue spelling 2 process
      pure (.files (request adding bytes dest))) := by
  cases adding <;>
    simp [arguments,operation,parseFlagArgs,parseFlagArgs.go,switches,operands,resolveValue,literalDest,
      request,FlagArgs.value,FlagArgs.has,FlagArgs.pathValue,List.lookup,io_pure_bind]

/-- At the real source read, the normal foreign command consumes the same core results. -/
theorem flagFile_core (adding : Bool) (text : ByteArray) (dest : String)
    (opts : Options) (path : System.FilePath) (src middle out : ByteArray)
    (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (machine : NonMips src)
    (removed : removeDynamicStringsBytes src (if adding then [] else [text]) false = .ok middle)
    (added : addDynamicNeededBytes middle (if adding then [text] else [])
      (opts.pageSize.getD 4096) false = .ok out) :
    flagFile (request adding text dest) opts path w₀ =
      publishPathOrNeeded (request adding text dest) opts path src out none w₁ := by
  have off : linuxMips32 src = false := by
    simp only [NonMips] at machine
    simp [linuxMips32,machine]
  unfold flagFile
  change EST.bind (IO.FS.readBinFile path) _ w₀ = _
  simp only [EST.bind,read]
  cases adding <;>
    simp only [Bool.false_eq_true, reduceIte] at removed added
  all_goals
    simp [request,operation,FlagArgs.has,
      FlagArgs.bytesValue,FlagArgs.byteStrings,List.lookup,foreign,off,
      replaceForeignNeeded,removed,added,IO.ofExcept,io_pure_bind,io_bind_pure] 

theorem flagFile_reached (adding : Bool) (text : ByteArray) (dest : String)
    (opts : Options) (path : System.FilePath) (src middle : ByteArray) (ws : Words)
    (w₀ w₁ : Void IO.RealWorld)
    (read : IO.FS.readBinFile path w₀ = .ok src w₁)
    (foreign : (src[4]? == some 1 || src[5]? == some 2) = true)
    (removed : removeDynamicStringsBytes src (if adding then [] else [text]) false = .ok middle)
    (added : addDynamicNeededBytes middle (if adding then [text] else [])
      (opts.pageSize.getD 4096) false = .ok (emit src ws))
    (cache : CacheFrame src ws) (machine : NonMips src) :
    flagFile (request adding text dest) opts path w₀ =
      publishFlagFile (request adding text dest) opts path src (emit src ws) none w₁ := by
  rw [flagFile_core adding text dest opts path src middle (emit src ws) w₀ w₁ read foreign machine removed added]
  exact congrFun (publish_needed adding text dest opts path src ws cache machine) w₁

end Patchelf.Research.RawNeededCommand
