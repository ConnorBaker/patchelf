import ForcedRun
open Patchelf.Elf Patchelf.CLI
namespace DebugEquations
open OriginalComparison.ForceCLI
def explicitArgs (text : ByteArray) (dest : String) (files : Array String) :=
  { args text dest files with flags := ["--debug","--force-rpath"] }

private theorem actions (text : ByteArray) (dest : String) (files : Array String) (opts : Options) :
    flagRunActions (explicitArgs text dest files) opts true = flagRunActions (args text dest files) opts true := by
  simp [flagRunActions,explicitArgs,args,FlagArgs.has,FlagArgs.value,FlagArgs.pathValue,
    FlagArgs.bytesValue,FlagArgs.byteStrings,List.lookup]

theorem preferredWriter (text src : ByteArray) (dest : String) (files : Array String) (opts : Options) :
    ordinaryPathOutput (explicitArgs text dest files) opts src true =
      ordinaryPathOutput (args text dest files) opts src true := by
  unfold ordinaryPathOutput
  rw [actions]
  rfl

theorem publication (text src out : ByteArray) (dest : String) (files : Array String)
    (opts : Options) (path : System.FilePath) :
    publishPathOrNeeded (explicitArgs text dest files) opts path src out =
      publishPathOrNeeded (args text dest files) opts path src out := by rfl

end DebugEquations
