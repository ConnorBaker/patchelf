import RemovalInput
import Std.Do
open Std.Do Patchelf.CLI
#synth LawfulMonad IO
#synth WPMonad IO _
#synth WPMonad FlagRun _
#check EStateM.Result
#check PredTrans.apply_Bind_bind
#check WPMonad.wp_bind
#check PostCond
#check PredTrans.apply
#check EStateM.run_bind
#check LawfulMonad.mk'
