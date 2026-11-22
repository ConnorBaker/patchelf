import Patchelf.CLI.Flags
import Std.Do.WP.Monad
open Std.Do Patchelf.CLI
#check StateT.run_bind
#check_failure (inferInstance : WPMonad IO _)
#check_failure (inferInstance : WPMonad FlagRun _)
#check (inferInstance : WPMonad (StateT FlagFileState (Except IO.Error)) _)
