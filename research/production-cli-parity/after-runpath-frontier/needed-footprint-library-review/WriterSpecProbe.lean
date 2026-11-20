import Mathlib.Control.Monad.Writer
import Std.Do.WP.Monad
#synth Std.Do.WPMonad (ReaderT ByteArray (Except String)) (.arg ByteArray (.except String .pure))
#synth Std.Do.WPMonad (WriterT (List Nat) (ReaderT ByteArray (Except String))) (.arg ByteArray (.except String .pure))
