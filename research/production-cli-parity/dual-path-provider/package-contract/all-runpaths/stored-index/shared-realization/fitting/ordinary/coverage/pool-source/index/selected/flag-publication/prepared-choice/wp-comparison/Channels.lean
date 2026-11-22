import Std.Do.Triple
open Std.Do
#synth WPMonad (ExceptT String Option) (.except String (.except PUnit .pure))
#synth WPMonad (EStateM IO.Error IO.RealWorld) (.except IO.Error (.arg IO.RealWorld .pure))
#check @ExceptT.mk
example : (none <|> some (1:Nat)) = some 1 := rfl
example : (some (Except.error "denied" : Except String Nat) <|> some (.ok 7)) = some (.error "denied") := rfl
example : Except.orElseLazy (.error "first" : Except String Nat) (fun _ => .error "last") = .error "last" := rfl
