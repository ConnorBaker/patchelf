import Init.System.IO
namespace Patchelf.CLI.FallbackComparison
theorem ioFail (err : IO.Error) (k : α → IO β) :
    ((throw err : IO α) >>= k) = throw err := rfl
theorem inspectFail (err : IO.Error) :
    (liftM (EIO.toBaseIO (throw err : IO α)) : IO (Except IO.Error α)) = pure (.error err) := rfl
theorem fromFail [ToString ε] (err : ε) :
    IO.ofExcept (.error err : Except ε α) = throw (IO.userError (toString err)) := rfl
theorem fromOk [ToString ε] (v : α) :
    IO.ofExcept (.ok v : Except ε α) = pure v := rfl
end Patchelf.CLI.FallbackComparison
