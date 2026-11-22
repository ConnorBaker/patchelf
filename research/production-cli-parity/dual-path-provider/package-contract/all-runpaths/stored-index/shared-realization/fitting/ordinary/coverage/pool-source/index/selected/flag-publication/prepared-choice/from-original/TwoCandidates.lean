import ObserveStages
open Patchelf Elf ClassView CLI PackageRpath.Publication
namespace Moved.Publication

private theorem handling (x : IO ByteArray) (w v : Void IO.RealWorld)
    (ok : x w=.ok y v) (k : Except IO.Error ByteArray → IO Unit) :
    ((liftM x.toBaseIO : IO (Except IO.Error ByteArray)) >>= k) w = k (.ok y) v := by
  change EST.bind (BaseIO.toEIO (EIO.toBaseIO x)) k w = _
  simp only [EST.bind,BaseIO.toEIO,EIO.toBaseIO,ok]

/-- The earlier candidates can each succeed in making bytes while changing a protected read. -/
theorem twoDenied (a : FlagArgs) (cfg : Options) (path : System.FilePath) (src : ByteArray) (pe : ParsedElf)
    (last : IO Unit) (w v u : Void IO.RealWorld)
    (pre : preferredPathOutput a cfg src w=.ok x v)
    (noPre : preparePathOrNeeded a cfg path src x=.error why)
    (body : ordinaryPathBody a cfg src false pe v=.ok y u)
    (noBody : preparePathOrNeeded a cfg path src y=.error msg) :
    earlierActions a cfg path src pe last w = last u := by
  simp [earlierActions,trying,pre,outcome,Except.toOption,noPre,ordinaryAfter,handling _ _ _ body,noBody]
end Moved.Publication
