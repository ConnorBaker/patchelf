import Sources
open PackageSearch

private def changing : Request → StateM Nat Bool
  | .eligible p => fun i => ((p == "/a/lib.so".toUTF8 && i == 1) || p == "/b/lib.so".toUTF8,i+1)
  | _ => fun i => (false,i+1)

private def path := "/a:/b".toUTF8
private def names := ["lib.so".toUTF8,"lib.so".toUTF8]
private def query := shrink path names [] false
private def changed := query.forecast changing 0
private def fixed := query.forecast (fun q => fun i => ((changing q 0).1,i+1)) 0

#guard changed.1 == path
#guard changed.2.1 == 3
#guard fixed.1 == "/b".toUTF8
#guard fixed.2.1 == 4
