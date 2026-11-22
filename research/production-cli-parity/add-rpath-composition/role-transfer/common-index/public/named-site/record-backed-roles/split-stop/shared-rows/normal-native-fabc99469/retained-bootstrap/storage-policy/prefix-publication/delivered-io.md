# What the successful prefix ADD hands to the filesystem

Given the successful input read in `PrefixAdd.Publication.action`, the following checked equality reaches the same write used for the dependency command. The explicit output flag forces a write even for identical buffers. The missing warning subject suppresses the symbol warning. For correspondence to literal argv use a nonempty destination. The flag parser retains an empty output spelling, but `runFlags` filters it from `Options.outputPath` and writes back to the input. [Prefix publication](PrefixPublication.lean) · [Reached filesystem operation](../../../../../../../../../../../../upstream-skips/selected-ea8d81e4a/elf32-add-needed/ordered-add/reissue/ordered-cursor/replacement/on-cee/shared-dispatch/DependencyFileIO.lean) · [Historical conditional write/chmod error laws](../../../../../../../../../../../../../lean-api-audits/removal-effect-wp/wp/Effects.lean)

```lean
import PrefixPublication
import DependencyFileIO
open Patchelf Elf CLI ClassView StoredNeeded PrefixAdd
theorem explicitOutput (arg src out : ByteArray) (dest path : String) :
    commitPrepared (args arg dest path) {outputPath := some dest} ⟨path⟩ src (out,none) =
      DirectRemoval.writeOutput ⟨dest⟩ out := by
  have unitRight (x : IO Unit) : (x >>= fun _ => pure ()) = x := by
    change (x >>= pure) = x
    funext state
    change EST.bind x _ state = x state
    cases h : x state <;> simp only [EST.bind,h] <;> rfl
  simp [commitPrepared,DirectRemoval.writeOutput,args,FlagArgs.value,unitRight]
theorem delivered (p : Publication src arg dest path roots)
    (hr : IO.FS.readBinFile ⟨path⟩ w=.ok src w') :
    flagFile (args arg dest path) {outputPath:=some dest} ⟨path⟩ [] w =
      DirectRemoval.writeOutput ⟨dest⟩ (emit src p.q.ws) w' := by
  rw [p.action _ _ hr, explicitOutput]
```

On Linux the reached action tests destination existence, writes the entire selected buffer, then calls `chmod +x -- DEST` only for a newly created destination. Successful return depends on the reached primitives. A failing write can leave filesystem effects, and chmod can fail after the bytes have already been written. The historical error laws spell out the corresponding world and exception after a process failure or nonzero exit. The equality above was checked against `a2d8c35487b3163a407f4df9709fab2518af3aed`, Lean 4.29.1, warnings as errors and 200,000 heartbeats. `leanchecker Delivered` passed with only `propext`, `Classical.choice` and `Quot.sound`. The public theorem begins at normalized `flagFile`; argv parsing, debug logging, and `runFlags`’s stderr handler precede or surround it. The filesystem effects do not establish provider behavior or exact Unix mode independently of the environment.

The archived native `--add-rpath '$ORIGIN/../lib' --output DEST INPUT` used the original loader with SHA-256 `564e872167ba513129451a5b2d000fdd001c2db92cb9ddfd213473e2db5cc7e1`. With an existing 0640 destination it exited 0, retained 0640 and wrote the exact certified `b280fccf2514d42d90371d6f07fd6ed7d6d7221437e1b5b687b40b5a0406d241` in silence. For an absent destination, a PATH-local chmod copied its third argument to a capture, replaced that file with a marker, wrote `injected-chmod-failure` to stderr and exited 79. It ran once. The capture matched the certified file, the marker survived, and the CLI exited 1 reporting the injected message. A literal empty destination on a separate writable input copy exited 0 and placed the certified bytes at the input pathname. [Fixture and ordinary command replay](replay.py)
