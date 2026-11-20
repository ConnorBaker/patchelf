# Independent apt installation replay

This finite native AArch64/glibc trial starts from unchanged `/usr/bin/apt` (installed package `apt 2.8.4ubuntu0.1 arm64`). It regenerates the exact root trial: pinned C++ sets `$ORIGIN/../lib`, C++ removes it to make a pathless input, then production `8af6e72a9ba570a0747d2fee0bdd468a050fe39e` sets the same request. All three generated hashes match the original trial. No apt or provider binaries are distributed here; their exact hashes, interpreter, sizes, command lines and byte delta are in install-report.json.

The candidate SHA256 is `b3a9f508ffed279a81cfa11fa611dc7170f81da7f51384e475ec8be7c2f7dd60`; pinned upstream2b4b49d binary SHA is `2e9661649bcdbef36a4e8dd664848a87467a4fbf20d58f26a9d41fc9465960a9`. This is a stable historical upstream reference, not a current-upstream parity claim. The compiler source tree is the frozen8af build, not the held756 SONAME implementation.

The existing `../Original.lean` executable source-only qualifier succeeds at index1703 for the regenerated pathless file and request. Its source constructs the witness consumed by `set_fresh`; the stdout axiom audit lists only propext, Classical.choice and Quot.sound. This finite IO execution is not a standalone kernel-reduced theorem about embedded concrete bytes, and the public CLI adds guards beyond that theorem. Here the actual normal CLI also succeeds.

The real ELF interpreter is `/lib/ld-linux-aarch64.so.1`. Twelve actual `--list` calls cover two unrelated installation prefixes, pathless/candidate/upstream files and the prefix provider absent/present. With the private provider installed, both edited files resolve that prefix's `libapt-private.so.0.0`; the pathless file resolves the system provider. With no prefix provider all three fall back to the host provider. Absence is therefore a lookup distinction, not an expected loader failure. LD_LIBRARY_PATH/LD_PRELOAD/LD_AUDIT are removed only for these invocations. No environment dump is captured. All input and installed executable hashes remain unchanged. The candidate changes three bytes and preserves file size. Upstream equality of complete bytes is not asserted.

Separately, eight actual loader calls corroborate the proof owner's pure certified removal on ordinary and renamed `.DYNSTR` apt files in two unrelated prefixes. Source32→31 rows and all55 decoded names are the owner's separate reader evidence. Removal switches lookup from the prefix provider to the host provider; ordinary removal recovers the exact pathless SHA. These files come from `StoredRunpathRemoval.removalPlan`, not the normal production `--remove-rpath` route. See removal-loader-report.json and pure-removal-owner-report.json. No normal-removal integration is inferred.

Replay from any directory with explicit paths (output directories must not exist):

```sh
python3 replay.py --apt /usr/bin/apt --provider /path/libapt-private.so.0.0 \
  --candidate /path/8af-patchelf --upstream /path/pinned-cpp-patchelf \
  --tree /path/frozen8af/lean --lake /path/lean4.29.1/bin/lake \
  --original ../Original.lean --loader /lib/ld-linux-aarch64.so.1 --out /new/results
python3 removal.py --controls /path/certified-removal-controls \
  --provider /path/libapt-private.so.0.0 --loader /lib/ld-linux-aarch64.so.1 --out /new/removal-results
```

The first install runner attempt stopped before the loader matrix because a new directory lacked `parents=True`. Its original generated files/logs and failure classification are retained; the corrected runner completed in a fresh output directory. These are narrow loader-resolution observations, not full ABI validity, entire apt behavior, arbitrary relocated installation correctness or universal production refinement. Source, proof, native and publication scopes remain separate. This receipt performed no independent cold compiler build.

The final runners were each replayed again from the packet directory after resolving explicit input paths before changing the Lean working directory. The install invocation used the relative `../Original.lean`. Portable reports/logs retain this second execution of the same12+8 controls; it adds no new semantic cases.
