# An empty first path can require republishing the same bytes

On a relocated copy of Ubuntu arm64 libsqlite3-0 3.45.1-1ubuntu2.9, upstream writes the library after `--set-rpath ''` or `--add-rpath ''` when the file has no path tag. The bytes, absence of both tags, inode identity and result of `SELECT 37+5` all stay the same. GNU make 4.3 nevertheless rebuilt a checksum manifest depending on the installed SONAME symlink. The resulting manifest bytes were identical. The Lean command at `7994ad98f` skipped the write and the rebuild. On a mode-0444 copy the reference exited 1 and Lean exited 0. [Package, Makefile and query](compare.py) · [Original observations](observed.json.gz)

The reference tests presence of the elected path before comparing its spelling with the request. For an absent path and empty spelling it marks the file changed, then takes the zero-size fit without inserting any tag. A real empty RUNPATH has a non-null path pointer and takes the earlier equal-spelling return. Path removal and SHRINK each have their own absent-path return. The last file action writes when an operation requested publication, or when an explicit output destination exists. Its writer opens the elected pathname with truncation. [RPATH selection and fit](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L1809-L1936) · [Edit order and publication](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L2990-L3046) · [Actual write](https://github.com/NixOS/patchelf/blob/2b4b49d36b62690860414dd127f567be4f1f3208/src/patchelf.cc#L468-L500)

## File and package observations

Both reference and candidate libraries answered 42 after every tested invocation. The test creates a present empty tag by installing a nonempty path and shortening it. It constructs the resolution note on a separate copy bearing a nonempty path and live NEEDED entries. A debug companion has a memory-only named DYNAMIC, and a separate unversioned GNU DSO supplies the later failure. [Fixture](compare.py) · [All 32 cases and three phase controls](combined.json.gz) · [Independent reference build and replay](independent-reference.json)

| Original and command | Observed file action |
|---|---|
| Absent path, first empty SET or ADD, with or without `--no-clobber-old-sections` | Write identical bytes. The mtime changes, the checksum recipe runs and both path tags remain absent. |
| Present empty RUNPATH, empty SET or ADD | Skip. The timestamp stays fixed. An equal SET succeeds on mode 0444. |
| Present nonempty path, SET the same value | Skip. A preexisting resolution note remains visible. |
| Present nonempty path, ADD an empty operand | Publish a trailing colon. |
| Present empty RUNPATH, force an empty RPATH | Publish the tag change. |
| Absent path, no flags, query, remove or shrink | Skip. SHRINK overrides empty SET, and REMOVE overrides empty ADD. |
| Cached nonempty path, empty SET or REMOVE | Publish changed bytes and retire the note. SET leaves an empty tag. REMOVE leaves neither path tag. |
| Explicit output, including a byte-identical destination | Write the destination. A symlink or hardlink alias propagates the new mtime. A separate destination leaves the source mtime intact. |
| Empty path on a debug companion with a memory-only DYNAMIC | Skip. |
| Path print and empty first request followed by a failing version clear | Keep the earlier newline. Preserve the source and preexisting output, including both timestamps. |

The combined candidate corrected all three measured read-only return codes. Its writer uses Lean's existing permission diagnostic including the filename and code 13. Upstream prints `patchelf: open: Permission denied`. The stderr strings still differ. Independent nonempty first-ADD controls checked real providers returning 61/83 under the elected path style, removal of stale cache bytes, original fixed-offset strings and refusal on disagreeing owners. [File actions and exact diagnostics](combined.json.gz) · [Linked package and cache controls](first-add-package.json.gz)

## Semantics and cost

The file interpretation returns `Option ByteArray`. A `some` instructs the caller to write even when the result equals the source. A `none` lets explicit output copy the original. The path phase records the empty request inside the branch that elected an editable DYNAMIC and found no path tag, after excluding removal and shrink. The command returns the file action only after subsequent operations and readbacks succeed. A byte projection preserves the earlier byte-result interface and its print-prefix theorem. The two interpretations share the initial header and interpreter-print action. [Implementation and regression](file-action.patch)

The new `firstEmptyFile` theorem covers the four combinations of SET/ADD and ordinary/retained-section modes. Its assumptions concern the original header, original elected rows, absence of a cache marker, the original named path read, and the quiet environment/input read. The conclusion gives the actual argv action at the resulting IO world. It attempts to write the original bytes, returns 0 on success, and runs the command's existing error continuation on failure. The proof makes no assumption on writer success. A second checked comparison equates the full optional post-parse edit on the common original absent-tag domain, including forced RPATH, printing, debug and page-size arguments. [Registered theorem](file-action.patch) · [Full-result comparison](FullAction.lean)

The competing implementation scans the original path table in `processWords` when the final bytes compare equal. Both return identical outcomes across this matrix. The alternative needs a relation between the original and path-phase reads for arbitrary mixed requests with equal final bytes. We found no concrete input that distinguished these two candidates in that domain. It repeats name election for eligible commands. Both candidates preserve the prior 28 roots, establish the same new original-input theorem at the same public interface, and add the same 21-line regression. [Alternative implementation and proof](original-scan.patch) · [Observed results](retrospective.json.gz)

| Product on Lean 4.36.0-rc2 | Ordinary Lean | All Lean with registered proofs | Roots | Maintained Python test lines |
|---|---:|---:|---:|---:|
| First ADD at `17a7758c6` | 3,990 | 6,827 | 28 | 4,348 |
| Return the path-phase file action | 3,998 | 6,878 | 29 | 4,369 |
| Reread the original at publication | 3,996 | 6,885 | 29 | 4,369 |

The project's release measurement traversal reproduced these source totals and bound the two built natives to their distinct product and proof interfaces. [Cost and digest records](measured.json)

Apply either patch directly to `17a7758c6246e5c957ad0e0f6ba84891bc253aef`. From its `editor` directory run `lake build patchelf` and `./proofs/check`. With the phase-based version, run `lake -d proofs env lean -DwarningAsError=true /absolute/path/to/FullAction.lean`. Reproduce the cases with `python3 compare.py UPSTREAM CANDIDATE /lib/aarch64-linux-gnu/libsqlite3.so.0 OUTPUT.json.gz` as an ordinary unprivileged user. [Selected baseline and prior costs](../README.md)

## Independent file clients and other effects

The Nixpkgs hook invoked the combined native as `--shrink-rpath FILE` on fresh RUNPATH and legacy RPATH packages. With either native the library returned 31 after moving its package, 89 after withdrawing the first provider, and failed after the fallback was withdrawn. The original-input constructor admitted the RUNPATH package and predicted the exact bytes the hook wrote. It declined the legacy RPATH input. The read-world, two provider outcomes, intervening world and exact write/error equation in `NixFixup.fromOriginal` retain their previous public types. The proof now establishes `some out` directly after the probes. Its implementation of the single command uses the normal filename and named shrinking option. [Hook, readback and admission receipt](nix-calls.json) · [Adaptation](nix-proof.patch)

To repeat the Nix proof overlay, start with the phase-based patch above. Apply only the Slot module hunk of the earlier Nix `reuse.patch`, copy its `Shrink.lean` and `Filesystem.lean` into editor/proofs, then apply `nix-proof.patch`. Run `editor/proofs/check`. For the optional package interpreter probe, build `Editor:shared` and pass its actual libelf__editor_Editor.so with Lean's `--load-dynlib`. The proposed public file claim itself compiles without loading a native provider into the typechecker. [Nix source and replay](../../../../../../raw-provider/nix-fixup/) · [Adaptation](nix-proof.patch)

Other operations can independently request publication of identical Lean bytes. In the four-editor libbz2 comparison, removing and re-adding the original first dependency, and an identity rename matching an original symbol, caused upstream to write. Both pathname candidates skipped these writes. Choosing the second dependency instead changed the order and caused all commands to write. An identity map missing the symbol table caused all to skip. A future extension needs the producer's successful nonempty addition or an actual selected symbol hit as appropriate. Upstream's chosen allocation size is a separate observation. [Operation controls and 56 traces](inventory/README.md)
