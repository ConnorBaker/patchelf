# Selecting the growing string-pool layout

On product `7558cd19ac1d9c07e70bc164912b93579b90c236`, a source-side test of declared raw section ownership rescues the installed Ubuntu libz long SONAME. It changes only that result across 42 ordinary commands. It still requires the existing compact, stored and separate placements and adds 53 production lines. Keep the incumbent layout selector. A one-line increase at the existing SONAME candidate check reaches four previously refused sources in the same corpus, providing a smaller post-emission comparator.

| Actual ordinary Main closure | Modules / direct edges | Physical lines | Result |
|---|---:|---:|---|
| 7558 | 147 / 347 | 34,830 | Stock long SONAME refuses; ADD and RUNPATH succeed |
| Shared typed layout with bounded byte comparison | 147 / 347 | 34,847 | Fixes stock; chooses a larger file unnecessarily on two previously successful alias edits |
| Owned raw-section conflict, original policy for unknown | 147 / 347 | 34,883 | Fixes stock; reproduces other 41 original outcomes including exact bytes or refusal text |
| Existing sparse repair before each SONAME candidate's acceptance | 147 / 347 | 34,831 | Four new SONAME successes; other ten SONAME outcomes identical |

The 14 originals were `base`, `cap128`, `cap256`, `cap257`, `duplicate`, `gap-even`, `gap-odd`, `gap-zero`, `huge`, `libz.so.1.3.src`, `named-dead`, `needed-alias`, `orig160`, `orig96`. Each was given the same literal `$ORIGIN/../lib/long-directory-name` via `--add-needed`, `--set-soname` and `--set-rpath`. Each invocation used the ordinary main, a separate destination initialized to a sentinel and an unchanged source. The receipt contains 140 actual command records across the three 42-call runs and the 14-call SONAME comparator.

## Why the source projection matters

The +17 trial compared every demanded initial memory byte in two 4 KiB loader modes to an encoded point of a candidate from `prepLayoutForEncodeWith`. It chose the separate layout on mismatch or when an activation's total span exceeded 256 bytes. On the alias input, it produced 132,520 bytes where the incumbent produced 67,360. Reopening the incumbent's actual compact ADD before sparse repair showed that it **already retained the entire observation**. The trial forecast a different layout. Actual `encodeEditWith` first tries extending the source pool and considers DYNAMIC coverage, lost mappings and PHT placement. The available encoded-byte equation applies to the supplied layout. Choosing that layout is a separate obligation. The initial trial also changed some refusal diagnostics.

The +53 trial factors the exact existing typed layouts out of `encodeWithTable` and `encodeEditWith` (+7). Both former encoders equal the factored encoders on all arguments by kernel-checked definitional equality. Its `rawConflict` and public caller changes (+46) acquire the actual original LOAD-tail observations, decode prospective typed header tables and ask `initialOffset` for the backing selected in each activation. At an intersecting physical byte they compare the final covering raw section's data to the corresponding original demanded value. This reads the prospective raw section directly without serializing the whole file. A witnessed disagreement tries existing alternative layouts before compact; unknown or error uses the original order. This trial changes ADD and SONAME. The ordinary RPATH path remains a control. The earlier +17 trial also changed its late fallback.

On stock libz, the eight zero bytes overlap a prospective raw `.gnu_debuglink` payload in the compact layout. Actual compact ADD fails both retention and attempted repair. When the debug section moves to 0x1a000, the two gaps with spare 0x41/0x42 bytes and the zero gap allow the incumbent public outputs. The owned-conflict trial also keeps the short alias output. The positive stock SONAME is SHA256 `7a50b51055662d99b5cdf9b55a7fd4ec211108bb5a75a52baa55bc3743ac27e6`; the complete debuglink matches the source. Real dlopen/CRC/getter/dlclose gives `1.3 cbf43926 0000000000000000 1`. A subsequent NOLOAD lookup under the requested SONAME identifies the same handle while loaded, and a new consumer links with that exact DT_NEEDED. The stock ADD/RUNPATH outputs also passed the unload client.

## Where the tests stop

- The owned-conflict test bounds file-backed visits at 256, including repeated visits across loader modes. Exhaustion is unknown and uses the original order. Each cap input has 64 dormant DYNAMIC bytes in addition to its 128, 256 or 257 LOAD-tail bytes per mode. On cap257, real compact ADD conflicts with an owner even though the test finds no witness. On the three cap inputs the +1 comparator accepts SONAME; the +53 preflight retains the incumbent refusals.
- A sparse original has a span of 1,099,511,629,177 bytes with zero or one nonzero block depending on loader mode. Prospective table election on its compact ADD returns “runtime program table has conflicting page backing.” The original ordinary RUNPATH success and ADD/SONAME refusals survive the +53 trial. Separately, on that original with one file byte changed, actual sparse repair restores the exact 2,049-byte source; this last comparison tests repair directly.
- A projected demand on the genuine compact ELF header at physical zero asks for zero in place of 0x7f. The raw-section test reports false and actual repair refuses. Opposite values at one backing byte likewise refuse; requesting its actual value in both modes succeeds. These are injected demand controls with a definitional link to the production test for normally acquired demands. They establish the scope limit of the forecast. A complete choice would also need header ownership, consistent assignments for aliases and zero-fill constraints.
- The +1 comparator reuses `InitialLoadTail.place` on each emitted candidate before accepting its SONAME. It establishes neither a prewrite decision nor a universal preservation theorem for the whole ordinary command. An earlier source acquisition on nonidentity calls can affect other errors.

The sparse trial recompiled the 14 affected product modules; its two generated proof/control leaves use 31 and 58 lines including predecessor bodies, the injected test and its driver. The dedicated diagnostic and count drivers use another 26 and 8 lines. None of this proof/support code displaces production declarations. Three fresh whole-CLI VM runs per cell had median baseline/refined times of 3.35/3.00 s (stock SONAME), 4.05/3.70 s (stock ADD), 3.11/2.95 s (alias ADD) and 2.41/3.01 s (huge RUNPATH). Process startup and concurrent load are included. Raw interleaved timings, including a separate three-method SONAME comparison, are in the receipt. There was no editor AOT build.

## Replay

Use the bound 7558 flat product prefix and input matching the preceding [prewrite replay](README.md), the product Git repository, and the Lean 4.29.1 SDK bin directory. The runner authenticates the parent, generates the originals, applies each optional patch in a temporary directory and checks statuses, diagnostics, original immutability and destination hashes. It also checks two proof roots, the injected controls, stock debuglink, dlclose, SONAME identity and downstream link using the local AArch64 host compiler and readelf.

```sh
python3 selector-replay.py --repo "$PRODUCT_REPO" --sdk "$SDK/bin" \
  --prefix "$BOUND_7558" --libz "$ORIGINAL_LIBZ"
```

Use `--variant baseline`, `trial`, `sparse` or `post` for partial replay. The optional patches are independent and no product branch changed. [Command and timing receipt](selector-results.json.gz) · [Actual source-side changes](selector-sparse.patch) · [Post-emission comparator](selector-post.patch)
