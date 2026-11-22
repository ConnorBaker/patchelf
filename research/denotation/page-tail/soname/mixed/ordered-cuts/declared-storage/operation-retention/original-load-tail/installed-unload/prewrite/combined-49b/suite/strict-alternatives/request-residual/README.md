# Which source defines the second edit?

The ordinary compound `--set-soname changed --set-rpath /s` on a case-60 GNU-ld DSO has a feasible output that b7d5 rejects. The original SONAME points to the end-terminated string selected by RUNPATH. Changing SONAME removes this sharing before SET chooses what to do with the second path occurrence. Upstream publishes RUNPATH `/s` and keeps RPATH `/earlier`. Two separate b7d5 commands produce the same ordered names. In one b7d5 invocation the path stage also checks that result successfully, then the publication check rejects it: it recomputes the SET request on the original file. Filtering the requested SONAME out of that final comparison does not reverse its earlier contribution to the sharing count. [Exact operands and files](results.json.gz)

| Original SONAME at SET on the unedited file | SET `/s` alone, second RPATH | SONAME `changed`, then SET `/s`, second RPATH |
|---|---|---|
| Equal spelling in a different allocation | `/earlier` | `/earlier` |
| Same full string and terminating NUL | `/s` | `/earlier` |
| Same suffix spelling in a different allocation | `/earlier` | `/earlier` |
| Suffix sharing the selected string's NUL | `/s` | `/earlier` |

Each full-string pair and each suffix pair differs only in the original SONAME value word; the full ordered list of tag/spelling values is equal within that pair. Both have the same backing pool, including a second copy of the spelling in place of the uncalled weak import `__gmon_start__`. The unmodified parent fixture and its one-word SONAME-alias variant are also tested. These controls compare the path row effect, not the semantics of invoking that renamed weak symbol. [Generator, first-NUL decoder, and actual commands](replay.py) · [Independent native upstream comparison, 7540dbcb9](upstream-alias.json)

## Selecting the residual at the normal caller

Product `5e3a40a8221b9acfb6f83bdb227619f14e4bec78` on `b7d5e02535663dbdb275a6f6384665fdbb2e8f55` keeps the original file and uses the already executed path stage to determine the requested path rows. `flagActionStage` returns its existing `PathOccurrences.goal` value when whole-file processing reaches a registered SET. For counted operands it also captures the same original role geometry and bytes used by `checkCounted`; for literal operands the counted check is constant. The stage still elects the physical sharing at its normal execution point and still checks its immediate result. This is a result of sequencing the real stateful producer, not a premise about an arbitrary intermediate image.

After restoration, cache handling, and any remaining actions, `flagBytes` compares the reached request to freshly acquired published roles. It independently compares unedited nonpath names and symbols to the command source, permitting the previously supported name/role exclusions for later requested changes. Original object, version, startup, placement and OS-payload guards stay in their original order. A perturbed final RPATH changed to `/s` instead of `/earlier` fails the final check even though it would match the stale original expectation. A typed `flagFile` call for `/s NUL t` publishes full bytes `2f 73 00 74 00` at the linked RUNPATH index and retains the earlier RPATH. The latter test bypasses native argv-file decoding. [Final guard and counted check](Final.lean)

The ordinary main module uses the reached goal through both possible publication calls. Existing `flagRunActions` and `ordinaryPathBody` callers retain their earlier result types, and `FlagFileState` keeps its constructor. Other routes with no reached goal still compute the goal from their request source. The original goal check can therefore be retired on the reached route only. No new allocator or per-flag placement preference was added. An operation that fails before the path stage still has no residual. This comparison supplies no general source-only guarantee of placement or publication.

The 36 ordinary requests span six original layouts, SET and SONAME singly, actual two-command staging, one mixed call, mixed with later NODEFLIB and DEBUG, and a permutation that enables pre-edit prints. The patch and pinned upstream return success in all 36. On the 27 earlier b7d5 successes it preserves all measured output bytes and diagnostics. On the nine earlier refusals the final ordered names and policy words match upstream independently of physical row and string coordinates. Both clients print the original SONAME and selected path in the prescribed order, even when b7d5 then refuses; the harness also checks that a refusal leaves its destination sentinel intact.

| Normal product | Physical Lean lines | Project modules | Direct import edges |
|---|---:|---:|---:|
| e3ba | 34,837 | 147 | 347 |
| b7d5 direct placement | 34,868 | 147 | 347 |
| Reached SET on b7d5 | 34,896 | 147 | 347 |

The delta to b7d5 is 46 insertions and 18 deletions in Flags, including both compatibility entry points. This buys a larger measured acceptance domain, not a total source reduction. All four archived first commands from scripts 56, 59, 60, 61 retain the exact b7d5 output hashes. The later no-clobber path+ADD, path-only symbol-suffix and standalone SONAME checks in scripts 59, 60 and 61 still refuse with `initial LOAD tail overlaps an owned output`. See the parent placement comparison for separately developed alternatives. No candidate AOT build or full compatibility proof rebind was performed. [Patch](reached.patch) · [Compiled roots and original cases](bindings.json)

## Existing algebra and its limit

* `ClassView.sonameRequest` edits the final SONAME occurrence or prepends one if absent. The production `PathOccurrences.goal` additionally uses ordered linked/mapped roles, source byte offsets, first-NUL sharing and enumerated nonpath references. `MappedPathSet.normalize` preserves order within the retained and path subsequences while removing their interleaving from the comparison. None of these definitions requires replacement here.
* The historical `RoleRequest.set_then_rename` composes two checks that independently elect the same intermediate file and enrolled readers. Its `PathRoleValue.setPath` collapses duplicate paths; it cannot transport the physical secondary-RPATH rule above. `setPathRefs_comp` instead maps each path occurrence uniformly. The earlier one-step equation for the actual `roleGoal` expressly requires its sharing query at the selected terminator. [Role composition](../../../../../../../../../../../../../../production-cli-parity/ordered-dynamic-strings/role-request-composition/README.md)
* Lean's existing `StateT` sequences the file, print and failure effects. Mathlib's `Function.End` multiplies by function composition (`Mathlib/Algebra/Group/End.lean`); its Kleisli category composes effectful maps. Neither supplies the missing byte-origin observation when the carrier is only decoded names. A complete action can compose on a richer carrier such as the actual file. This patch saves an already computed result instead of implementing another such interpreter. The existing separate REMOVE/REPLACE/ADD dependency-name algebra describes an action on its own retained names and does not supply physical path sharing.

Run the following on AArch64 GNU/Linux with the pinned Lean 4.29.1 SDK and the parent suite's authenticated flat e3ba or b7d5 prefix. The verifier rebuilds only Flags and Main. The stand-alone command `python3 -B replay.py EDITOR` runs the six-input command matrix on any ordinary editor. The original b7d5 and candidate observations used the real root Main under the Lean interpreter; the upstream comparison used native executable SHA `48efde6a…`.

```sh
python3 -B verify.py --product /path/to/patchelf-lean-rebased --flat /path/to/flat --sdk /path/to/sdk/bin
```
