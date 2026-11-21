# Equality of the staged and production MIPS path setters

On the c6c9dc6c product, the same all-input equation and the same public caller compile with a 2,666,232-byte equality module. The earlier module is 22,243,192 bytes. The equation covers successful output, unchanged output and the exact first error string for arbitrary file bytes, request, flags, page and optional dependency. Production stays unchanged. The enclosing FittingPublic cone on this pin goes from 72 modules and 21,067 physical lines to 72 and 21,059.

| Equality proof | Lines | Equality module bytes | User CPU seconds |
|---|---:|---:|---:|
| Earlier simplification under both full computations | 31 | 22,243,192 | 42.90 |
| Same simplification with a faithful WP bind congruence | 40 | 22,258,032 | 37.47 |
| Bind and conditional congruence at the current decision | 23 | 2,666,232 | 14.58 |
| Same decisions with a faithful WP bind rule | 32 | 2,683,968 | 14.49 |

Each timing is a single strict compile on the same SDK and input modules under shared machine load. Module sizes and hashes are recorded in [measurement.json](measurement.json).

The smaller proof pushes the extra continuation through a common bind by associativity and pointwise equality on the successful value. On failure both sides propagate the same error. A conditional requires two continuation equations. After the shared reads reach the source string, the proof splits on the original lookup and optional dependency. Reflexivity discharges the identical tails. This avoids simplification of both complete setters under every nested loop.

The WP variant uses Lean 4.29.1's Std.Do.WPMonad.wp_bind and Except.of_wp_eq. It tests equality against the entire Except result in both postconditions. Ignoring the error payload can equate two different diagnostics even when every success predicate is quantified. [Checked counterexample](ErrorObservation.lean)

## Replay

Use the source-bound c6c9 library described by the parent's bindings-c6c9.json.gz, the matching SDK bin directory on PATH, and a fresh working directory. For the selected proof, copy SplitEquality.lean from this directory. For the head-WP comparison, apply wp.patch to that copy. For the baseline and the whole-WP comparison, obtain the parent's SplitEquality.lean at commit 22911e80c and apply wp-only.patch only for the latter. With LIB the absolute path to the bound library, and PUBLIC the absolute path to the parent's matching FittingPublic.lean, run

```sh
export LEAN_PATH="$PWD:$LIB"
lean -DwarningAsError=true -R . -o SplitEquality.olean SplitEquality.lean
leanchecker SplitEquality
lean -DwarningAsError=true -R "$(dirname "$PUBLIC")" -o FittingPublic.olean "$PUBLIC"
leanchecker FittingPublic
```

All three alternatives passed both kernel checks and recompiled the actual FittingPublic to the original artifact digest 813adc8eabeee03ac84d584a4433d00d9763ae6c7dcb598070dfbd9c2dfdff44. The selected proof also passed the parent's cases.py with eleven layouts, six counted requests and five original-retention controls. That run used the previously verified product library and a fresh proof pair. It did not rerun native commands.
