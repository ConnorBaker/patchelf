# Print the bounded active DYNAMIC prefix

Product a0b6d2d367ca8e4fae849f6ce46bc2f4ee1622bf changes two production lines on d9e544f6e. The existing StoredRunpath.active reads complete records through the first DT_NULL. Previously the printer rejected an entire extent when its unused suffix contained part of another record. The printer now checks the whole physical extent and floors its capacity in records. The section fallback uses the same reader. LOAD ownership, PT_DYNAMIC uniqueness, file origin, i386 election, linked STRTAB and debug-only handling have separate checks.

PrintPath.read_terminated derives actual read success from the original extent, its complete active cells, nonzero tags and first complete terminator. The axiom audit uses the default three. The scalar tests cover ELF32/64, both byte orders and six lengths. Section-only NOBITS produces no stdout. An empty RUNPATH prints a newline and takes precedence over RPATH. Both old and new readers skip any RUNPATH after DT_NULL and select the last duplicate before it.

Both case61 DSOs start with RUNPATH /old at a 1,933-byte runtime extent. Across 36 setter calls (two files, two modes, three commands, candidate/parent/C), both candidate mixed argv orders printed /old before editing. Each output matched ordinary d9 SET-only bytes in its mode, reopened as /x, returned 47 from answer() and had tag 29 or 15 in glibc's active rows. These particular DSOs have no interchangeable library provider. Whole-file equality with C occurs on the baseline forced edit. Historical native d9, 6e and 3d print and compound calls and C are in previous-native-comparison.json.

Fifteen extent/ownership and five section-only controls compare untruncated, partial and missing stops. Both program and section accept a full stop followed by 0, 1, 15 or 16 bytes. A truncated or missing stop gives an unterminated error. C prints /old there, and also accepts the duplicate PT_DYNAMIC and overlarge runtime extent. The candidate rejects both. Both reject a section extending past EOF. In the linked post-stop-partial case C agrees with the candidate. The source regression retains both standalone SET and mixed print+SET with separate sentinel resets. They have distinct diagnostics on the truncated stop.

## Replay

Use Lean 4.29.1 and a coherent compiled product library with LEAN_PATH set for the project and lean4-cli. The fixture archive is in commit 1339a8bc7894a873dc8f16a6150616602e59ca81 under research/production-cli-parity/nix-occupied-version-slot/whole-3d2c9a1f/case61-inputs.tar.gz.

    mkdir fixtures
    tar xzf "$ARCHIVE" -C fixtures
    lean -DwarningAsError=true Prefix.lean
    lean --run Widths.lean
    python3 replay.py --lean "$LEAN" --runner Run.lean --fixtures fixtures --parent "$D9" --cpp "$CPP" --out cases
    python3 sections.py --lean "$LEAN" --runner Run.lean --source fixtures/opaque.so --parent "$D9" --cpp "$CPP" --out cases
    python3 verify.py cases
    python3 tail.py cases "$LEAN" --run Run.lean

The full matrix ran on a five-module interpreted source-reverse build on the d9 VM parent. The same five modules and the proof were then rebuilt using the separately sealed d9 native compilation inputs. The combined input roster has 105 project modules, with 317 fresh transitive edges. The second prefix ran ten setter/sentinel checks and the standalone printer. The initial diagnostic assertion on the truncated stop was corrected to account for the distinct messages. No new native executable was built in this review.
