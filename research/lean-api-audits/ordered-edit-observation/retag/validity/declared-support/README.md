# Which ordinal FORCE guarantees survive the wire validator?

**The old qualifier admits an ordinary edit that 5854b9385 refuses.** The strengthened source theorem retains its previous conclusions when the original ELF also has bounded, disjoint declared section support. This condition can be checked before constructing the target. Both previously certified Nix Bash inputs satisfy it. [Original theorem and qualifiers](../README.md) · [New proof](source.patch)

## A qualified input that changes disposition

Start with the genuine compiled AArch64 duplicate-path DSO from `make_package(root, True)`. Request forced SET to the currently selected spelling `old`. The DYNAMIC file interval is [65232, 65504). Row 13 is the last RUNPATH, row 14 is the first NULL at 65456 and the declared capacity is 17 rows. Move the nonallocating, one-byte `.comment` to 65503. The selected tag and every actively decoded DYNAMIC row are outside that byte. Both declarations still claim it.

The unmodified 912 case drivers accepted **every original condition** and the old parser/validator. The command returned the predicted splice, whose SHA-256 begins `be4f2fecd373`. On the same file 5854 refused with the section-overlap diagnostic and preserved the destination sentinel. A zero-width comment at precisely 65503 succeeds on both binaries. A one-byte comment beginning at 65504 overlaps the next section; both binaries refuse. The positive and negative inputs keep their original bytes throughout. [912 original-source and publication checks](old-cases.log) · [5854 support checks](positive.log) · [Paired native files and diagnostics](native.json)

## Recovered source theorem

`OrderedRetag.validatedOriginal` has one additional premise, `RetagValidity.Declared src.size h ss`, where the historical hypotheses already recover header `h` and the actual section table `ss` from `src`. Positive-width file-backed sections fit in the original file, and the declared intervals are pairwise disjoint and disjoint from the section header table. The production predicates exempt NULL and NOBITS sections and admit an empty interval inside a nonempty interval. Earlier original parsing, selected-row and typed validity hypotheses still apply.

The retag is a size-preserving eight-byte splice. The original frame for the section headers gives the identical decoded target table. The proof transports the independent raw support facts using that equality and the actual parsed header. The pre-existing typed proof supplies validity, segment coverage and INTERP/DYNAMIC agreement. Together these imply full target parsing and `validateBytes out = .ok ()` for the exact bytes emitted by `flagPathResult`. The ordinal, fresh row array, both named owners and last-occurrence equations are preserved. The separate converse proves that success of `validateImageSections` entails all three support conditions of its actual byte image. For this splice those declarations and file size stay equal, so the extra original condition is necessary and sufficient **for the wire check on the already typed-qualified domain**. These theorems use the ordinary inactive-segment policy (false). The typed-to-wire lemma and converse allow independent optional dynamic and symbol pools. [Proof delta](source.patch) · [Converse](Necessary.lean)

The new proof still concludes success of the actual path action, parsing and byte validation. The normal command and its destination write also ran on the concrete originals. A universal complete `flagFile` equation, loader lookup, or header transport through an arbitrary moving writer requires its own argument.

## Caller and package scope

* In `Flags.lean` on 5854, `ordinaryPathBody` validates changed output at line 861. The mode candidate at line 814 can also decline on the changed wire check. `storedPathNative` uses `validateBytesAtPools` at line 778, after electing the dynamic and symbol string sections. `storedPathValid` can invoke it on both input and result and is an alternative only on a non-FORCE branch at line 1411. The general two-pool lemma transports support **after** these string-table elections; it supplies neither pool election nor a guarantee on which fallback wins. Typed `validateElfFile` keeps the old choice of geometry booleans, including the interpreter call with `preservedEmptySegments := true`.
* `publishFlagFile` performs its own role, startup and byte checks. It does not unconditionally call the ELF64 wire validator. In `publishPathFile` the line 618 check requires the optional x86-64 header placement. The historical i386 standalone SET proof rules out this placement on its source profile; grouped ELF32 OSABI/SET reaches `publishFlagFile` directly. The mixed SET/REPLACE proof disables the placement via `ordinaryPathSet = false`. MIPS cache removal also has no ordinary SET. This is a source trace of the relevant calls; the four full 912 public graphs were previously kernel-checked against 912. This packet recompiles the ordinal theorem on 5854. [Prior four-family receipt](../../../../../production-cli-parity/cli-completeness-5df/effective-nodeflib-laws/shared-command/joined-912e9c71f/README.md)
* All five files from the previous provider certificate (four mixed and one standalone) match the archived hashes byte-for-byte with both normal native editors. Both genuine installed Bash cases satisfy the new original support condition. The candidate reproduced the original stage qualification, validated output and ordinary command hashes `162ec44c…` and `9d16ba9a…`. The historical lookup experiment still distinguishes the first RUNPATH from the retagged RPATH and store resolution from private resolution. [Five provider comparisons](native.json) · [Nix source-to-file checks](nix.json) · [Prior loader results](../nix-bash.json)

## Cost and reproduction

5854 changes one production module (+40 physical lines relative to 298e). The three modified proof leaves total 312 lines versus 279 (+33); the separate converse adds 22 lines. The candidate joined theorem reaches 159 project/research modules and 35,344 physical lines. The inherited 145-module product closure contributes 34,148 lines. The 14 compiled research leaves contribute 1,196 lines. The independent reviewer recompiled Wire, Joined and Necessary and ran their kernel checks. The 912 lower matched all 146 source and 584 facet hashes of the historical Main receipt. [Actual upper import bindings](bindings.json) · [Closure census](cost.json)

The runs used Lean 4.29.1 with fatal warnings, the archived 912 direct-compiler Main tier, and the independently compiled normal Lake tier for 5854. The two native hashes in native.json identify the tested binaries. Supply the following read-only inputs to replay the builds and controls in temporary storage:

```sh
python3 replay.py --repo "$REPO" --sdk "$SDK_BIN" --old "$DIRECT_912" \
  --new "$LAKE_5854" --cli "$LAKE_CLI_5854" \
  --native "$NATIVE_5854" --previous "$NATIVE_298E" \
  --bash "$ORIGINAL_NIX_BASH" --cpp "$PINNED_CPP"
```

The optional last two inputs enable the installed Bash comparison. Original fixture generation uses the registered package build and the host C compiler. This evidence binds the 298e→5854 comparison. The implementation integration branch 229ce6249 shares ceeccc32 as merge base; applying the validator there needs a separate integration source and caller binding.

The general default-pool characterization at `1ca39d78f` separately proves wire validation equivalent to parsing plus loader geometry and declared support. Its pointwise backing predicate is equivalent to the failed-search boolean used here. It can supply both directions for the ordinary default pools. The two-pool forms here also cover the independent pool parameters passed by the stored-path reader. The retag caller supplies the original-to-emitted table and size transport in either formulation. [General validator characterization](../../empty-support/WireValidation.lean)
