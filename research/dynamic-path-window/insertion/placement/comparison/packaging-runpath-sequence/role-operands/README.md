# Relocation operands retained across a packaging path edit

The requested observable records an optional main role and an optional PLT role. Each role retains its ordered RELA rows, including destination, symbol ordinal, relocation type and signed addend. The same interpreter also reads the ordered AArch64 symbol-name demands from the elected runtime symbol table and strings, and the eager version indices for its main and PLT phases. Each present empty role stays distinct from an absent role. The address of the table containing the rows and its serialized byte length serve the reader. They do not enter this projected value. The ordinal and relocation destination remain observable, so the theorem specifically permits changing where a table is stored. Symbol-table reindexing, rebasing every destination, and provider selection across arbitrary loader contexts would need additional interpretations. [Executable observation and public theorem](RoleOperands.lean)

The existing public source condition implies that the same three-placement caller sets RUNPATH, reopens the middle file for standalone removal, and succeeds. Its dependent result carries the requested path and restored declared-name observations and the independently elected GNU version requirements and definitions. The additional theorem derives a successful relocation-operand value identical on all three byte roots. Reopening the actual apt fresh, bluetooth-sendto stored, and no-spare rehome outputs gave six matching comparisons. The current writer still proves a stronger geometry invariant internally. This experiment changes the observer contract while keeping current admissions and implementation. [Public contract](../README.md), [actual output digests and comparisons](results.json)

## Discriminating the observations

A native AArch64 caller contains ordinary and alternate table storage, each holding the same six PLT rows. Both copies are present before the first comparison. Changing only DT_JMPREL from 1376 to 2072 leaves all 144 elected bytes and projected meanings equal. The previous geometry observation reports an inequality. The caller returns 11 on both files. Exchanging the two symbol operands 6 and 9 at the alternate address changes the retained rows, ordered demand names and eager demand pairs, and returns 22. Changing only one addend at the same address preserves the demand names and eager pairs while changing the row projection. The alternate executable declares BIND_NOW. The two native invocations use the default environment and explicit LD_BIND_NOW; this fixture establishes no lazy-binding result. The fixed public writer refuses this executable at its fresh candidate and then at source GOT0 eligibility. These loader controls and the three successful public sequences therefore measure different input populations. [Mutation and native checks](controls.py), [caller and provider sources](fixtures/)

## Refinement through the actual record bytes

On product 091820a, a successful ordinary runtime relocation check preserves the result of the actual runtimeRelocations reader. The identical-input fast path preserves the earlier result including an error. Given a successful source read, actual_role_read derives the same successful target read. The proof uses core's ReflBEq and LawfulBEq deriving for the existing ByteArray, Format and RelocationTable comparisons. Its conclusion retains production's full format, entry size and relative-count observations. [Production theorem](ProductionRoleCheck.lean)

For two successful research views at the same byte order, ELF64 RELA payload equality for each optional elected role is equivalent to equality of its ordered typed rows. Range.decoded uses the same table decoder that actually constructs the range. The reverse direction uses its encoder right inverse. It covers the signed 64-bit addend, including negative values. There is no symbol or version interpretation in this wire equivalence. The stronger public observer re-elects those reads separately. [Wire theorem](RoleWire.lean), [research reader](ResearchRoleBytes.lean), [production reader](ProductionRoleBytes.lean)

The extraction programs compared both actual roles byte-for-byte on 14 files, including nine source/middle/removed states and a negative-addend mutant decoded as −1. The compiler-checked implication applies whenever the same optional ranges and wire order have been elected. Agreement between the distinct production and research root selectors has been measured on these files; all-input selector agreement remains open. Production also accepts other classes and REL/RELR encodings outside this proof. [Individual role sizes, SHA-256 and signed readbacks](wire-results.json)

The public theorem/reader adds 38 physical lines to the fixed 410-module, 34,514-line proof cone. The result is 411 modules and 34,552 lines. The optional wire equivalence adds a further 27 lines. The actual production postcondition is a separate 19-line adapter with a five-module, 1,925-line importing cone. The two dual-SDK byte inspection programs add 9 and 10 lines; the public comparison executable adds 15. These changes retire zero production lines. [Compiler bindings and exact costs](verified.json)

## Reproducing

Rebuild the parent from its documented source catalogue with the pinned Lean 4.36.0-rc2 SDK and mathlib. Compile RoleOperands, RoleWire and the two research inspection programs in that order against the resulting imports, using the parent lake environment. Rebuild production commit 091820a with Lean 4.29.1; ProductionRoleCheck and ProductionRoleBytes import its ordinary ClassPlacement module. The tests take paths to the two SDKs and the verified source layouts explicitly.

Extract fixtures/caller.gz and fixtures/libboth.so.gz with gzip -dc into separate files. Supply an input directory containing apt.source, bluetooth.source, and no-spare.source matching the parent fixed-eleven receipt; the script checks their SHA-256 before running any writer. The script reproduces the actual public input/middle/output files in its fresh output directory and compares their digests to the earlier fixed record.

```sh
python3 controls.py --caller CALLER --provider LIBBOTH --sequences INPUT_DIR \
  --writer BUILD/source/PackagingRunpathMain.lean --lake LAKE436 \
  --imports BUILD/imports --mathlib MATHLIB --out NEW_CONTROLS
python3 compare_wire.py --production PROD091/lean --lean LEAN429 --lake LAKE436 \
  --imports BUILD/imports --mathlib MATHLIB --controls NEW_CONTROLS \
  --sequences NEW_CONTROLS/fixed --out NEW_WIRE
```
