# Standalone ELF32 interpreter growth on the normal native executable

Candidate `f1764a1f9076585faef6dd95711f75fddc21c467` recovers all four previously refused standalone interpreter edits. Its output names `/packages/relocated/toolchain/lib/ld.so.1` in PT_INTERP on the versioned MIPS executable and the upstream i386, armhf and s390 fixtures. On MIPS the real glibc loader starts the program before and after moving the installation. With the direct and transitive libraries staged explicitly, it prints “Result is 46” and exits 46 both times. Removing the requested loader makes the otherwise identical guest exit 255; restoring it recovers exit 46. Evidence on the other architectures is readback from the emitted files. [Original counterexample](../README.md) · [30 paired case records](interpreter.json) · [Ownership checks and loader withdrawal](owners.json)

The normal Lean 4.29.1 native executable has SHA256 `d4475fa96b9bdf83b7683f854536f08ab661461f12e1056a3715abfabe8f21f6`. A fresh source archive, clean Cli checkout at `7802da01beb530bf051ab657443f9cd9bc3e1a29`, and one 233-job Lake build produced it. The binding receipt identifies all 222 tracked input files, 119 compiler setups, 7,152 recorded import artifacts, their 351 distinct file digests, and 108 linker inputs. [Bound native receipt](bindings.json.gz) · [Binding audit](bind.py) · [Build log](native.log)

## What changed in the emitted files

| Original | Interpreter file offset, before → after | Change in file size |
|---|---:|---:|
| MIPS little-endian | 404 → 2,008 | 0 |
| i386 | 308 → 1,336 | +4,096 |
| armhf | 308 → 1,048 | +32,768 |
| s390 | 308 → 1,784 | +4,096 |

Across the 30 original source/request/editor combinations, only those four former refusals changed. Every earlier successful comparison retained its output digest. On each new success, the named section, PT_INTERP, and the independently selected file origin for every supported page size read the assigned bytes. Original DYNAMIC and string-pool contents survive. The MIPS request with `--no-clobber-old-sections` retains the original interpreter bytes; an argument file containing a NUL and a non-UTF-8 suffix retains the full counted payload at the destination. An independent program payload over an unchanged field succeeds. One over a changed field, two over the mapped tail and one mismatched source VA refuse with the existing destination preserved. The refusal on an equal mapped-tail prefix is a limitation of the constructor. [Corrected independent reader](owners.py) · [All eleven outcomes](owners.json)

The first version of that reader used the last program LOAD in its page loop when reporting `originalPairedOwner`. Reopening the selected owning LOAD fixes ten false negative classifications. The differing-runtime-address control remains false. The corrected run agrees in every other field with the first run, including writer result, payload locations and guest outcome. [Field-by-field comparison](owner-recheck.json)

## Remaining public interaction

Adding `--print-interpreter` to the very same longer SET still prints the correct old name, then refuses on all four source files. Upstream prints the old name and publishes. A short fitting replacement with the same print flag succeeds in both editors on all four. In the new product the standalone whitelist reaches `ClassPlacement.growInterpreter`; the mixed class handler still invokes `View.setInterpreter`, whose extent must fit. The MIPS compound setter combining interpreter and forced `$ORIGIN/lib` also retains its earlier refusal; the corresponding upstream output starts with its own relocated providers. These distinctions limit the standalone result. [Actual argv, stdout, stderr and output state](print.json) · [Mixed print reproducer](print.py) · [Predecessor and compound controls](../README.md)

## Whole-suite comparison with 67896975

Both whole suites were run once on the new native. All 63 upstream fixture files, including all 58 ELF files, matched the prior published fixture hashes. The compiler-generated local hello matched as well. All 155 historical verdicts agree with 67896975. Upstream has 65 passes and nine skips. Local has 79 passes, the inherited strategy-diagnostic failure in case 60, and one linker-dependent skip. Revised case 60 and the source-tracked strengthened case 61 pass separately. The unchanged upstream property script produced 25 passes and six skips at seed 20261119. The nine upstream skips still comprise five x86-64 layout scripts, two missing MIPS relative-map fixtures, one ELF32 requirement and one linker-dependent VERDEF placement. The guest and ownership controls above are separate supplementary observations. [Full transcripts, script hashes and exact fixture comparison](suite.json.gz) · [Historical suite and two-script source revisions](../../foreign-official-mips-pages/whole-67896975/README.md)
