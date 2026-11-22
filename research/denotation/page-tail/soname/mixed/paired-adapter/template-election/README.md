# Select the DYNAMIC template once

On every `ElfFile` and every optional typed target, `73d851871` returns exactly the same `ElfFile` as `fabc99469` from both `Adapter.applyDynamic` and `Adapter.toElfFile`. The new ordinary application elects the first DYNAMIC index once and reads the content at that index. The first-index theorem in SectionOps proves that the elected section has type SHT_DYNAMIC. The constructors of SectionContent then force its content to be `.dynamic rows`. Even a malformed table can have an empty array or lack a terminating NULL. A raw section cannot masquerade as that type. This proof needs no source-validator, target-validity, uniqueness or parser hypothesis. Both source checkers and an independent reviewer rebuilt and kernel-checked the equations. [All-input equations](Equation.lean) · [Definitional comparison on the original](Before.lean) · [Pinned product change](product.bundle)

The earlier normal application contained a fallback that assembled a new table using a zero string address and absent hash and symbol addresses. Reaching it would require the elected DYNAMIC section to have no DYNAMIC payload, which the type excludes. In the generated C from Lean 4.29.1 the old function calls `dynamicIdx e`, then `dynamic e`, and contains a call to `assembleEntries`. The new function calls `dynamicIdx e`, then `contentAt e` on that same index. No native-size or run-time speedup was measured. The standalone synthesis operation remains available to clients with an explicit `LayoutCtx`. [Refactor source bundle](product.bundle) · [Callee and source receipts](supplementary.json.gz)

An external consumer importing `Patchelf.Elf.Adapter` can still use the canonical assembler through a four-line compatibility module. Simply dropping the import from the original adapter made that exact consumer fail to resolve `DynamicSection.assembleEntries`. Ordinary internal CLI clients instead import `Patchelf.Elf.Adapter.Template`. A consumer relying on the old **transitive** export via `Patchelf.CLI` or `Patchelf.Main` now needs `import Patchelf.Elf.DynamicEncode`. The direct import of the compatibility module and the explicit-import repair both compiled. The public Patchelf umbrella still explicitly imports DynamicEncode and Adapter in its source. The measured builds cover Main and the OpToElfFactor client. [External client results](api.json) · [Replay](replay.py)

## Competing interpretations

The adapter retained a vendor tag with payload 72, a RELA entry, the same vendor tag with payload 71 and a terminal NULL carrying 99. Canonical synthesis instead produced STRTAB 0, STRSZ 44 and NULL 0. On a duplicate section input, normal application appended the missing NULL to the *first* table. The independently marked NULL 77 in the second table survived. Absent, present-empty and unterminated sections were checked separately. The `existing` column prints input rows. Both implementations produced identical full control output. [Input construction](Cases.lean) · [Exact rows](cases.txt)

The normal CLI ran six real command lines on each of two GNU AArch64 package files, under both implementations. Destination bytes and modes, command output, return codes, default validation and observations from actual Linux execution and glibc agreed between revisions. On the duplicate-SONAME source, positional `set-soname new` produces two `new` rows and changes the Linux exit from 53 to 0 on **both** revisions. The dashed `--set-soname new` preserves the first `sampled` row and returns 53. The refactor preserves this pre-existing difference. An initial dashed control put `--output` between the option and its operand and exercised a parse failure. The archived control uses the actual flag grammar. [Source fixtures and earlier positional results](../../../positional/README.md) · [Ordinary command receipt](public.json) · [Executable control](public.py)

## Matched costs

| Measured source cone | Original modules / lines / direct imports | Candidate modules / lines / direct imports |
|---|---:|---:|
| Main | 146 / 34,685 / 343 | 145 / 34,452 / 340 |
| Flags | 145 / 34,616 / 342 | 144 / 34,383 / 339 |
| CLI including positional operations | 85 / 27,468 / 213 | 84 / 27,235 / 210 |
| Direct Adapter API including canonical synthesis | 20 / 7,623 / 46 | 21 / 7,621 / 47 |
| OpToElfFactor | 44 / 18,369 / 112 | 45 / 18,364 / 113 |
| Main and OpToElfFactor | 152 / 38,213 / 360 | 153 / 38,208 / 361 |

The normal executable source cone drops 233 lines. Across all maintained production Lean under `lean/Patchelf*`, 37,533 lines in 158 files become 37,528 in 159 files. This includes the facade, the separate canonical synthesis code and three lines saved in the existing factor client. The earlier ADD file proof plus Main projects from 220 / 38,741 / 463 to 219 / 38,508 / 460 under this isolated change, retaining the historical proof sources and import edges. Further dispatcher changes need their own proof. The migration comparator additionally imports the canonical assembler to evaluate the old expression. Its cost is outside the ordinary application. [Complete counts](cost.json)

Run `python3 -B replay.py SDK_BIN AUTHENTICATED_FABC_FLAT`. The replay verifies the original product sources and recorded VM interfaces, reconstructs the exact two old bodies, builds the affected normal and factor clients, and rechecks both kernels and actual calls in a temporary directory. Both APIs remain callable through their documented modules. The bundle recovers the candidate as a Git object given the original parent. [Reproduction](replay.py)
