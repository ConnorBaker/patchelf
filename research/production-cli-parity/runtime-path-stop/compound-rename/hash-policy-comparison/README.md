# One shared SysV table versus two GNU tables

This comparison separates a lookup request from hash-format availability. It does **not** change the ordinary CLI. Its production parent is `0051da1f` (documents `a01c9026`); the parent still preserves source GNU availability when it can realize the request and refuses incompatible split-view GNU cases.

On each original source, the selected linked symbol is `stub`; the independently loaded symbol is `/long/available/original/path` or its `path` suffix. Asking for linked `changed` should preserve the loaded export and its ABI referent. A shared GNU terminal word cannot represent incompatible upper31 hashes in the earlier single-ordinal family. A one-bucket SysV chain has no hash-word equality restriction. Its bucket is ordinal1; chain1 is zero. Each role still compares its own actual name and eligibility.

`CommonSysv.commonSysvRename` uses the existing ElfFile section update and `SysVHashTable.write`, followed by the existing actual typed encoder. It operates after actual ordinary `runFlags` removal and `renamedSymbols`. On GNU-only input it reuses the GNU section as an SHT_HASH payload and changes the dynamic GNU tag to HASH. On dual input it updates the existing SysV section and removes the runtime GNU tag; the linked rebuilt GNU section remains. There is no new allocator or raw ELF backend. The helper is research-only and is not an ordinary action/fake flag.

That policy intentionally loses GNU availability. Pinned upstream `2b4b49d` calls both existing rebuilders in `src/patchelf.cc:2801`; the GNU rebuilder selects an existing `.gnu.hash` at line 2606 and returns if absent, while the SysV rebuilder does the analogous check at 2746. Upstream rename does not perform this conversion. Therefore the SysV result is a useful **lookup-only alternative**, not a claim of unchanged hash-format/policy observations or upstream byte parity. Two independently realized GNU tables preserve the original algorithm availability and satisfy the stronger policy. Both alternatives resolve the requested linked export and retained loaded export in these controls.

The source-only qualifier checks an actual original `SymbolQueryRole`: two declared names and ABI records; ordinal0 has NoName and is ineligible; ordinal1 is eligible. A separately loaded role must also have an actually successful original own-name query at ordinal1. A selected linked role may originally lack that lookup: the canonical split GNU source does, so requiring every selected old query to resolve would incorrectly exclude it. The qualifier returns a proof-carrying witness. `RoleSysv.realizeOne_answers` derives **all query results of the constructed role**, retaining the original ABI record and changing only the chosen name and common hash. No future target or check success appears in the qualifier.

This is a useful ROLE-level construction theorem. It is **not** an actual emitted-ELF/public useful-success theorem. The comparison checks the computed ELF's fresh names, path absence, retained four-tag strings and effective query ABI answers, then executes it. The link from the same emitted hash bytes/ELF selection to the proved constructed role remains open. A tentative wire proof tried broad unfolding of actual `queryHash`/HashMap on the 20-byte payload and ended in stack overflow. That failed draft is held outside this live packet and receives no acceptance credit. No mirrored decoder or large proof stack was added.

The final replay starts empty, strictly compiles four leaves with Lean4.29.1 and independently kernel-checks them. All four source qualifiers pass (11 roles on GNU-only, 22 on dual: linked plus five page sizes/two runtime DYNAMIC roles). Four actual computed ELF files validate and pass fresh query checks. Twenty native checks cover the original, SysV runtime, SysV linked interpretation, independently constructed two-GNU runtime and two-GNU linked interpretation for whole/suffix GNU/dual inputs. The source and loaded queries return 42; the selected renamed query returns42; unrequested names remain absent. The linked interpretation check explicitly re-elects the emitted SHT symbol/pool/**hash** declarations in a separate file. These copies are independent observation controls, not files published by the normal CLI. No versioned-provider claim is made: these fixtures have one unversioned export.

Full files are **the same size** for SysV and independent-two-GNU outputs in all four cases (66856,66944,66832,66920 bytes respectively). The20-byte SysV payload versus a 36-byte GNU payload does not yield a file saving because both fit existing space. Counting SHT hash sections alone would also miss the independent runtime GNU copy.

The live Lean comparison has 134 physical/131 nonblank lines: constructor 22, actual-role proof 34, source qualifier 33, actual caller 45. There is no production retirement. Compiler-derived project/research dependency cones, excluding SDK and Cli package source, are:

| Root | Modules | Physical | Nonblank |
| --- | ---: | ---: | ---: |
| CommonSysv | 12 | 5679 | 5026 |
| RoleSysv | 16 | 4080 | 3612 |
| Qualify | 17 | 4113 | 3643 |
| Compare | 102 | 27853 | 24951 |

Narrowing the helper import from RenameQueries to SectionOps cut its standalone cone from 84 to 12 modules, but changed **no whole Compare cone**. This is no demonstrated whole-caller concision win. The earlier separate-GNU construction is a distinct realization with stronger availability retention; its full implementation/proof cost has not been replaced by this smaller, weaker-policy comparison.

```sh
python3 replay.py --sdk SDK_ROOT --lib FROZEN_0051_LIB --cli-lib CLI_LIB \
  --fixtures REGENERATED_CALLABLE_FIXTURES --separated INDEPENDENT_TWO_GNU_OUTPUTS \
  --output NEW_DIRECTORY
```

The first portable runner failed because leanchecker could not find its child `lean`; the corrected runner explicitly prepends the selected SDK/bin to PATH. A later source-profile refinement added the reserved-null/count guards. Final evidence is source-specific; the earlier passing finite outputs do not certify that refined source predicate or the failed wire draft retroactively.
