# A distributable first RUNPATH and RPATH editor with its file law

The complete source is available at local Git tag `lean-patchelf-lld-preview`, commit `22c7383239b521b2f0cdf249ddb52704761bcda5`. Build from that revision in `editor` with `lake build patchelf` and `sh proofs/check`. The verified AArch64 native in this checkout is [patchelf-lld-preview](../../../../../../../editor/.lake/build/bin/patchelf-lld-preview).

Apply the [standalone patch](release.patch) to selected source `5d147ccf3513c13fc20c78b6f4af2b4c7f166661`. It builds the ordinary native `d814a85538017647e37451cacb8589df45725baa8f814d1d05ec93db1c6650b3` and registers its public file certificate in the existing proof package. The patch contains the full source delta. The selected installation was left untouched.

```sh
git apply /path/to/distribution/release.patch
cd editor
lake build patchelf
sh proofs/check
```

The package pins Lean 4.36.0-rc2 and Batteries revision `4af7237d146261353907b06a01b6f3fc06cfa067`. For the AArch64 GNU/LLD fixture environment, run `python3 -B replay.py > received.json` from this directory and compare with `result.json`. The runner extracts the selected source in a temporary directory, builds the executable, runs the fresh kernel checker and executes the installed qualifier with `lake env lean`. [Complete runner](replay.py) · [Outcomes and actual Lake import closures](result.json)

## What gets published?

On the official fixed-base LLD input, the existing first writer cannot supply the requested path. The fallback obtains one row by moving the legacy finalizer into a prepended array cell. The executable and proof use the same `CallbackSource.acquire` to compute placement and an ordered set of assignments from the original. The qualifier predicts file bytes and reads ELF observations through scheduled input windows. Both the ELF directory and the loader elect the new array. Previously present cells retain their addresses and bytes. The certificate checks the compiled root's path, ordered name observations, debugger slot and enrolled versioned export. Earlier callbacks can change memory used by later calls. Their effects require a separate premise about the target at call time. [Source and file law](release.patch) · [Callback effect and counterexample](../callback-effect/README.md)

`CallbackPublic.qualify` returns a witness including `Publication.fileLaw`. It equates the actual `mainBytes` action to reporting and in-place publication under the plain filename, literal UTF-8 request, quiet environment and successful read specified in the type. It covers both path roles, omitted page size or explicit 65536, and print before or after SET. Successful publication requires the write to succeed. `readFailure` and `refusal` cover read errors and suitable original-file refusals. The 37 prior declarations keep their type digest and axiom checks. A new digest pins the three new declarations, file-law projection and both constructors. Dropping a declared observation field changes the constructor type even if the signature of `qualify` still returns a `Publication`. The patch digest binds the predicate definitions those types refer to. [Registered source](release.patch) · [Original CLI theorem](../public.md)

The first role-aware proof reviewed here omitted the loader-array and ordered-name fields from its witness. This distribution proves those stronger observations for both roles. On the official original and two files with independently selected VERSYM entries, twelve source offers predicted the exact file. Four 2,099-byte requests produced source-derived refusals. Each of the sixteen cases ran bare SET and both printed argument orders. All 36 successful file publications executed and returned 42. The official RPATH and RUNPATH outputs have distinct digests. Their fixed-address reader sees the requested spelling under the chosen role. The twelve capacity-failure invocations retained the input, previous diagnostic and blank line when printing was requested. Explicit 4096 lies outside the positive theorem. [Package outcomes](result.json) · [Page and role controls](../../replacement/roles/cases.json)

## Complete maintained cost

| Distribution | Linked ordinary Lean | Maintained lines | Maintained bytes |
| --- | ---: | ---: | ---: |
| Selected `5d147ccf3`, selected registry | 4,184 | 7,535 | 428,611 |
| Narrow `814bd8f8`, selected registry | 4,313 | 7,664 | 435,458 |
| Narrow `814bd8f8`, full structural public law | 4,313 | 8,314 | 470,134 |
| Both roles `d814a855`, full structural public law | 4,313 | **8,320** | **471,825** |

The widest release uses 19 native Lean modules (4,313 lines and 238,205 bytes) and 54 additional proof modules (3,818 lines and 226,351 bytes), including the full selected graph and Audit. Five build or adapter files contribute 189 lines and 7,269 bytes. The module sets come from the actual compiler `importArts` records of Main and Audit. Their union contains every project Lean module. These totals use the existing direct-distribution convention. Including the shared compiler pin and parent Lake lock adds six lines and 145 bytes to each total. Tests, patches and experimental drivers stay outside the executable and proof packages. [Per-file counts](result.json) · [Earlier measured distributions](../../replacement/additive/factored/README.md)

The narrow comparison included eight new proof modules (635 lines and 33,804 bytes) and another 15 lines and 872 bytes for the normal Lake roots and registry. [Narrow source and registry accounting](narrow-cost.json) A five-line theorem proving the realization's factorization by reflexivity disappeared when the proof imported the production definition and unfolded it directly. In a separate narrow ablation, checking the two scheduled byte windows compiled with 13 fewer lines in the qualifier and no 97-line storage module. That version drops the independent theorem deriving storage from the original geometry, write order and disjointness. The matched release retains the theorem. No previous writer is retired. [Structural theorem](../../../../../first-runpath/joint/storage/Storage.lean) · [Released source condition](release.patch)
