# Pathless removal still invalidates a consumed cache

Keep the command-specific invalidation already implemented on `5a9d5f6e`. No additional production change is needed. The request removes the object's persistent run-path resolution hint, even when its active RPATH/RUNPATH list is already empty. This follows the actual upstream named-cache behavior and the application consumer; the runtime-only difference comes from upstream's section-name-only ownership selector.

The pinned upstream `modifyRPath(rpRemove)` calls `removeResolutionCache()` **before** testing whether a path exists (`src/patchelf.cc:1861`). That remover looks up only `.note.nixos.ldcache` (`:2312`). Its comment explicitly requires scrubbing descriptor bytes so Nix reference scanning does not retain obsolete store dependencies. The current production normal action instead uses the actual shared cache owner, which recognizes both named and mapped notes. Its numeric removal fast route is eligible only when that source owner returns none. Other operations retain their independently stated policy; no global hiding of mapped caches is introduced.

The proposed Nix glibc consumer scans PT_NOTE records independently of section names. Its `_dl_nixos_cache_runpath_stable` starts true and changes this only when DT_RUNPATH exists; absent RUNPATH therefore does not disable a surviving note. `_dl_map_object` tries that note after LD_LIBRARY_PATH. These exact source functions are in the pinned `ldcache.patch` at lines 32, 192 and 238. This is a real resident reconstructed proposed loader, not a claim about every deployed Nix/glibc version. [Existing build provenance](../../../../../../denotation/cache/proposed-native-loader/README.md).

## Native result

A genuine cached requester calls zlib through its imported symbol. The shared certified pure compactor first removes RUNPATH while preserving the note. Changing only the note section's spelling produces the runtime-only case. No hand-built cache descriptor is substituted.

| Pathless requester | Upstream removal | Previous and current Lean removal |
| --- | --- | --- |
| Canonically named note | No cached lookup; loader exits 127 | Same bytes and outcome |
| Runtime-only note | Keeps the exact cache; zlib 1.3.2 loads from the recorded Nix provider | Scrubs the cache; no hit; loader exits 127 |

The two original pathless sources both load that provider and return `value=1.3.2`. `loader.json` records all eight runs, the actual provider pathname and output hashes. The absent-provider result is the expected consequence of removing the only remaining resolution hint in this declared loader/environment, not evidence of an arbitrary validity failure. The fixture loader has no alternate zlib directory in its declared search environment.

## Package references are a separate observation

On the first fixture, old inactive RUNPATH bytes still contain the same store hash. Actual Nix derivation output scanning therefore keeps zlib in the closure even after the cache is scrubbed. Removing one descriptor does not establish global dependency elimination.

A second fixture uses the actual upstream command to set the hidden-cache requester's path to empty, scrubbing the old text. The empty RUNPATH disables this loader's hint and yields exit 127. Upstream then removes the empty tag but misses the hidden note: the loader starts using that note again, exits 0 and loads zlib. Current removal scrubs the note and remains at exit 127. These are actual normal file operations, not a synthetic note rewrite.

For each copied result a Nix derivation declares the provider as a candidate input and emits exactly the file bytes. The real output scanner and `nix-store --query --references/--requisites` find zlib and its closure for the upstream output. Current removal has no references and its closure contains only the output itself. `closure.json` records both the non-distinguishing first fixture and this distinguishing scrubbed fixture. The derivations create disposable research outputs; no provider is modified.

The preliminary `nix-store --add` records report no references even on files containing and using the provider. They are retained in `add-only-not-scanner.json` and receive no reference-scanner credit. The subsequent derivation output scans supply the controlling evidence.

This supports the existing command semantics on the stated ordinary native case. It does not prove universal loader equivalence, all hidden-note ownership, complete package closure cleanup, or a source-useful IO theorem. Full pure removal observations and cache invalidation are separate effects. A cache-free repeated removal remains byte identity; a pathless cached request deliberately may change bytes and provider resolution.

Replay: `python3 replay.py --cached ORIGINAL_CACHED_REQUESTER --app APP --loader PROPOSED_LOADER --libc-dir MATCHING_LIBC --provider-store ZLIB_STORE_PATH --candidate FINAL_5A_BINARY --legacy OLD_BINARY --upstream PINNED_C_BINARY --lean LEAN --imports COHERENT_IMPORTS --out FRESH_DIRECTORY`. This creates local Nix derivation outputs with sandbox disabled for the explicit host copy builder; it does not edit the declared provider. Every external source and executable remains byte-identical.

The exact published runner was executed from explicit inputs in a fresh directory: eleven loader runs and five actual Nix output-reference scans passed. `portable-replay.json` records those results and all external executable/source hashes. No new production or proof definitions were added for this application decision.
