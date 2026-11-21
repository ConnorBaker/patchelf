# A resident SONAME can satisfy a later dependency before directory search

The moved main executable has RUNPATH `$ORIGIN/../lib`. Its local library and a second regular file in `vendor/explicit.so` both advertise `libordered_choice.so`. They return 11 and 22 respectively. The following outcomes matched for ordinary ADD/REPLACE operations with both recorded editors. Paths below are relative to the moved package.

| Ordered test dependencies before libc | Mapped test objects in loader order | Function result |
|---|---|---:|
| Bare SONAME | lib/libordered_choice.so | 11 |
| Direct vendor path only | vendor/explicit.so | 22 |
| Direct vendor path, bare SONAME | vendor/explicit.so | 22 |
| Bare SONAME, direct vendor path | lib/libordered_choice.so, vendor/explicit.so | 11 |
| Direct vendor path, bare name, after changing vendor SONAME | vendor/explicit.so, lib/libordered_choice.so | 22 |

The slash-containing dependency is literally `$ORIGIN/../vendor/explicit.so`. Both editors prepend it ahead of an existing bare dependency. The reverse uses actual REPLACE then ADD. After moving the whole directory, removing the local library still permits the direct-first case. The bare-first executable fails with the local library removed. The last row uses real `--set-soname libother.so` on the vendor library. The return value remains 22 while the set of loaded objects changes. [The main program](main.c) also reports each test mapping using `dl_iterate_phdr`; [the replay](replay.py) resolves its path and checks the dependency ordinals and withdrawals. Each command runs with only `LC_ALL=C` in its environment. The two distinct providers are unversioned and define the tested function without IFUNC.

The [local derivation receipt](source.json) binds the actual interpreter, source archive and extracted source member hashes. In this glibc 2.44 source, `elf/dl-load.c:2241–2244` consults `_dl_lookup_map` before mapping a new object. Lines 1943–1967 search the namespace's loaded objects by names and, if needed, SONAME. Lines 1173 onward independently recognize the identity of a file already opened under another path. Only the name-reuse effect is needed here.

[Meaning.lean](Meaning.lean) instantiates the existing `ElfDenotation.FiniteNeed.run`, whose `resident` lookup precedes directory probes and whose `register` records the accepted object and its aliases. Four definitional equations distinguish both orders and the altered SONAME. The candidate lists are abstracted to the two known successful files, token expansion to its result, and the test dependencies to a prefix before libc. The model registers the SONAME eagerly, whereas the real loader can attach that name lazily when the lookup needs it. These four equations concern selected identities; symbol binding and enumeration of mappings in the experiment are independent actual observations.

This is one nonsecure initial namespace without preload or audit. Equal active search plans justify equal directory candidates once a fresh search occurs. Comparing loaded providers across different ordered dependencies also needs compatible resident names, object identities and search inputs. This is the distinction already documented in `research/denotation/denotational-redesign/CONSUMER-BOUNDARY.md`. There is no new global loader model or change to patchelf.

Run `python3 replay.py` for the two verified native editors and 26 guest executions. Compile the existing `research/denotation/denotational-redesign/dependency-search/FiniteNeed.lean` and then Meaning.lean with Lean 4.29.1. The replay builds only the tiny C fixture and cleans all temporary files.
