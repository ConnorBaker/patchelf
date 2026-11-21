# Which edited files still contain a Nix reference?

The installed Nix scanner found the old candidate in 21 of the 24 joint-first outputs. The serial-first chooser and upstream each retained it in 24. The three removals were `short-free-24`, `zero-free-12` and `zero-free-24`. On all twelve inputs whose static symbol 7 names the old store path, every editor preserved that name and the scanner found the candidate. [Per-file NAR results and SHA-256](report.json.gz)

| Regular ELF file family | Files | No hash copies | One copy | Two copies | Nix candidate present |
|---|---:|---:|---:|---:|---:|
| Original | 6 | 0 | 0 | 6 | 6 |
| Serial-first | 24 | 0 | 0 | 24 | 24 |
| Joint-first | 24 | 3 | 3 | 18 | 21 |
| Upstream | 24 | 0 | 24 | 0 | 24 |

With the 24-byte request on `short-free`, the three editor outputs contain two, zero and one copies respectively. The same request on `short-alias` gives two, one and one. On five joint-first outputs, both full path spellings disappeared but both 32-byte hashes remained. Nix still returned the candidate on all five. On the same serial-first `short-free-24` file, passing a candidate set containing only the absent decoy returned the empty set.

Nix 2.36.0pre20261113_602cd88 takes the hash part of each supplied candidate and scans the file's serialized NAR. The build implementation supplies its own eligible paths. This experiment supplied the synthetic candidate `/nix/store/0123456789abcdfghijklmnpqrsvwxyz-oldlib` and an absent decoy. The read-only store database confirmed the candidate was unregistered. A separate control scanned the installed Nix executable with its actual libnixstore path as a candidate, then confirmed the registered edge from the executable’s owning store path to that library. No test ELF was installed or registered. Results apply to the individual regular files. Other files or names in a package tree can retain a reference. [Scanner](https://github.com/NixOS/nix/blob/602cd88e213913f64ce1183db959f55630db971d/src/libstore/path-references.cc#L48-L57) · [Build caller](https://github.com/NixOS/nix/blob/602cd88e213913f64ce1183db959f55630db971d/src/libstore/build/derivation-builder-impl.cc#L224)

## Reproduction

Run `sh replay.sh /path/to/Nix/git/checkout` with the recorded compiler, development headers and installed Nix paths available. The script creates a temporary directory, verifies the Nix source and installed binary hashes, compiles the small existing scanner driver against the installed Nix libraries, and extracts the fixtures. It verifies all 78 ELF digests against the parent packet, resolves static symbol 7 through its section-linked string table, calls the actual library and checks every NAR byte against an independent `nix-store --store dummy:// --dump`. The database query uses SQLite read-only mode. The script requires no daemon, package download or editor rebuild and removes its temporary files on exit. [Tool and source bindings](bindings.json) · [Verifier](verify.py)

The six originals were reconstructed from the parent packet's Git input and sparse changes. We regenerated the 72 outputs using the original Lean Main bytecode, the joint-first Flags/Main source-reverse overlay, and the pinned upstream executable. Every output matched the corresponding digest recorded before this scanner experiment. The small archive preserves those exact files for independent scanner replay. [ELF images](elf-images.tar.gz) · [Lean source and compiled bindings](elf-binding.json) · [Original command cases](../cases.json.gz)
