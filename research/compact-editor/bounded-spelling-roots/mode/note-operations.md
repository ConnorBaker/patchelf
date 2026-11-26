# Which other commands change this mapped note?

On both existing inputs from `mapped-note.py`, the ordinary selected command succeeded on the following four edits. A fresh named and runtime cache inspection stayed empty in all eight files. An independent read of the program-note fields recovered the original type, owner and descriptor. [Cross-operation replay](note_operations.py) · [Source pair and independent reader](mapped-note.py)

| Arguments | SONAME after | Search path after | NEEDED and GNU version owner after |
| --- | --- | --- | --- |
| `--set-soname NixOS` | NixOS | NopeX | libdep.so |
| `--replace-needed libdep.so NixOS` | libcombined.so | NopeX | NixOS |
| `--add-rpath NixOS` | libcombined.so | NopeX:NixOS | libdep.so |
| `--force-rpath --add-rpath NixOS` | libcombined.so | NopeX:NixOS | libdep.so |

The original alias on the mapped input belongs to the search-path spelling. Even though the new dependency has the same requested name as the SONAME, these requests select different original storage. At original file offset 70105, the dependency rename changes the first six bytes of `libdep.so\0` to `NixOS\0`. The separate spelling at 833 and the mapped owner at 70396 remain intact. The replay also checks that both original files take the original-unmarked route and that the native rename output equals the first successful `Replacement.edit?` result. This establishes retention for these particular files. The second pair makes the dependency and note readers select the same original spelling. [Replacement selection](../../../../theory/ElfTheory/CachedReplacement.lean) · [In-place and growth priority](../../../../theory/ElfTheory/TableReplacement.lean)

## Make the version owner, dependency and note share the original spelling

The second pair sets both NEEDED and GNU verneed's `vn_file` to the original spelling `NopeX`. Both libraries use real versioned providers from their relative search directory. Only one PT_NOTE observes those spelling bytes. On each original a fresh process calls the provider and returns 65. On every edited file below it calls the requested provider and returns 113, and `readelf -V` reports the requested version owner. The foreign note distinguishes the three editors. Its reader follows the program header and the declared owner length. [Source generator and reader](mapped-note.py) · [Process and public command](note_operations.py)

| Executable SHA-256 prefix | Declared owner after replacing NopeX with NixOS on the shared input | Cache interpretation |
| --- | --- | --- |
| `5c3fbedff682` | Five bytes spelling NixOS followed by NUL | A new runtime cache appears |
| `aed2f3d5309f` | Six bytes spelling NNixOS | Still absent |
| `14d4fbb1f338` | Five bytes spelling NopeX followed by its original NUL | Still absent |

On the control, the note belongs to GNU and keeps its value on all three editors. The selected product interprets ordered note sections and program notes as opaque payloads alongside the Nix cache reading. A program note has a file payload and one optional mapped payload for each modeled page size. The observation includes padding. Section ordinals, physical origins and program virtual addresses can change while these values remain equal. Where either directory cannot be decoded, the carrier result records failure for the whole query. [Consumer and original storage](../../../../editor/Editor/ResolutionView.lean)

The earlier dependency choice still wins if its published file preserves these readings. Otherwise the original carrier areas constrain the existing spelling assignment. The selected file is read again under its own headers. The source theorem derives a successful ordered substitution and subscriber retention when the fixed pool admits a compatible assignment and all bytes the original note query uses are outside its writable set. That sufficient condition rejects the shared input above even though the public editor succeeds there. The positive source certificate uses an independently linked library. Search completeness for all note-preserving assignments remains open. [Source theorem and alternatives](../../../../theory/ElfTheory/CachedReplacement.lean) · [Computing the certificate](../../../../theory/tests/CachedReplacementSource.lean)

Run `python3 -B research/compact-editor/bounded-spelling-roots/mode/note_operations.py` from the repository root with the pinned SDK on PATH. The optional `--theory FILE` selects an archived native. Use `--expect-prior-note` for the first row and `--expect-cache-only` for the second. The generated packages and probes use a temporary directory.
