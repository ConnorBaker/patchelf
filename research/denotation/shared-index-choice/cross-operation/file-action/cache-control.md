# Cache removal can renumber an enrolled object’s two section indices

The archived native editor at product `87ba100f8` succeeded on the relocatable GNU AArch64 `watch` package in both directory orders below. An enrollment that follows the original named object can survive a change of both its symbol-table index and its defining-section index. The byte of one specific original object survives this command as well. The other object shows why enrollment and byte retention need separate checks. [Original package and requests](../README.md) · [Reproducible control and full SHA-256 digests](cache-control.py)

The first command was `--build-resolution-cache --output cached watch`. It appended a real `.note.nixos.ldcache` at section 28. The second command used both clauses `--replace-needed libboth.so libboth.so:x --replace-needed libother.so libother.so:x`, for the runtime and linked spellings respectively. It removed the cache. As a control, a second input to this same replacement exchanged the generated note’s directory entry with `.note.ABI-tag` at section 2. The control transported symbol section indices referring to either note, verified there were no other links to transport on this file, and left both note payloads in place.

| Reopened file | Cache section | Symbol table | Defining section | Byte of symbol 47 | Byte of symbol 50 |
|---|---:|---:|---:|---:|---:|
| Original | absent | 25 | 20 | 200 | 200 |
| Native cache creation | 28 | 25 | 20 | 200 | 200 |
| Native replacement after normal creation | absent | 25 | 20 | 200 | 224 |
| Same native cache, permuted directory | 2 | 25 | 20 | 200 | 200 |
| Native replacement after permutation | absent | **24** | **19** | **200** | **224** |

In every file `.symtab` row 47 names the one-byte local object `__do_global_dtors_aux_fini_array_entry`. Its `st_shndx` selects `.dynamic`, its address is 130720 and its backing file offset is 65184. Row 50 names `__frame_dummy_init_array_entry` at address 130512, file offset 64976. Following the original outer ordinal 25 after deletion would select `.strtab`. All five reopened executables ran through the pinned package’s loader invocation and selected the installed test provider, returning 11. That guest does not read either local object. Their bytes above were measured separately through the reopened symbol and section declarations.

The ordinary unregistered replacement changes the NEEDED index overlaid by row 50. A contract retaining that object’s original value would reject these two published outputs. Table and section renumbering is independently witnessed by row 47, whose requested retention succeeds. This finite result supports accounting for the deleted original section in enrollments; it gives no general transport proof for arbitrary table reordering or duplicate object names.

Replay on the research host with `python3 -B cache-control.py`. The script verifies the native binary and every complete ELF digest, regenerates its package using the prior fixture, runs all three real native commands, and removes its temporary files.
