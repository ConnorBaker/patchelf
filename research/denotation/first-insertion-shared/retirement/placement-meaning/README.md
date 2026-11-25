# Which addresses must an ELF placement preserve?

The current local preview is `lean-patchelf-placement-preview` at `dae6aaf26`, native `ed7b3c07`. Its first RUNPATH and forced RPATH constructor preserves original declared virtual-address readings while placing movable names and version records independently of anchored finalizer cells. The complete editor, registered proofs and adapters total 8,455 lines. [Release and public source law](release/README.md) · [Package and upstream results](release/qualification/README.md)

The preview at `84afd1654` can change a declared object's value. A fixed-base LLD program defines a one-byte object in the program header of the LOAD containing DYNAMIC. Its ordinary first search-path edit preserves the versioned function returning 42. A second value printed by the program changes.

| Object address | Reading | Before | After |
| --- | --- | ---: | ---: |
| `0x200128` | Low byte of LOAD file offset | 208 | 0 |
| `0x200140` | Low byte of LOAD file size | 200 | 152 |
| `0x20012f` | High byte in the same offset field | 0 | 0 |
| `0x220128` | The first byte through another mapped page | 208 | 208 |

Originally the first and last addresses selected file offset 296. The last reads the separately copied header after the edit. Requiring equal values at every original file offset would veto that working package. The owner moved from file offset `0x9d0`, VA `0x2209d0`, to file offset `0x10800`, VA `0x220800`. Its file size grew from `0x1c8` to `0x398`. The previous file law establishes a named path, a versioned export and specified loader reads. An independent header object needs an additional retention law. [Executable original and first SETs](header-reader/README.md)

The interpreter, string-pool, resolution-note and DYNAMIC writers already call the same `Dynamic.freshPlace`. It elects an address for a new payload and a readable program table. The LLD construction also keeps the addresses of the original cells in the enlarged finalization array. One program finds its own function in that array and compares the cell address with its linked symbol. Moving every cell to a new LOAD gave the right function but made the program exit 71. Another real program accepts two distinct file origins for its active program headers. [Alternative file origins, BSS and private providers](observers/README.md) · [Library comparison](reuse/README.md) · [Earlier file law](../version-meaning/publication/page-domain/README.md)
