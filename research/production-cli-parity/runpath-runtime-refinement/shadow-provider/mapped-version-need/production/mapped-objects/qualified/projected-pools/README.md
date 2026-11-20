# Replacing a spelling in independently elected string pools

On each of the four sized-object inputs, changing the original spelling changes
both string pools. The previous whole-pool retention premise fails. For every
in-bounds source span, `poolCells_emitted` computes its new bytes from the
original span and the requested assignments. It proves that the result equals
the slice read from the actual `StoredNeeded.emit` file. The equation covers
partial overlap at either endpoint, equal bytes, and the first assignment
selected by the production writer. [Source and proof](ProjectedSpellingPool.lean).

The actual role reader now distinguishes its original and projected pool
bytes. The linked section and both runtime program roles select their own
pools, then use the ordinary name, symbol and GNU requirement readers.
`qualifySpelling` derives the actual spelling constructor's success, exact
requested bytes, reopened mapped requirement check and relocation retention
from source values and licences. Its role comparison consumes the projected
record produced from these local source resources. All four normal one-key
command outputs match its emitter byte-for-byte. An independent two-live-object
input fails the licence. [Source qualifier](SourceSpellingRole.lean) ·
[Changed mapped reader](NeededRoleSource.patch) · [Linked reader](NeededRoleChange.patch) ·
[Results and source hashes](results.json).

The single-key source proof does not yet cover the separate nominal
`StoredNeeded.interpret`, earlier candidate selection, cache policy or file
publication. The old two-key proof caller still compiles. The new mapped-role
qualifier imports 79 modules / 20,912 lines. Importing the pool projection
into the previous two-key public caller adds 67 physical lines, for 140
modules / 28,345 lines, including 25,132 production lines. Production
source is unchanged. [Enclosing source proof and native controls](../README.md).

To replay, run `python3 replay.py --help`. Use the enclosing packet's fresh
`build` directory as the parent, the pinned Lean SDK binary directory,
the built production Cli dependency directory, the four fixtures and a
fresh output path. The replay source-rebinds the affected reader and
publication modules before running the single-key qualifier.

The [single-key ordinary operation](one-key/README.md) now derives success of the actual priority choice and independently reopens the returned object values on the four retained-word sources.
