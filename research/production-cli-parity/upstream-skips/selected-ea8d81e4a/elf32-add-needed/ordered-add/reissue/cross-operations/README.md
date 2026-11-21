# Repeated ADD followed by REMOVE/REPLACE: two actual restart readers

Authenticated c5b native `067601fe…` admits ADD foo then ADD bar on both
checked-in compiled i386 clients. The same stock C program restarts with two
independent enumerations: its original compiled `_DYNAMIC` operand and the
current PT_DYNAMIC. Neither observation prescribes a new table layout. The four-role theorem reads initial memory. On the compiled and stripped package files, all eight observed main-image loader store locations avoid the bytes that determine both printed name lists. The active debugger value itself lies inside the table and can change. [Post-link scope and 98 guest observations](loader-writes/README.md)

On **each exact added output**, all three c5b edits publish successfully:

| Subsequent command | Requested / actual PT_DYNAMIC | Actual compiled-address reading |
| --- | --- | --- |
| remove foo | bar, libc | bar, foo, libc |
| remove bar | foo, libc | bar, foo, libc |
| replace foo → bar | bar, bar, libc | bar, foo, libc |

These six are semantic failures of the retained compiled client. They are not
loader crashes: all 24 lazy/eager × original/moved-provider executions exit 0
and print the differing lines. `ld --list` independently confirms removing foo
loads bar without foo; removing bar still loads bar transitively through foo;
replacement loads bar without foo. Loader-only success misses the discrepancy.
The client exercises libc/printf and enumerates dependencies; it does not call
new provider exports or certify general relocation/version semantics.

The full replay has 32 editor calls, 38 file observations, 35 successful
loader listings and 140 successful stock-client executions. Earlier inputs
are byte-identical after every call and all outputs are distinct. c5b SET
refuses safely on both added files (missing spare row / splits backing).
Pinned upstream is tested both from its own ADD sequence and on the **same
c5b-added files**: its own first ADD loses the compiled-address list; shared
REMOVE leaves it stale and shared REPLACE replaces its spellings with Z-fill.
Shared SET aborts without an output on the full original; the stripped variant
loads but prints Z-fill. This is a stronger real compiled-client observation,
not evidence that upstream promises or implements it.

A separately supplied VM candidate, source `9bedec62…`, repairs all six files.
Both reopened static readers and all 72 actual lazy/eager × moved/unmoved ×
none/foo/bar-withdrawal controls pass. Missing required providers return 127;
withdrawing an unneeded foo preserves the correct two printed lists. These
are emitted-byte/guest controls, **not** a newly built repaired native editor
or a generic source-success theorem. Sources/output hashes are in the manifest.

## Repeat without rebuilding an editor

`recover.py REPO DATA` extracts four tiny existing inputs and the normal
case70 readers by exact Git object and verifies input SHA-256. No compiler,
strip tool, network or new fixture is required. Supply the existing i386 qemu,
loader and libc kit (all three fingerprints are in manifest.json):

```sh
python3 recover.py /path/to/repo /tmp/cross-data
python3 replay.py --native /verified/c5b-patchelf --upstream /verified/upstream-patchelf \
  --kit /existing/i386-kit --data /tmp/cross-data --readers /tmp/cross-data --out /tmp/cross-results
# Optional independent controls on the six archived VM outputs:
mkdir /tmp/cross-artifacts
tar -xzf emitted-files.tar.gz -C /tmp/cross-artifacts
python3 repair.py --repair /tmp/cross-artifacts/repair --data /tmp/cross-data \
  --kit /existing/i386-kit --readers /tmp/cross-data --out /tmp/repair-results
python3 audit.py
```

`replay.py` uses the checked-in finite 4KiB initial-image reader. Its sole
adapter allows a table with no NEEDED and no STRTAB, as the actual C client
does. Two initial harness failures are retained: demanding STRTAB for an empty
upstream list, then treating an out-of-file static window as a complete guest
prediction. The latter is now recorded as a static-reader error, separately
from the successful actual guest's junk string. No expected list was relaxed.
The compiled originals/recipe/license are already documented in case70;
provider files are reused from `3cdde85c47`'s LLD fixture archive. No binaries
were built for this replay. `emitted-files.tar.gz` contains only the 35 observed
native/original files and six supplied repaired files, not runtime/editor kits.
