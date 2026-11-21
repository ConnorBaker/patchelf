# Genuine upstream cache construction versus cursor enrollment

A bounded test on the two genuine compiled i386 c5b `foo → bar` outputs,
recovered byte-for-byte from `2dcaf38d2`; no synthetic NOTE or header edits.
Upstream binary SHA-256 is `48efde6a…`, source `2b4b49d3`.

| Source | Command before `--output DEST SOURCE` | Status / outcome |
| --- | --- | --- |
| full | `--build-resolution-cache` | 0; exact byte identity, warning: no run path; no cache |
| stripped | same | 0; exact byte identity, same warning; no cache |
| full | `--set-rpath '$ORIGIN' --build-resolution-cache` | SIGABRT; existing sentinel/mode preserved |
| stripped | same | 0; genuine named and runtime-visible cache; cursor enrollment lost |

The builder requires a nonempty path (actual C++ lines2416–2419). `$ORIGIN`
is its supported search-hint mode, so no invented providers are needed. The
stripped result is SHA-256
`f48fc746a718e132fadbd5f7ae61e1a52f065a9c4957d7bec825cf44aef7a6c8`.
Its genuine `.note.nixos.ldcache` is SHT_NOTE/SHF_ALLOC, file12288, length80,
VA285224960, owner `NixOS\0`, type0x63a86cb6, descriptor58 bytes. It contains
bar/libc/foo keys and `?$ORIGIN` hints. Actual `runtimeCacheNotes` returns1;
actual `StoredNeeded.noRuntimeCache` refuses the named cache.

The unmodified inputs enroll original cursor VA134227376 (0x080025b0),
length2448/full and1796/stripped. Their fixed, linked and both loaded readings
all report `[bar,foo,libc]`. Build-only preserves all these facts exactly.
The cache-bearing result has `dependencyCursor = none`: its DYNAMIC moved to
file5032/VA134214568 in a new RW LOAD beginning at the same position, while
original RW/RELRO begins at file9648/VA134227376. It no longer has the enrolled
prefix-then-DYNAMIC relationship. Reading the original cursor yields Z-junk;
linked and both loaded readings still report `[bar,foo,libc]`. Full coordinate
rows and hashes are in geometry.json and the actual interpreter log.

Consequently this real upstream output is **not** an enrolled deployed-cache
witness for the direct candidate. Its owner confirms the same dependencyCursor
routes this file through legacy behavior. The independent synthetic marked
section boundary remains separate. This does not prove that every cached
layout must lose the cursor, or that another supported realization is impossible.
No loader execution or cache-consumption claim is made here.

Replay using existing authenticated tools, without building an editor:

```sh
python3 replay.py --repo /path/to/repo --upstream /verified/reference-patchelf \
 --out /tmp/cache-trial --lean /existing/lean-4.29.1/bin/lean --imports /coherent/a75/prefix
```

Lean/import arguments are optional for the four native commands. Actual reader
execution used the source-bound a75 prefix documented by `1100c67a7`; the
corrected driver selects each corresponding original explicitly by `-stripped`.
The initial overbroad source selector (`contains 's'`, also matching `inputs`)
is retained as a failed harness record and gives no additional acceptance credit.
The final corrected interpreter run succeeded. Sources were unchanged in all
four commands. Only the 2KB compressed genuine emitted cache is archived anew;
all source/reader inputs already exist in Git. No native editor rebuild.
