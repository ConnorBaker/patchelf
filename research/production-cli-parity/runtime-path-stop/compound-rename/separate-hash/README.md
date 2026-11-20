# What a rename must preserve through GNU hash lookup

On four native AArch64 shared libraries, the eff4ee60 public command removes RUNPATH and renames the linked symbol to `changed`. The separately loaded symbol still spells its original name. All four commands return success and all four original exports disappear from glibc lookup. Each original function returned 42. The cases vary GNU versus dual hashing and a whole-path versus suffix export. The earlier single-bucket SysV controls retained their functions. [Original generator and callable client](../callable/README.md) · [Emitted files and eight-way comparisons](results.json).

The GNU reader consults two bloom bits, the selected bucket, the chain word with its low bit masked, and then the actual symbol. We replaced the edited bloom, bucket array and chain independently with their source values. Of the eight combinations on each of the four files, only restoring all three recovers the loaded function. This necessary condition concerns those 32 choices. Different table encodings can implement the same lookup. [glibc reader](https://codebrowser.dev/glibc/glibc/elf/dl-lookup.c.html#419) · [Replay](replay.py).

A concrete realization places the source's 36-byte GNU table in newly declared, aligned RX backing, directs the runtime GNU tag there, and keeps the rebuilt linked table at its existing address. The file length stays fixed. All four emitted files have an absent RUNPATH and preserve the loaded function returning 42. To check the linked interpretation independently, a fresh process opens a derivative in which the dynamic pointers elect the linked symbol table, string pool and hash. Only the renamed function resolves there and it returns 42. Thus a single output represents the two lookup roles, even with distinct name hashes. Current production does not select this policy. [Exact bytes and checks](replay.py).

## When one table suffices

The collision controls start with two different symbol tables that already **both resolve** using the same source hash table. The loaded name is `path`, the linked name is `pbSh`, and their GNU hash values are equal. Glibc dispatched each call to the function returning 42 when its own table was elected. These sources rule out an explanation based solely on a stale linked hash in the input. [Generator and both role elections](collisions.py).

| Rename of linked `pbSh` | Observed outcome with GNU and dual-hash inputs |
| --- | --- |
| `pauG`, same GNU hash | Ordinary output satisfies both roles. |
| `pati`, differs from the loaded hash in bit zero only | Ordinary output loses loaded `path`. A shared one-bucket, one-chain realization restores both lookups. A shared two-bucket variant also passes the native queries. |
| `changed`, differs above bit zero | Ordinary output retains linked lookup and loses loaded `path`. A single terminal chain word for this sole ordinal cannot match both hashes. |

The last statement follows from the actual masked chain comparison. Adding another ordinal or choosing independent tables changes that premise. The one-bucket realization also changes section size and uses an all-ones bloom. Byte equality of hash tables and full-hash equality are both stronger than the observed lookup equations. These tests used Linux AArch64, 4 KiB pages and glibc 2.39. They exercise ordinary unversioned global functions. Multi-object search, version precedence and arbitrary inputs require their own observations and proof. [Collision outcomes](collisions.json) · [Previously formalized one-bucket construction](../../../../denotation/name-only/NameOnlyGNULookup.lean).

Run `python3 collisions.py EDITOR EMPTY_DIRECTORY` on native AArch64, passing an absolute path to the eff4ee60 editor. To repeat the four separated placements, generate the sources with the linked callable replay, then run `python3 replay.py EDITOR SOURCE_DIRECTORY EMPTY_DIRECTORY`.
