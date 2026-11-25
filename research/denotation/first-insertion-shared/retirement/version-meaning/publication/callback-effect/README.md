# Which target runs last?

GNU libc reads the finalizer array base and count at entry, invokes its cells in reverse order, then looks up the legacy entry and invokes it if present. It adds the object's load bias to the legacy operand and calls each array word as a function pointer. The address of the legacy operand and the address of a prepended array cell can therefore differ even if both processes eventually call the same function. [GNU libc 2.39 implementation](https://github.com/bminor/glibc/blob/glibc-2.39/elf/dl-call_fini.c#L31-L50)

The earlier four-line `Finalizers.prepend` uses monad laws to show that prepending an effectful cell schedules it after the other cells. Both sides use the same action to read its target. `CallbackEffect.lateCall` compares two independent processes. Give it a relation on their states, related initial states, and a pair of potentially different read-and-call actions for each earlier cell. Whenever the two earlier actions start in related states they must end in related states. In those related states the original legacy lookup, including its load bias and possible absence, must select the target that the other process reads through its captured array base. These conditions imply that both select the same last function. The public theorem concerns the target. It gives no equality of arbitrary effects performed by that function or earlier functions. [Existing order law](../../../../../first-runpath/finalizers/Finalizers.lean) · [New theorem](CallbackEffect.lean)

The proof uses Lean 4.36.0-rc2's `StateM` to execute each side in its own state. Its only pairing operation runs two effects independently. The induction on cells uses the existing order law and the library's `Std.WP.Triple.le_wp` to compose per-callback preservation. Pairing matters because an old address can designate different bytes in the edited executable. The supplied relation can let both target words change together. It need only hold on return from each earlier read-and-call. Divergence, process termination and asynchronous changes need a different effect model or additional assumptions. [StateT weakest precondition](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/lean/Std/WP/Monad/Instances.lean#L128-L153) · [Triple](https://github.com/leanprover/lean4/blob/b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a/src/lean/Std/WP/Triple/Basic.lean#L32-L42)

## Fixed-base AArch64 executable

The original and corrected files have one common earlier array cell at `0x220930` with value `0x210820` (`__do_global_dtors_aux`). Their independently elected last words both contain `0x2108b0` (`_fini`). The original word is the dynamic entry's operand at `0x220a78`. The corrected file drops the legacy tag and prepends a cell at `0x220928`. The comparison follows the elected PT_DYNAMIC through its LOAD in each file. On the corrected file a read at the original raw file offset would still find an obsolete FINI entry. [Package and public command](../../same-file.py) · [Source and emitted file observations](native.json)

On glibc 2.39, GDB stopped first in `__do_global_dtors_aux`, then in `_fini` on both files. At these two stops each elected word still contained `0x2108b0`, while the one-byte `completed.0` at `0x230b40` changed from 0 to 1. Both processes printed 42 and exited normally. In the disassembly, the earlier function writes this flag on its clear path. Its call to `deregister_tm_clones` compares two copies of `0x230b08` and returns on equality. The state projection in Lean models a write to the flag and permits arbitrary callback effects if a different earlier target is selected. The file-specific theorem requires the earlier cell and the last words to have the stated relationship at shutdown. Applying it to other runs still requires that glibc elect the same legacy entry, capture the same array, and that execution through the earlier callback preserve the relationship. The native sample establishes which calls actually ran in the observed processes. [File reader and GDB assertions](check.py) · [State projection and counterexamples](PackageEffect.lean)

Remove per-callback preservation and equal initial words cease to suffice. In the executable Lean control the same earlier action on both sides stores `0x210860` at `0x220928`. The original still selects `0x2108b0`. The replacement selects `0x210860`. This is a state-model control with writable words. A second control changes the two enrolled words at their respective addresses, and both sides select the changed target. [Both reductions](PackageEffect.lean)

## Which size controls shutdown?

Two single-byte edits to the corrected file separate the named array from the loader's array. Reducing only `DT_FINI_ARRAYSZ` from 16 to 8 at file offset `0x10a58` keeps the named section at 16 bytes and both physical words intact. GDB observed only `_fini` and the completion flag was still 0. Conversely, reducing only `.fini_array.sh_size` to 8 at `0x1960` leaves the dynamic size at 16. Both functions ran and the flag reached 1. Both versioned executables printed 42 and exited normally. The retained section's address, size and bytes therefore cannot establish which earlier callbacks the glibc loop enrolls. That requires reading its dynamic array pointer and size. These controls vary only size on this fixed-base ELF. [Exact bytes and process observations](native.json) · [GDB checks and file selectors](check.py)

## Replay and cost

From this directory, use `python3 -B check.py ORIGINAL EMITTED` with the two pinned files or omit the arguments to reconstruct the original and ordinary candidate edit. Both invocations reproduced the identical JSON record, including a fresh build of the ordinary candidate. The native check requires a native AArch64 glibc host, GDB and permission to trace a child. With Lean 4.36.0-rc2 on PATH, compile and kernel-check the three modules in a disposable directory.

```sh
(
  set -eu
  d=$(mktemp -d)
  trap 'rm -rf "$d"' EXIT
  cp ../../../../../first-runpath/finalizers/Finalizers.lean CallbackEffect.lean PackageEffect.lean "$d"
  cd "$d"
  export LEAN_PATH="$d"
  for module in Finalizers CallbackEffect PackageEffect; do
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
  leanchecker --fresh PackageEffect
)
```

The generic law and paired-state interpretation add 33 lines and 1,658 bytes. The file-specific state projection and two controls add 55 lines and 2,561 bytes. The earlier file contributes 42 existing lines including its separate initializer result. The 109-line, 5,185-byte Python replay is additional evidence code. The research proof adds 88 Lean lines. The ordinary editor gains zero lines or command coverage from this experiment. A fresh kernel check of `PackageEffect` succeeded. The new theorems report `propext`, `Classical.choice` and `Quot.sound` as axioms. [Generic proof](CallbackEffect.lean) · [Package proof](PackageEffect.lean) · [Native replay and digests](native.json)
