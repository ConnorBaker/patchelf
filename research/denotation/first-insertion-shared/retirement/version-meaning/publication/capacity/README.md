# How much new path text fits in the original file?

The corrected callback writer stores the version records, the previous dynamic strings, the requested pathname including its terminating zero, and one eight-byte callback cell before the original finalization array. It rounds the reservation up to a whole word. For any original byte buffers, the reservation fits exactly when their combined length, including the new text, terminator and callback word, is at most the capacity rounded down to a multiple of eight. Lean proves this directly from the actual byte-array size expression with core arithmetic. The writer also has permission, mapping, subscriber and directory checks. [Quantified Lean equation](Capacity.lean) · [Writer](../../../../../first-runpath/joint/FirstRunpath.lean)

| Runnable AArch64 LLD original | Available bytes before crossing an admitted page | Version bytes | Dynamic strings | Longest pathname allowed by this bound |
| --- | ---: | ---: | ---: | ---: |
| Upstream versioned executable | 2,352 | 56 | 189 | 2,098 |
| Same executable after renaming its export | 2,352 | 56 | 210 | 2,077 |
| Two linker-defined versions, export under either version | 2,352 | 84 | 199 | 2,060 |

On all four files the historical callback CLI, both RUNPATH-only current-base variants and the tagged preview accepted the computed boundary and refused the next byte. This held for ASCII and UTF-8 paths starting with `$ORIGIN/`. A 1,053-character multibyte spelling used 2,098 bytes. Each success printed the original empty path on request and made the full path readable on the emitted file. Each refusal kept the input byte-for-byte. After every invocation the process still found its expected version, returned 42, and the four native name/version lookups agreed with the original. [Original geometry, hashes and outputs](cases.json.gz) · [Reproducer](check.py)

Use `python3 -B check.py /path/to/historical-editor /path/to/current-callback-editor /path/to/current-factored-editor /path/to/patchelf-lld-preview` on the pinned AArch64 environment. The runner rebuilds the upstream fixture and the two version-script controls, and creates the renamed source through a real patchelf command. [Historical and current binaries](../../replacement/additive/README.md)
