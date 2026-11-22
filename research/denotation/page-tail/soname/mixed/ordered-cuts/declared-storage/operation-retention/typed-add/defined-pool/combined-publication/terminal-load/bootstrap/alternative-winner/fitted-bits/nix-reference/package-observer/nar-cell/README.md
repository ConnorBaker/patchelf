# A one-byte ELF change in a registered package archive

The same file-local byte choice has different feasible sets on four package trees. The candidate is the installed libseccomp store path. The variable byte is at file offset 456 in `lib.so`; bit 3 must remain clear. Its current value is 80. The native export and the 31 following bytes are the previously checked package readings. Each pair of registered outputs shares a byte-identical NAR and differs in the target’s eligibility. [Original packages and glibc runs](../results.json) · [Eight complete archive results](results.json)

| Other package contents | ELF byte’s NAR offset | Ineligible target | Eligible target |
|---|---:|---|---|
| None | 720 | Retain 80, 128 choices | Select 0, 127 choices |
| Empty file named with the key | 720 | Retain 80, 128 choices | No solution |
| Symlink whose target is the key | 720 | Retain 80, 128 choices | No solution |
| Two names containing the two halves | 912 | Retain 80, 128 choices | Select 0, 127 choices |

The solver’s input is the actual `nix-store --dump` archive. The replay queries the original derivation’s requisites and the output’s registered references first. An ineligible target permits the original byte without scanning the archive. For an eligible target the runner invokes the pinned `FileByte.solve` unchanged. In the name and symlink cases a contiguous hit outside the editable member starts at archive offsets 66,608 and 66,704 respectively. Every one of the 256 byte assignments leaves that hit unchanged. The two halves in separate names never form such a window. [Dispatch and complete feasibility law](NarCell.lean) · [Original one-byte solver](../one-byte/FileByte.lean)

For a fixed serialization `(pre ++ elf) ++ post`, `NarCell.embed` proves that setting byte `pre.size + i` equals embedding the ELF with byte `i` set to the same value. Its proof specializes Lean core’s `Array.set_append_left` and `Array.set_append_right`. `NarCell.feasible` uses the existing solver’s completeness to characterize a masked assignment to the embedded ELF, conditional on the target being eligible. It covers all byte values for this one position. The proof assumes that decomposition. It makes no claim about a size-changing edit, altered entry names or modes, or arbitrary NAR serialization.

For each registered output the replay locates the unique entire 66,256-byte member inside the authenticated dump and checks its serialized length field. It copies the complete directory, preserving symlinks and executability, substitutes 115 at the ELF cell, dumps that tree with Nix, and compares **every byte** with both projected updates. Restoring 115 creates the original contiguous key inside the ELF. Where the solver permits an assignment the harness also redumps its actual choice. These fresh dumps verify the embedding on all four tree shapes. Results for changed trees are computed archive observations; the daemon reference query in this experiment is for the eight original registered outputs. [Replay](replay.py)

The new research leaf is 30 Lean lines plus a 10-line command driver. It imports the existing 84-line solver directly. No ELF writer, NAR writer, native library build or product change is involved. With the eight store outputs from the parent replay present, run `python3 -B replay.py /path/to/lean-4.29.1/bin --verify results.json`. The runner authenticates the solver source at `aabfd3efb`, strictly compiles it and the two new leaves, and freshly kernel-checks the composition theorem.
