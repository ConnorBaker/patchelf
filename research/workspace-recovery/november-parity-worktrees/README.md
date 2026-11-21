# Retired November parity worktrees

Five completed session checkouts and their temporary branches were retired on November 21, 2026. Before removal, each checkout had a clean Git index and working tree, no ordinary untracked files and no worktree lock. Each nested lean4-cli repository was clean at the same pinned commit. The builds, test scratch and generated fixture were ignored. These five directories occupied 1,266,950,144 allocated bytes in total. A compact local archive of the small test residues and inventory occupies 86,016 bytes. The net reduction in these directory totals is 1,266,864,128 bytes. Concurrent work makes system-wide free-space changes unsuitable for attributing reclamation. [Per-tree inventory and test digests](inventory.json.gz)

| Former checkout | Exact commit prefix | Recovery branch or tag in the shared original Git repository |
|---|---|---|
| patchelf-gnuverdef-scrub | f185e09c6c9f | audit/lean-rebased-upstream |
| patchelf-lean-cache-integrated | f98ca24702c4 | archive/patchelf-november-cache-integrated-f98ca247 |
| patchelf-lean-cache-parity | bf40e2400550 | archive/patchelf-registered-final-20261120 |
| patchelf-lean-cli-flags | f86fe600d828 | archive/patchelf-november-cli-flags-f86fe600 |
| patchelf-lean-cli-parity | 66169244228a | archive/patchelf-tmp-clean-20261120 |

The four names beginning with `archive/` are locally advertised Git tags. Two lightweight tags preserve previously unshared tips. The other sources already belonged to advertised, retained ancestry. In a separate checkout of the original repository, fetch the needed branch or tag, verify the commit with `git merge-base --is-ancestor COMMIT REF`, then use `git show COMMIT:PATH` or `git archive COMMIT`. For example, `git fetch /home/connorbaker/Packages/patchelf tag archive/patchelf-november-cache-integrated-f98ca247` retrieves the former cache integration. Only the five temporary branch refs were released, each conditional on its observed tip.

The canonical research tree had two tracked records naming physical worktrees. The fixture command log records the original cache writer path. Its replay accepts the writer as `--lean`; rebuild from bf40e2400550 when reproducing that historical source. Its original executable digest is in the inventory. Old binaries and compilation facets were retired. The second reference is a historical teardown inventory. The pinned lean4-cli checkout at 7802da01beb530bf051ab657443f9cd9bc3e1a29 is still available under the protected May audit tree, or from the official lean4-cli repository. [Cache-consumer replay](../../denotation/cache/proposed-native-loader/replay.py)

No live process descriptor, process image, memory map or working directory pointed into the five trees at the audit. The scoped incoming-link checks covered live research scratch, protected project checkouts, the local research cache and shared-memory proof roots. The results and scope are recorded in the inventory. The master, May audit and canonical research worktrees remain registered. The operation left their contents and active proof scratch in place.
