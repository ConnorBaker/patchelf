# Conda relocation with a GNU symbol version

The selected Lean command and pinned C++ master produced the same two ELF files when conda-build packaged a GNU executable and its private versioned library. In a new process started from `/`, the moved executable called `package_answer@CONDAANSWER_1` and returned 73. It also resolved that exact version with `dlvsym` and printed the canonical path of its moved provider. The build tree and original installation path were already gone. [Process observations and editor input/output digests](result.json.gz) · [Recipe](build.sh)

| Test on each package | Process exit | Provider observation |
| --- | ---: | --- |
| Offline install into first prefix | 73 | First prefix’s private library |
| Rename entire installed prefix | 73 | Moved prefix’s private library |
| Withdraw library from moved prefix | 127 | Loader reported missing `libcondaanswer.so.1` |
| Restore library to moved prefix | 73 | Moved prefix’s private library |
| Delete moved prefix, install original archive into second prefix | 73 | Second prefix’s private library |

The driver invoked the existing public `conda_build.api.build` recipe path using the default Linux patcher. The trace confirmed four calls per editor. Conda-build queried both inputs, then invoked `--force-rpath --set-rpath` on the executable with `$ORIGIN/../lib` and on the library with `$ORIGIN/.`. GNU readelf confirmed DT_RPATH and the version requirement, and the archive’s per-file hashes matched the installed contents. Neither file required Conda prefix substitution. Both editors saw identical pre-edit file digests at the same build prefix. The receipt keeps separate hashes for the two generated `.conda` containers. [Replay](replay.py) · [Upstream patcher selection](https://github.com/conda/conda-build/blob/539da408859aa0968fc3d75856782301db5b1fb7/conda_build/post.py#L590-L671)

The measurement used the cached Python wheels for conda 26.10.0, conda-build 26.9.1.dev38, conda-index 0.13.0, conda-package-handling 2.6.0 and LIEF 1.0.0. The four measured conda-build module hashes agree with the earlier release. The private environment used the classic solver and the recipe had no package dependencies. Micromamba 2.8.0 installed both products offline. The Lean identity comes from the independent `5738d9a6c` cold receipt. The C++ input is the three recorded files at `2b4b49d36`, compiled using the command in the receipt. This pass exercises the default Linux patcher. The earlier five-configuration comparison retains its original release attribution. [Earlier Conda configurations](../../strip-70333467d/ecosystem.json.gz)
