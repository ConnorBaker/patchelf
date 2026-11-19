# Executing the proposed Nixpkgs cache consumer

On November 19, 2026, the proposed loader consumed notes written by upstream patchelf and by the production Lean cache implementation. An application called through a requester DSO into the chosen zlib. The experiment recorded the value returned by that call, the loaded provider pathname from `dlinfo(RTLD_DI_LINKMAP)`, and the actual library-open attempts. All 36 cases met the stated expectations. [Results](results.json) · [Raw loader and syscall traces](resolver-traces.tar.gz)

## What the two consumers observed

The requester had a direct DT_NEEDED for `libz.so.1`. Its RUNPATH had two directories. The first was searchable and contained no such library. The second contained the real zlib from the Nix store. Each row below ran against notes from both writers, an unmodified no-note requester, and each loader, with and without an environment override. [Source and consumer commands](fixture-commands.json) · [Executable checks](replay.py)

| Requester RUNPATH | Actual note candidate | Proposed loader with the note | Stock loader with the note, and proposed loader without it |
| --- | --- | --- | --- |
| Store directory, then zlib's absolute store library directory | Exact `=…/lib/libz.so.1` | Opened the recorded file directly. The loader emitted its exact-cache debug message. | Attempted the earlier directory before opening the provider. |
| Store directory, then zlib's store path ending in `${LIB}` | Directory hint `?…/${LIB}` | Skipped the earlier directory and found the provider after token expansion. | Attempted the earlier directory before opening the same provider. |
| Ordinary temporary directory, then zlib's absolute store library directory | Exact `=…/lib/libz.so.1` | Attempted the ordinary directory before opening the provider. The mixed RUNPATH makes the requester ineligible for this cache. | Attempted the ordinary directory before opening the same provider. |

Without the override, every call returned `1.3.2` from the recorded store provider. With the override, every call returned `fixture-override-271` from the separate fixture library carrying the same SONAME. The override preceded all requester-directory probes, including direct exact-cache opens. Both writers emitted the same expected descriptor bytes for each of the three inputs. Their complete ELF file hashes can differ. [Provider observations, descriptor bytes and hashes](results.json) · [Requester](request.c) · [Application](application.c) · [Override](override.c)

A zero count of probes in the first directory, together with the observed successful lookup, distinguishes use of the hint on this stable filesystem. The same loader on the same requester before note generation did perform the probe. This control matters because both paths return the same provider and the hint branch has no dedicated exact-file debug message. The archived strace uses `openat` and `openat2`. [Raw observations](resolver-traces.tar.gz) · [Proposed lookup phases](https://github.com/NixOS/nixpkgs/blob/77d4a63b9e7da072f348d1fdf10e76178f5e4317/pkgs/development/libraries/glibc/ldcache.patch#L182-L326)

## Which binaries ran

The private AArch64 build used the GNU glibc 2.42 tarball, the stable-branch update and all 13 common/AArch64 patches from commit `77d4a63`, including the unmodified proposed cache patch. Host GCC built the loader and its paired libc. It was run directly from its build tree. The build completed with exit zero and used no installation step. This is a reconstruction of the pinned patched sources with local configuration. The recipe names version 2.42-61. The separate stock comparator came from an existing Nix glibc 2.44-57 output, so the same-proposed-loader no-note control supplies the matched-build comparison. The proposal was still open at the recorded revision. [Build inputs](build-inputs.json) · [Compiler, revisions, build commands, hashes and proposal status](provenance.json) · [Nixpkgs recipe](https://github.com/NixOS/nixpkgs/blob/77d4a63b9e7da072f348d1fdf10e76178f5e4317/pkgs/development/libraries/glibc/common.nix#L53-L108) · [Proposal](https://github.com/NixOS/nixpkgs/pull/535735)

A second stock comparator came from an existing Nix glibc **2.42-61**, the same release as the proposal. Its derivation lists twelve patches. All twelve resident files hash-identically match the proposal’s corresponding inputs. The thirteenth proposed patch adds the note consumer. All 36 cases passed with this stock comparator and the integrated Lean producer. Compiler and configure settings can still differ between the Nix output and the private build. [Same-release inputs and results](same-release.json) · [Same-release raw observations](same-release-traces.tar.gz)

The merged production candidate at `752f40f` independently passed the same 36 cases using a pinned copy of its executable. [Integrated candidate record](integrated-replay.json) · [Outputs and raw traces](integrated-replay.tar.gz)

The upstream binary was built from the source blob at `2b4b49d`. The Lean binary came from cache implementation commit `bf40e24` on Lean 4.29.1. Both producers read the original requester and wrote to physically distinct output files. Each fixture records the source digest, and the runner checks it again after each write. Runtime processes received exactly `LC_ALL`, `LD_DEBUG` and `LD_LIBRARY_PATH`. Each loader used its matching libc directory and `--inhibit-cache` for the global ld.so cache. No provider was installed or changed in the host Nix store. [Inputs and requester hashes](results.json) · [Provenance and rejected preflight attempts](provenance.json)

## Consequence for the denotation

For these requests, equality of the selected provider and its externally observed result coexists with a difference in the sequence of filesystem probes. The mixed RUNPATH shows why a cache descriptor alone cannot denote a provider. Selection depends on the requesting object, the loader's policy, token expansion, the environment and the available files. A cache model that observes resolution results can admit these shortcuts. A client that observes access attempts can distinguish them. The cases cover direct DT_NEEDED search in ordinary, non-secure processes on a stationary filesystem. Secure execution, auditing, namespaces, changing files and full loader adequacy remain open. [Prior producer/model boundary](../CLAIM-RECONCILIATION.md) · [Model](../README.md) · [Measured distinctions](results.json)

## Replaying

`build_consumer.py --work SCRATCH --jobs N` downloads and verifies the pinned sources, applies the recorded patches, builds in a fresh directory, and prints the loader and matching library directory. Run with Python 3 on Linux AArch64 with the glibc build prerequisites. The native test also uses a C compiler, strace, an existing Nix-store zlib with a known version, an earlier readable store directory lacking that SONAME, and the two patchelf executables. The stock and proposed loaders must both expand `${LIB}` to `lib` for this fixture. [Build driver](build_consumer.py) · [Dependency hashes](build-inputs.json)

```sh
python3 replay.py --work "$scratch" \
  --upstream "$upstream_patchelf" --lean "$lean_patchelf" \
  --patched-loader "$proposal_build/elf/ld.so" --patched-lib-dir "$proposal_build" \
  --stock-loader "$stock_lib/ld-linux-aarch64.so.1" --stock-lib-dir "$stock_lib" \
  --zlib-dir "$zlib/lib" --expected-version 1.3.2 --earlier-lib-dir "$xz/lib"
```

A fresh extraction verified all 72 archived trace hashes and then repeated all 36 native cases with newly compiled requesters. [Clean replay](clean-replay.json)

The runner creates a new output directory and fails on an unexpected provider, value, directory probe, exact-cache debug event or descriptor. The historical report retains the particular paths used on the test machine. The build and test commands take all fixture locations from the arguments. [Replay driver](replay.py) · [Recorded commands](results.json)
