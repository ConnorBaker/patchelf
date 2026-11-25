# From the GNU file readers to the resolved call

The two edit equations in this test use fresh ELF readings on both sides. The selected editor changes `libold.so` to `libanswer.so` in one invocation. In a second invocation on the same original it also sets RUNPATH to `$ORIGIN/lib`. GNU readelf independently reopens all three files. In Lean both edited package readings equal the interpretation of the requested rename and optional RUNPATH change on the original. The two executable equality checks compare the full direct NEEDED list, ordered strong version requirements, search path and watched import. [Editor invocations](native.py) · [File reader](metadata.py) · [Lean comparison and executable replay](compare.py)

The reader elects `answer` by the PLT relocation's symbol index. It follows that DYNSYM entry's GNU version index to its owner filename and required version. Separately it reads DT_NEEDED and DT_RUNPATH. On each candidate provider it reads the SONAME, version definitions and the visible strong versioned functions with their symbol values. The directory input uses actual files under the requesting DSO's expanded `$ORIGIN`. The resident name comes from the earlier object's SONAME, and the global lookup scope depends on how the process loaded it. These inputs are available before the independent process trace and GOT read. The experiment supplies a restricted search context for the private symbol. It omits transitive scope reconstruction, system cache and hardware-capability search. [File and directory inputs for every case](agreement.json)

| Native context | Dependency used for the version check | Defining object | Call |
| --- | --- | --- | --- |
| Original, clean process | Original `libold.so` | Original | 17 |
| Renamed, or renamed and repathed | Moved `libanswer.so` for that path | Moved provider | 53 |
| No provider in the new location | Missing | — | Fails at object load |
| Earlier local with matching SONAME and version | Earlier object | Earlier object | 79 |
| Earlier local with matching SONAME and wrong version | Earlier object | — | Fails at version check |
| Earlier local advertises API_1 on a different symbol | Earlier object | — | Fails at symbol binding |
| Earlier local with a different SONAME | Moved provider | Moved provider | 53 |
| Earlier global or startup LD_PRELOAD with a different SONAME | Moved provider | Earlier object | 79 |
| Original with the same earlier global | Original provider | Earlier object | 79 |

Glibc's independent version-check and binding traces identify the two objects. For a failed interpretation Lean returns the failure class. The owner in a failing table row comes from the glibc trace. On each success the relocated GOT slot resolves to the predicted provider-relative symbol value, and the program calls that function. The moved provider and interposer both place their function at offset 704. Comparing just the offset would incorrectly equate returns 53 and 79. The original function has offset 696. The original and edited clients under the same earlier global retain the defining object, offset and return despite changing the object checked for the version. Four exported fixture bytes also retain their original values on successful runs. [Native comparisons and traces](native.json) · [File and loader observations](agreement.json)

`python3 -B compare.py` regenerates the files, checks the package module with the pinned Lean compiler and fresh kernel checker, runs the Lean interpretation and exercises the native package. Set `LEAN_SDK_BIN` to the pinned SDK's bin directory on another installation. The adapter covers this GNU ELF64 AArch64 fixture with one NEEDED, a versioned strong function import, valid linked file tables and an explicit direct-object lookup scope. A client with several PLT slots can select a watched symbol via `metadata.client(file, watched="api")`; independent version indices and the ordered strong requirement roster are retained. Source and fixture digests are part of the receipt. [Evidence adapter](compare.py) · [Executable package semantics](../PackageBinding.lean)
