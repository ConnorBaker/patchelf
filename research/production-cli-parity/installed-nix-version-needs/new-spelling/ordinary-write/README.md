# Ordinary publication of a fitting Nix path

These proofs follow the ordinary AArch64 ELF64 little-endian command in production commit `9e5495de`. A single genuine RUNPATH is replaced by new text that fits its original dynamic string slot. The native comparator uses the installed Nix executable and libnixstore. The two elected file spans are [195403,196161) and [404880,405469), including the old terminators.

`FittingCommand.preferred` consumes the actual ordinary edit and the registered path check at the early branch of `flagFile`. `FittingCommand.publish` consumes the actual fresh path, version, mapped-object, relocation and OS-payload reads and derives the destination write and any subsequent chmod and warning actions. The lifted `run_single` theorem follows the actual parsed command through debug configuration, its singleton file loop, return status and exception handling. Filesystem reads of other contents continue through the original file handler.

## Publication effects

The executable SHA-256 in permissions.json is the independently frozen normal product. Under umask 022, a new destination received the complete edited bytes and mode 0755. An existing file kept mode 0640 and received identical bytes, even with a failing chmod first on PATH. When chmod failed for a new file, the command returned 1 after writing the complete edited bytes, leaving mode 0644. An absent parent directory made the initial write fail and left the destination absent. Each run used a separate destination and verified the original source hash.

Run `python3 permissions.py BINARY INPUT REQUEST_FILE EXPECTED_OUTPUT REPORT.json` with the original Nix executable, its 703-byte request and its independently generated 9e fitting output. The replay creates the destination files in a temporary directory with spaces and records only their resulting bytes, permissions and command output.
