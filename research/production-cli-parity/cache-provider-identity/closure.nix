{ tool, elf, providerA, providerB, enrollA ? true }:
let
  store = p: builtins.storePath p;
  copier = store tool;
in derivation ({
  name = "patchelf-reference-observer";
  system = builtins.currentSystem;
  builder = "${copier}/bin/busybox";
  args = [ "sh" "-c" ''exec "$copier/bin/busybox" cp "$inputElf" "$out"'' ];
  inherit copier;
  inputElf = store elf;
  providerB = store providerB;
} // (if enrollA then { providerA = store providerA; } else {}))
