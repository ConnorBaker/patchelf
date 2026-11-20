{ elf }:
builtins.derivation {
  name = "patchelf-mixed-register";
  system = builtins.currentSystem;
  builder = "/bin/sh";
  args = [ "-ec" "/usr/bin/cp -- \"$src\" \"$out\"" ];
  src = builtins.path { path = builtins.toPath elf; name = "elf"; };
  registered = builtins.storePath "/nix/store/sdfjjsa4m5m5pddbg7qqd7zymszfpnm3-libseccomp-2.6.1-lib";
}
