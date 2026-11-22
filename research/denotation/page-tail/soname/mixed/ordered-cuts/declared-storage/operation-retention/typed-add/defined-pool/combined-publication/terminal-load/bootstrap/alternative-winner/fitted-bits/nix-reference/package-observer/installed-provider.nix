{ tree, target }:
builtins.derivation {
  name = "patchelf-stored-libz-package";
  system = builtins.currentSystem;
  builder = "/bin/sh";
  src = builtins.path { path = builtins.toPath tree; name = "libz-package"; };
  eligible = builtins.storePath target;
  args = [ "-ec" "/usr/bin/cp -R -- \"$src\" \"$out\"" ];
}
