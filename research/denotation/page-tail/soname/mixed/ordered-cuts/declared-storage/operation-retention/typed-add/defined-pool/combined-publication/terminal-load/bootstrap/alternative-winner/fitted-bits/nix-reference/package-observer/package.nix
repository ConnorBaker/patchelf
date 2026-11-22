{ elf, target, key, shape, enrolled }:
builtins.derivation ({
  name = "patchelf-package-observer";
  system = builtins.currentSystem;
  builder = "/bin/sh";
  inherit shape key;
  src = builtins.storePath elf;
  args = [ "-ec" ''
    /usr/bin/mkdir "$out"
    /usr/bin/cp -- "$src" "$out/lib.so"
    case "$shape" in
      bare) ;;
      name) : > "$out/$key" ;;
      symlink) /usr/bin/ln -s "$key" "$out/link" ;;
      split)
        left=$(printf '%s' "$key" | /usr/bin/cut -c1-16)
        right=$(printf '%s' "$key" | /usr/bin/cut -c17-32)
        : > "$out/$left"
        : > "$out/$right"
        ;;
      *) exit 2 ;;
    esac
  '' ];
} // (if enrolled then { provider = builtins.storePath target; } else {}))
