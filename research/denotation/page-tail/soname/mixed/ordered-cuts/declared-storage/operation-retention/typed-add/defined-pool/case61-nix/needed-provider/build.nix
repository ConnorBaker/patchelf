{ package, provider, label, directory ? false }:
derivation {
  name = label;
  system = builtins.currentSystem;
  builder = "/bin/sh";
  args = [ "-c" (if directory then ''
    /bin/mkdir "$out"
    /bin/cp "$package" "$out/subject.so"
    printf '%s\n' "$provider" > "$out/runtime-provider"
  '' else ''/bin/cp "$package" "$out"'') ];
  inherit package provider;
}
