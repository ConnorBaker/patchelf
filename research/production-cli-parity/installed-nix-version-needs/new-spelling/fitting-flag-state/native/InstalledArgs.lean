import ParsedFittingArgs
open Patchelf.CLI Patchelf.Research.FittingArgs
namespace Patchelf.Research.InstalledFittingArgs

def certificate (text dest file : String) : Option (PLift
    (parseFlagArgs ["--set-rpath",text,"--output",dest,file] {} true =
      pure (.files (fields text dest file)))) := do
  if h : text.contains '�' = false ∧ text.startsWith "@" = false ∧
      dest.startsWith "@" = false ∧ file ≠ "--help" ∧ file ≠ "-h" ∧ file ≠ "--version" ∧
      file ≠ "--replace-needed" ∧ file ∉ switches ∧ file ∉ operands then
    let ⟨a,b,c,d,e,f,g,i,j⟩ := h
    return ⟨parsed text dest file a b c d e f g i j⟩
  else none

def cliRequest : String := "/nix/store/z4c33am7azjwsszi9hnxwnvz4l4r5nil-nix-util-pgo-2.36.0pre/lib:$ORIGIN/providers:/nix/store/dyyn6c48ypjhas37jxsvsmhfw9cqqiwg-nix-fetchers-pgo-2.36.0pre/lib:/nix/store/5j79y38ngkgx2wxlx5csfv1qd8v930yd-boehm-gc-pgo-8.2.12/lib:/nix/store/23l4bpq58nih70pf6hcd4z9cs6w0i9yp-nix-expr-pgo-2.36.0pre/lib:/nix/store/jbyqizw7h2dpglvj2gbkfvlzmc7sp9g9-nix-main-pgo-2.36.0pre/lib:/nix/store/27p70259a9hqzhvi3w9x2r8pm3r38zk9-nix-flake-pgo-2.36.0pre/lib:/nix/store/3aphisj0iivc91n5w8fnpvkgxbr6wjhl-nix-cmd-pgo-2.36.0pre/lib:/nix/store/i77vvcja6q9rpc6r6qavscrmkddqnzhz-mimalloc-3.5.3/lib:/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib:/nix/store/nhrkwapk0zzzmc8x1f2k24qpyz9gy5qb-gcc-16.2.0-lib/lib"
def cliDest : String := "cli published with spaces/nix"
def cliFile : String := "/nix/store/ps20z0si9yp6zyk8101hp6mvhz2zfmip-nix-pgo-2.36.0pre20261113_602cd88/bin/nix"
#guard (certificate cliRequest cliDest cliFile).isSome

def libRequest : String := "/nix/store/1mnvivn2faj7yk6pff7zw2qagzr7a86m-boost-pgo-1.89.0/lib:/nix/store/r5w60683qmv7p1lzdj6xd9i0lms8b42i-curl-8.22.0/lib:$ORIGIN/providers:/nix/store/5rfadjrak7ii0iv86l443w5r3w8r3zbk-aws-c-auth-1.0.0/lib:/nix/store/z22nj7ihb3ziabqs4asd9qa1whxwnsgr-aws-c-common-1.0.0/lib:/nix/store/ggwniaafi9na0gr9bxfl3m0cyisldw0q-aws-crt-cpp-0.43.6/lib:/nix/store/z4c33am7azjwsszi9hnxwnvz4l4r5nil-nix-util-pgo-2.36.0pre/lib:/nix/store/nhphqkv18x8fpf3flz0bsm1h554pawn7-glibc-2.44-57/lib:/nix/store/nhrkwapk0zzzmc8x1f2k24qpyz9gy5qb-gcc-16.2.0-lib/lib"
def libDest : String := "lib published with spaces/libnixstore.so.2.36.0"
def libFile : String := "/nix/store/llaxmad0fxwg9a2izaw7bid76lnrnqcl-nix-store-pgo-2.36.0pre/lib/libnixstore.so.2.36.0"
#guard (certificate libRequest libDest libFile).isSome
end Patchelf.Research.InstalledFittingArgs
#print axioms Patchelf.Research.InstalledFittingArgs.certificate
