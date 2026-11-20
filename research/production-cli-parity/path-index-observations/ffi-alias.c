/* Direct-compilation module package prefix differs; delegate to the exact
   established argument-file interpreter wrapper without changing its ABI. */
#include <lean/lean.h>
extern lean_object *lp_patchelf_Patchelf_CLI_readArgumentFile___boxed(lean_object *,lean_object *,lean_object *);
LEAN_EXPORT lean_object *l_Patchelf_CLI_readArgumentFile___boxed(lean_object *a,lean_object *b,lean_object *w) {
  return lp_patchelf_Patchelf_CLI_readArgumentFile___boxed(a,b,w);
}
