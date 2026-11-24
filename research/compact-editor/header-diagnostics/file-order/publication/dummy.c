#include <lean/lean.h>
/* This embedding calls the library directly, without the standalone argv entry. */
lean_obj_res editor_from_argv(lean_obj_arg words) { lean_dec(words); return lean_io_result_mk_ok(lean_box(0)); }
