#include <lean/lean.h>
#include <unistd.h>

/* Match upstream access(2), including real UID/GID and ACL handling. */
LEAN_EXPORT lean_obj_res patchelf_posix_access(b_lean_obj_arg path, uint32_t mode,
                                              lean_obj_arg world) {
    (void)world;
    return lean_io_result_mk_ok(lean_box(access(lean_string_cstr(path), (int)mode) == 0));
}
