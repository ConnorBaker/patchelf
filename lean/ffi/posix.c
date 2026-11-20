#include <errno.h>
#include <fcntl.h>
#include <string.h>
#include <lean/lean.h>
#include <unistd.h>

/* Match upstream access(2), including real UID/GID and ACL handling. */
LEAN_EXPORT lean_obj_res patchelf_posix_access(b_lean_obj_arg path, uint32_t mode,
                                              lean_obj_arg world) {
    (void)world;
    return lean_io_result_mk_ok(lean_box(access(lean_string_cstr(path), (int)mode) == 0));
}

/* Lean's FilePath requires UTF-8. Open an original POSIX byte pathname and
   return only the ELF header prefix; all ELF interpretation stays in Lean. */
LEAN_EXPORT lean_obj_res patchelf_posix_read_elf_header(b_lean_obj_arg terminated,
                                                       b_lean_obj_arg label) {
    size_t size = lean_sarray_size(terminated);
    const char *path = (const char *)lean_sarray_cptr(terminated);
    if (size == 0 || path[size - 1] != 0 || memchr(path, 0, size - 1) != NULL)
        return lean_io_result_mk_error(lean_decode_io_error(EINVAL, label));
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return lean_io_result_mk_error(lean_decode_io_error(errno, label));
    const size_t limit = 52; /* sizeof(Elf32_Ehdr) */
    lean_object *bytes = lean_alloc_sarray(1, 0, limit);
    size_t count = 0;
    while (count < limit) {
        ssize_t n = read(fd, lean_sarray_cptr(bytes) + count, limit - count);
        if (n < 0 && errno == EINTR) continue;
        if (n < 0) {
            int error = errno;
            close(fd);
            lean_dec(bytes);
            return lean_io_result_mk_error(lean_decode_io_error(error, label));
        }
        if (n == 0) break;
        count += (size_t)n;
    }
    close(fd);
    lean_sarray_set_size(bytes, count);
    return lean_io_result_mk_ok(bytes);
}
