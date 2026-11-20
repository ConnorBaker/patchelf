#define _POSIX_C_SOURCE 200809L
#include <sys/stat.h>
#include <errno.h>
#include <fcntl.h>
#include <string.h>
#include <lean/lean.h>
#include <unistd.h>

/* Lean passes explicitly terminated bytes for POSIX paths. */
static const char *terminated_path(b_lean_obj_arg bytes) {
    size_t size = lean_sarray_size(bytes);
    const char *path = (const char *)lean_sarray_cptr(bytes);
    return size && path[size - 1] == 0 && memchr(path, 0, size - 1) == NULL ? path : NULL;
}

LEAN_EXPORT lean_obj_res patchelf_posix_access_bytes(b_lean_obj_arg bytes, uint32_t mode, uint8_t directory) {
    const char *path = terminated_path(bytes);
    struct stat st;
    int allowed = path && (!directory || (stat(path, &st) == 0 && S_ISDIR(st.st_mode)))
        && access(path, (int)mode) == 0;
    return lean_io_result_mk_ok(lean_box(allowed));
}

/* Open an original POSIX byte pathname and read the caller's bounded prefix. */
static lean_obj_res read_prefix(b_lean_obj_arg terminated, b_lean_obj_arg label, size_t bound) {
    const char *path = terminated_path(terminated);
    if (!path)
        return lean_io_result_mk_error(lean_decode_io_error(EINVAL, label));
    struct stat st;
    if (stat(path, &st) < 0) return lean_io_result_mk_error(lean_decode_io_error(errno, label));
    if (st.st_size < 0 || (uintmax_t)st.st_size > SIZE_MAX)
        return lean_io_result_mk_error(lean_decode_io_error(EOVERFLOW, label));
    int fd = open(path, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return lean_io_result_mk_error(lean_decode_io_error(errno, label));
    const size_t limit = (uintmax_t)st.st_size < bound ? (size_t)st.st_size : bound;
    lean_object *bytes = lean_alloc_sarray(1, 0, limit);
    size_t count = 0;
    while (count < limit) {
        ssize_t n = read(fd, lean_sarray_cptr(bytes) + count, limit - count);
        if (n <= 0) {
            int error = n < 0 ? errno : EIO;
            close(fd);
            lean_dec(bytes);
            return lean_io_result_mk_error(lean_decode_io_error(error, label));
        }
        count += (size_t)n;
    }
    close(fd);
    lean_sarray_set_size(bytes, count);
    return lean_io_result_mk_ok(bytes);
}

LEAN_EXPORT lean_obj_res patchelf_posix_read_elf_header(b_lean_obj_arg terminated, b_lean_obj_arg label) {
    return read_prefix(terminated, label, 52); /* Elf32_Ehdr */
}

LEAN_EXPORT lean_obj_res patchelf_posix_read_argument_file(b_lean_obj_arg terminated, b_lean_obj_arg label) {
    return read_prefix(terminated, label, SIZE_MAX);
}

/* The executable's generated main calls this once before Lean initialization.
   The runtime-owned argv remains valid throughout the call to Lean main. */
extern char **lean_setup_args(int argc, char **argv);
static int process_argc;
static char **process_argv;
char **patchelf_setup_args(int argc, char **argv) {
    process_argc = argc;
    process_argv = lean_setup_args(argc, argv);
    return process_argv;
}

LEAN_EXPORT lean_obj_res patchelf_posix_argv_at(size_t index, b_lean_obj_arg fallback) {
    if (process_argv && (index == 0 || index >= (size_t)process_argc))
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("invalid argument position")));
    const char *arg = process_argv ? process_argv[index] : lean_string_cstr(fallback);
    size_t len = process_argv ? strlen(arg) : lean_string_size(fallback) - 1;
    lean_object *bytes = lean_alloc_sarray(1, len, len);
    memcpy(lean_sarray_cptr(bytes), arg, len);
    return lean_io_result_mk_ok(bytes);
}
