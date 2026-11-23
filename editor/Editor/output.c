#define _POSIX_C_SOURCE 200809L
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <string.h>
#include <unistd.h>

LEAN_EXPORT lean_obj_res editor_write_output(b_lean_obj_arg path, b_lean_obj_arg bytes) {
    const char *name = lean_string_cstr(path);
    if (strlen(name) != lean_string_size(path) - 1)
        return lean_io_result_mk_error(lean_decode_io_error(EINVAL, path));
    int fd = open(name, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0777);
    if (fd < 0)
        return lean_io_result_mk_error(lean_decode_io_error(errno, path));
    const uint8_t *next = lean_sarray_cptr(bytes);
    size_t left = lean_sarray_size(bytes);
    while (left > 0) {
        ssize_t n = write(fd, next, left > SSIZE_MAX ? SSIZE_MAX : left);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) {
            int error = n < 0 ? errno : EIO;
            close(fd);
            return lean_io_result_mk_error(lean_decode_io_error(error, path));
        }
        next += n;
        left -= (size_t)n;
    }
    /* Linux has released the descriptor on EINTR; upstream treats it as closed. */
    if (close(fd) < 0 && errno != EINTR)
        return lean_io_result_mk_error(lean_decode_io_error(errno, path));
    return lean_io_result_mk_ok(lean_box(0));
}
