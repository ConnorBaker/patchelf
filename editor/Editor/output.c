#define _POSIX_C_SOURCE 200809L
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

/* The caller supplies a NUL-terminated ELF byte string, without Unicode conversion. */
LEAN_EXPORT uint8_t editor_path_test(b_lean_obj_arg path, uint8_t test) {
    const char *name = (const char *)lean_sarray_cptr(path);
    struct stat st;
    return test == 0 ? access(name, R_OK) == 0
         : test == 1 ? stat(name, &st) == 0 && S_ISDIR(st.st_mode) && access(name, X_OK) == 0
                     : access(name, F_OK) == 0;
}

/* Read an Elf32_Ehdr-sized prefix. The caller rejects embedded NUL and appends one. */
LEAN_EXPORT lean_obj_res editor_provider_header(b_lean_obj_arg path, b_lean_obj_arg label) {
    int fd = open((const char *)lean_sarray_cptr(path), O_RDONLY | O_CLOEXEC);
    if (fd < 0) return lean_io_result_mk_error(lean_decode_io_error(errno, label));
    FILE *file = fdopen(fd, "rb");
    if (!file) {
        int error = errno;
        close(fd);
        return lean_io_result_mk_error(lean_decode_io_error(error, label));
    }
    lean_object *bytes = lean_alloc_sarray(1, 0, 52);
    size_t count = fread(lean_sarray_cptr(bytes), 1, 52, file);
    int error = count == 0 && ferror(file) ? errno : 0;
    fclose(file);
    if (error) {
        lean_dec(bytes);
        return lean_io_result_mk_error(lean_decode_io_error(error, NULL));
    }
    lean_sarray_set_size(bytes, count);
    return lean_io_result_mk_ok(bytes);
}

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
