#define _POSIX_C_SOURCE 200809L
#include <lean/lean.h>
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

namespace lean { LEAN_EXPORT lean_obj_res io_wrap_handle(FILE *); }
extern "C" {

/* The caller supplies a NUL-terminated ELF byte string, without Unicode conversion. */
LEAN_EXPORT uint8_t editor_path_test(b_lean_obj_arg path, uint8_t test) {
    const char *name = (const char *)lean_sarray_cptr(path);
    struct stat st;
    return test == 0 ? access(name, R_OK) == 0
         : test == 1 ? stat(name, &st) == 0 && S_ISDIR(st.st_mode) && access(name, X_OK) == 0
                     : access(name, F_OK) == 0;
}

static FILE *open_read(const char *name) {
    int fd = open(name, O_RDONLY | O_CLOEXEC);
    if (fd < 0) return NULL;
    FILE *file = fdopen(fd, "rb");
    if (!file) {
        int error = errno;
        close(fd);
        errno = error;
    }
    return file;
}

/* Read an Elf32_Ehdr-sized prefix. The caller rejects embedded NUL and appends one. */
LEAN_EXPORT lean_obj_res editor_provider_header(b_lean_obj_arg path, b_lean_obj_arg label) {
    FILE *file = open_read((const char *)lean_sarray_cptr(path));
    if (!file) return lean_io_result_mk_error(lean_decode_io_error(errno, label));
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

static lean_obj_res write_error(int error, b_lean_obj_arg label, const char *operation) {
    if (label) return lean_io_result_mk_error(lean_decode_io_error(error, label));
    lean_object *detail = lean_mk_string(strerror(error));
    lean_object *message = lean_string_append(lean_mk_string(operation), detail);
    lean_dec(detail);
    return lean_io_result_mk_error(lean_mk_io_user_error(message));
}

static lean_obj_res write_name(const char *name, size_t size, b_lean_obj_arg path, b_lean_obj_arg bytes) {
    if (strlen(name) != size)
        return write_error(EINVAL, path, "open: ");
    int fd = open(name, O_WRONLY | O_CREAT | O_TRUNC | O_CLOEXEC, 0777);
    if (fd < 0)
        return write_error(errno, path, "open: ");
    const uint8_t *next = lean_sarray_cptr(bytes);
    size_t left = lean_sarray_size(bytes);
    while (left > 0) {
        ssize_t n = write(fd, next, left > SSIZE_MAX ? SSIZE_MAX : left);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) {
            int error = n < 0 ? errno : EIO;
            close(fd);
            return write_error(error, path, "write: ");
        }
        next += n;
        left -= (size_t)n;
    }
    /* Linux has released the descriptor on EINTR; upstream treats it as closed. */
    if (close(fd) < 0 && errno != EINTR)
        return write_error(errno, path, "close: ");
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res editor_write_output(b_lean_obj_arg path, b_lean_obj_arg bytes) {
    return write_name(lean_string_cstr(path), lean_string_size(path)-1, path, bytes);
}
LEAN_EXPORT lean_obj_res editor_write_raw(b_lean_obj_arg path, b_lean_obj_arg bytes) {
    return write_name((const char *)lean_sarray_cptr(path), lean_sarray_size(path)-1, NULL, bytes);
}
LEAN_EXPORT uint8_t editor_is_dir_raw(b_lean_obj_arg path) {
    struct stat st;
    return stat((const char *)lean_sarray_cptr(path), &st) == 0 && S_ISDIR(st.st_mode);
}

LEAN_EXPORT lean_obj_res editor_open_raw(b_lean_obj_arg path) {
    const char *name = (const char *)lean_sarray_cptr(path);
    if (strlen(name) + 1 != lean_sarray_size(path))
        return lean_io_result_mk_error(lean_decode_io_error(EINVAL, NULL));
    FILE *file = open_read(name);
    if (!file) return lean_io_result_mk_error(lean_decode_io_error(errno, NULL));
    return lean_io_result_mk_ok(lean::io_wrap_handle(file));
}

extern lean_obj_res editor_from_argv(lean_obj_arg words);

static lean_obj_res byte_args(int argc, char **argv) {
    lean_object *args = lean_box(0);
    for (int i = argc - 1; i > 0; --i) {
        size_t len = strlen(argv[i]);
        lean_object *bytes = lean_alloc_sarray(1, len, len);
        memcpy(lean_sarray_cptr(bytes), argv[i], len);
        lean_object *cell = lean_alloc_ctor(1, 2, 0);
        lean_ctor_set(cell, 0, bytes);
        lean_ctor_set(cell, 1, args);
        args = cell;
    }
    return editor_from_argv(args);
}

lean_obj_res editor_run_bytes(lean_object *(*)(int, char **), int argc, char **argv) {
    return lean_run_main(byte_args, argc, argv);
}
}
