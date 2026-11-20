#include <lean/lean.h>
#include <time.h>

lean_obj_res native_prefix_thread_clock(lean_obj_arg world) {
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) != 0)
        return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("thread clock")));
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)ts.tv_sec * 1000000000 + ts.tv_nsec));
}
