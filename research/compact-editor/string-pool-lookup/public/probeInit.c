#include <lean/lean.h>
#include <stdlib.h>
extern lean_object *initialize_patchelf__proofs_PoolProbe(uint8_t);
extern void __real_lean_io_mark_end_initialization(void);
void __wrap_lean_io_mark_end_initialization(void) {
    lean_object *result = initialize_patchelf__proofs_PoolProbe(1);
    if (lean_io_result_is_error(result)) {
        lean_io_result_show_error(result);
        exit(2);
    }
    lean_dec(result);
    __real_lean_io_mark_end_initialization();
}
