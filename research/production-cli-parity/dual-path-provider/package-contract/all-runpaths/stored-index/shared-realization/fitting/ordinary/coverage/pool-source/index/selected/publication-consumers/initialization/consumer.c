typedef void (*action)(void);

static int value;
static int *after_close;

static void append(int digit) {
    int *slot = after_close ? after_close : &value;
    *slot = 10 * *slot + digit;
}

void first(void) { append(1); }
void second(void) { append(2); }

__attribute__((visibility("default")))
int initialized_value(void) { return value; }

__attribute__((visibility("default")))
void observe_finalization(int *destination) { after_close = destination; }

__attribute__((used, section(".init_array"))) static action init_order[] = {first, second};
__attribute__((used, section(".fini_array"))) static action fini_order[] = {first, second};
__attribute__((used, section(".data.rel.ro"))) static const action same_order[] = {first, second};
__attribute__((used, section(".data.rel.ro"))) static const action reverse_order[] = {second, first};
