extern int payload;
extern void signal_count(int);
__attribute__((constructor)) static void run(void) { signal_count(payload); }
