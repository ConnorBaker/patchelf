extern int getpid(void);
int probe(void) { return getpid() > 0 ? 42 : 0; }
