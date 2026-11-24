extern const char *zlibVersion(void);
const char *probe(void) { return zlibVersion(); }
#ifdef PAD
static const unsigned char pad[70000] __attribute__((used)) = {17};
#endif
