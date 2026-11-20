int payload = 13;
static int seen;
void signal_count(int v) { seen = v + 29; }
int read_seen(void) { return seen; }
