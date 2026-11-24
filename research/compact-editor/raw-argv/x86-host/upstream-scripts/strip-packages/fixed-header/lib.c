__attribute__((section(".nextcode"),noinline)) int extra(int x) { return x+3; }
int value(int x) { return extra(x)+5; }
