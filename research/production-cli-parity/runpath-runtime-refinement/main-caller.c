extern int first_provider(void);
extern int second_provider(void);
__attribute__((used, aligned(8), section(".alternate"))) const unsigned char alternate[1024] = {1};
int (*volatile choose_first)(void) = first_provider;
int (*volatile choose_second)(void) = second_provider;
int main(void) { return choose_first(); }
