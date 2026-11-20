extern __thread int api;
__asm__(".symver api,api@VERS_1");
extern int anchor(void);
int answer(void) { return api; }
int second_need(void) { return anchor(); }
