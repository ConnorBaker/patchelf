#include <unistd.h>
void called(void) { write(2,"called path alias\n",18); }
__asm__(".global old\n.set old,called\n.global \"/old\"\n.set \"/old\",called\n");
