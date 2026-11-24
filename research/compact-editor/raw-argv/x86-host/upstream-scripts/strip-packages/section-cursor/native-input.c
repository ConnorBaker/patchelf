#include <stdio.h>
unsigned char workspace[333333];
int main(void) {
  workspace[sizeof workspace-1] = 17;
  printf("value=%u tail=%u\n", workspace[70000], workspace[sizeof workspace-1]);
  return 0;
}
