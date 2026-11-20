.global _start
.text
_start:
    mov (%rsp),%rax
    lea 16(%rsp,%rax,8),%rsi
envp:
    lodsq
    test %rax,%rax
    jne envp
auxv:
    lodsq
    test %rax,%rax
    jz missing
    mov %rax,%rdx
    lodsq
    cmp $3,%rdx
    jne auxv
    push %rax
    mov $1,%eax
    mov $1,%edi
    mov %rsp,%rsi
    mov $8,%edx
    syscall
    mov (%rsp),%rsi
    mov $1,%eax
    mov $1,%edi
    mov $120,%edx
    syscall
    xor %edi,%edi
    jmp stop
missing:
    mov $1,%edi
stop:
    mov $60,%eax
    syscall
