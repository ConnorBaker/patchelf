.global _start
.text
_start:
    mov (%rsp),%rax
    lea 16(%rsp,%rax,8),%rsi
1:  lodsq
    test %rax,%rax
    jne 1b
    xor %r8d,%r8d
    xor %r9d,%r9d
    xor %r10d,%r10d
2:  lodsq
    test %rax,%rax
    jz 4f
    mov %rax,%rdx
    lodsq
    cmp $3,%edx
    cmove %rax,%r8
    cmp $4,%edx
    cmove %rax,%r9
    cmp $5,%edx
    cmove %rax,%r10
    jmp 2b
4:  push %r10
    push %r9
    push %r8
    mov %rsp,%rsi
    mov $24,%edx
    call output
    mov %r8,%rsi
    mov %r9,%rdx
    imul %r10,%rdx
    call output
    mov $0x1ff000,%esi
    mov $8,%edx
    call output
    push %rax
    mov %rsp,%rsi
    mov $8,%edx
    call output
    xor %edi,%edi
    mov $60,%eax
    syscall
output:
    mov $1,%eax
    mov $1,%edi
    syscall
    ret
