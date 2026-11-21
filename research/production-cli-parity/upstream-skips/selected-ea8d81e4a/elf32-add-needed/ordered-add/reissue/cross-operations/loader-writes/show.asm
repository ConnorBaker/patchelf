080014b2 <show>:
 80014b2: 57                           	pushl	%edi
 80014b3: 56                           	pushl	%esi
 80014b4: 83 ec 14                     	subl	$0x14, %esp
 80014b7: 89 d6                        	movl	%edx, %esi
 80014b9: 8d 42 04                     	leal	0x4(%edx), %eax
 80014bc: 31 ff                        	xorl	%edi, %edi
 80014be: 8b 50 fc                     	movl	-0x4(%eax), %edx
 80014c1: 83 fa 05                     	cmpl	$0x5, %edx
 80014c4: 74 06                        	je	0x80014cc <show+0x1a>
 80014c6: 85 d2                        	testl	%edx, %edx
 80014c8: 75 04                        	jne	0x80014ce <show+0x1c>
 80014ca: eb 07                        	jmp	0x80014d3 <show+0x21>
 80014cc: 8b 38                        	movl	(%eax), %edi
 80014ce: 83 c0 08                     	addl	$0x8, %eax
 80014d1: eb eb                        	jmp	0x80014be <show+0xc>
 80014d3: 89 4c 24 04                  	movl	%ecx, 0x4(%esp)
 80014d7: c7 04 24 78 03 00 08         	movl	$0x8000378, (%esp)      # imm = 0x8000378
 80014de: e8 ad 00 00 00               	calll	0x8001590 <printf@plt>
 80014e3: 83 c6 04                     	addl	$0x4, %esi
 80014e6: 8b 46 fc                     	movl	-0x4(%esi), %eax
 80014e9: 83 f8 01                     	cmpl	$0x1, %eax
 80014ec: 74 06                        	je	0x80014f4 <show+0x42>
 80014ee: 85 c0                        	testl	%eax, %eax
 80014f0: 75 16                        	jne	0x8001508 <show+0x56>
 80014f2: eb 19                        	jmp	0x800150d <show+0x5b>
 80014f4: 8b 06                        	movl	(%esi), %eax
 80014f6: 01 f8                        	addl	%edi, %eax
 80014f8: 89 44 24 04                  	movl	%eax, 0x4(%esp)
 80014fc: c7 04 24 74 03 00 08         	movl	$0x8000374, (%esp)      # imm = 0x8000374
 8001503: e8 88 00 00 00               	calll	0x8001590 <printf@plt>
 8001508: 83 c6 08                     	addl	$0x8, %esi
 800150b: eb d9                        	jmp	0x80014e6 <show+0x34>
 800150d: c7 04 24 0a 00 00 00         	movl	$0xa, (%esp)
 8001514: e8 87 00 00 00               	calll	0x80015a0 <putchar@plt>
 8001519: 83 c4 14                     	addl	$0x14, %esp
 800151c: 5e                           	popl	%esi
 800151d: 5f                           	popl	%edi
 800151e: c3                           	retl
