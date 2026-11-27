; SPDX-License-Identifier: Apache-2.0
; Copyright (c) 2026 Alexander Stephen Donahue
;
; x86-64 NASM Assembly exact inner-product kernels for Quantum Latin Design Frontier (QLDF).
; Supports both Microsoft x64 ABI (-f win64 -DWIN64) and System V AMD64 ABI (-f elf64).
;
; Exported C ABI functions:
;   int64_t qldf_i64_dot(const int64_t *a, const int64_t *b, uint64_t n);
;   void    qldf_quad_dot(qldf_quad_ctx_t *ctx);
;
; where:
;   typedef struct {
;       const int64_t *a_re;   // offset 0
;       const int64_t *a_im;   // offset 8
;       const int64_t *b_re;   // offset 16
;       const int64_t *b_im;   // offset 24
;       uint64_t       n;      // offset 32
;       int64_t        d;      // offset 40  (discriminant: e.g. -23, -7, -3, -1, 5)
;       int64_t        csign;  // offset 48  (-1 for complex star, +1 for real star)
;       int64_t        out_re; // offset 56  (output: sum(a_re*b_re + csign*d*a_im*b_im))
;       int64_t        out_im; // offset 64  (output: sum(a_re*b_im + csign*a_im*b_re))
;   } qldf_quad_ctx_t;

bits 64
default rel

section .text
global qldf_i64_dot
global qldf_quad_dot

; ---------------------------------------------------------------------------
; int64_t qldf_i64_dot(const int64_t *a, const int64_t *b, uint64_t n)
; ---------------------------------------------------------------------------
qldf_i64_dot:
%ifdef WIN64
    ; RCX = a, RDX = b, R8 = n
    xor     rax, rax
    test    r8, r8
    jz      .done_i64
    xor     r9, r9
.loop_i64:
    mov     r10, [rcx + r9*8]
    imul    r10, [rdx + r9*8]
    add     rax, r10
    inc     r9
    cmp     r9, r8
    jb      .loop_i64
.done_i64:
    ret
%else
    ; RDI = a, RSI = b, RDX = n
    xor     rax, rax
    test    rdx, rdx
    jz      .done_i64
    xor     rcx, rcx
.loop_i64:
    mov     r8, [rdi + rcx*8]
    imul    r8, [rsi + rcx*8]
    add     rax, r8
    inc     rcx
    cmp     rcx, rdx
    jb      .loop_i64
.done_i64:
    ret
%endif

; ---------------------------------------------------------------------------
; void qldf_quad_dot(qldf_quad_ctx_t *ctx)
; Exact sesquilinear inner product in Z[sqrt(d)]:
;   out_re = sum_{k=0}^{n-1} (a_re[k]*b_re[k] + (csign * d) * a_im[k]*b_im[k])
;   out_im = sum_{k=0}^{n-1} (a_re[k]*b_im[k] + csign * a_im[k]*b_re[k])
; ---------------------------------------------------------------------------
qldf_quad_dot:
    push    rbx
    push    rbp
    push    r12
    push    r13
    push    r14
    push    r15
%ifdef WIN64
    mov     rbp, rcx            ; rbp = ctx
%else
    mov     rbp, rdi            ; rbp = ctx
%endif
    mov     r8,  [rbp + 0]      ; a_re
    mov     r9,  [rbp + 8]      ; a_im
    mov     r10, [rbp + 16]     ; b_re
    mov     r11, [rbp + 24]     ; b_im
    mov     rcx, [rbp + 32]     ; n
    mov     r12, [rbp + 40]     ; d
    mov     r13, [rbp + 48]     ; csign
    imul    r12, r13            ; r12 = csign * d
    xor     r14, r14            ; acc_re = 0
    xor     r15, r15            ; acc_im = 0
    xor     rbx, rbx            ; idx = 0
    test    rcx, rcx
    jz      .done_quad
.loop_quad:
    ; acc_re += a_re[k] * b_re[k] + (csign * d) * (a_im[k] * b_im[k])
    mov     rax, [r8 + rbx*8]
    imul    rax, [r10 + rbx*8]
    add     r14, rax
    mov     rax, [r9 + rbx*8]
    imul    rax, [r11 + rbx*8]
    imul    rax, r12
    add     r14, rax

    ; acc_im += a_re[k] * b_im[k] + csign * (a_im[k] * b_re[k])
    mov     rax, [r8 + rbx*8]
    imul    rax, [r11 + rbx*8]
    add     r15, rax
    mov     rax, [r9 + rbx*8]
    imul    rax, [r10 + rbx*8]
    imul    rax, r13
    add     r15, rax

    inc     rbx
    cmp     rbx, rcx
    jb      .loop_quad
.done_quad:
    mov     [rbp + 56], r14     ; ctx->out_re
    mov     [rbp + 64], r15     ; ctx->out_im
    pop     r15
    pop     r14
    pop     r13
    pop     r12
    pop     rbp
    pop     rbx
    ret

%ifndef WIN64
section .note.GNU-stack noalloc noexec nowrite progbits
%endif
