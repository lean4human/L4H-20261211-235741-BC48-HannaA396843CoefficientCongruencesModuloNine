# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s modulo nine conjecture for OEIS A396843

## Original statement

    Does the following hold for the series below? For every integer index $n>3$, $a(n)\equiv 1\pmod{9}$ if and only if $n=4^k+1$ for some nonnegative integer $k$. If there is no such $k$, then $9$ divides $a(n)$.

## Source or original work

    Paul D. Hanna, OEIS entry A396843, second item in the Comments section. The author field dates the entry to July 1, 2026. Danial Asaria refuted the conjecture in the note appended to the same comment.

## Definitions and assumptions

    Let $A(x)=\sum_{n\geq 1}a(n)x^n$ be the formal power series with integer coefficients and $a(1)=1$ that satisfies the formal identity
    
    $$A\bigl(xA(x)-3xA(x)^2\bigr)=x^2.$$
