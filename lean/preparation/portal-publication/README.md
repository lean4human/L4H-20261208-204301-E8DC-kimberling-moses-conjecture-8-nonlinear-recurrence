# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kimberling–Moses Conjecture 8 on the absence of a linear recurrence for the offset-one index sequence

## Original statement

    Let $a,b:\mathbb{N}_0\to\mathbb{Z}_{>0}$ be strictly increasing sequences whose ranges partition the positive integers. Suppose that $b(0)=1$ and
    $$
    a(n)=b(2n)+b(4n)+1 \qquad (n\ge 0).
    $$
    Let $r:\mathbb{N}_0\to\mathbb{N}_0$ be the increasing enumeration of $\{n\ge0:a(n)=7n+4\}$. Its first terms are $(1,5,7,10,13,14,17,19,23,25,28,32,34,37,41,44,46,47,49,50,\ldots)$, starting with $r(0)=1$.
    
    Conjecture 8's first assertion is that $r$ is not linearly recurrent. There is no integer $d\ge1$ and no tuple of constant rational coefficients $c_0,\ldots,c_{d-1}$ such that
    $$
    r(k+d)=\sum_{j=0}^{d-1}c_j\,r(k+j)\qquad\text{for every }k\ge0.
    $$

## Source or original work

    Clark Kimberling and Peter J. C. Moses, Complementary Equations with Advanced Subscripts, Journal of Integer Sequences 24 (2021), Article 21.3.3. §4, printed p. 9, Conjecture 8, first assertion.

## Definitions and assumptions

    $\mathbb{N}_0=\{0,1,2,\ldots\}$. The offset is fixed at $1$. The enumeration $r$ contains each qualifying index of $a$ exactly once. The recurrence has arbitrary finite positive order, constant coefficients and no cutoff on $k$. For an integer sequence, a recurrence over $\mathbb{R}$ or $\mathbb{C}$ at a fixed order exists exactly when one over $\mathbb{Q}$ does.
