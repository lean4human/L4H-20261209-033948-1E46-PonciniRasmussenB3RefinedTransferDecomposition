# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Poncini–Rasmussen Conjecture B.3 on the refined Temperley–Lieb transfer decomposition

## Original statement

    Does $\widetilde T_n(x)$ admit a unique decomposition, for every $n\ge3$, of the form
    $$
    \widetilde T_n(x)=
    \bigl[\beta U_n(x/2)+2U_{n-1}(x/2)\bigr]\mathbf1_n
    +(\beta^2+2\beta x+4)
    \left(x^{n-3}\bigl[(\beta-x)h_0+h_0^2\bigr]
    +\frac{1}{f_{n,0}(\beta)}\sum_{i=1}^{c_n-1}\sum_{k=0}^{n-4}a_{i,k}(\beta)x^k h_0^i\right)?
    $$
    The $a_{i,k}$ belong to $\mathbb C[\beta]$. At each complex root of $f_{n,0}$ at least one $a_{i,k}$ must be nonzero. For $n=3$ the inner sum is empty.
    
    The monic $f_{n,0}$ is the common denominator in the $u^*=0$ clause of Conjecture 4.19. If $d$ is the degree of the generic minimal polynomial of $h_0$ and $[m]_z=\sum_{j=0}^{m-1}z^j$, it is specified by
    $$
    T_n(u,\beta)=(\beta[n+1]_{u^2}+2u[n]_{u^2})\mathbf1_n
    +\frac{u(\beta+2u)(2+\beta u)}{f_{n,0}(\beta)}
    \sum_{i=1}^{d-1}b_i(u,\beta)h_0^i,
    $$
    where $b_i\in\mathbb C[u,\beta]$ and at each root $\beta_r$ of $f_{n,0}$ at least one $b_i(u,\beta_r)$ is nonzero as a polynomial in $u$.

## Source or original work

    Xavier Poncini and Jørgen Rasmussen, Integrability of planar-algebraic models, arXiv:2206.14462v2 (12 July 2023), J. Stat. Mech. (2023) 073101, DOI 10.1088/1742-5468/acdce7. Appendix B.3, pp. 38–39, Conjecture B.3, (B.23) and its denominator and root condition.

## Definitions and assumptions

    Let $n\ge3$ and let $\beta$ be an indeterminate. Work in the complex Temperley–Lieb diagram algebra $\mathrm{TL}_n(\beta)$ over $\mathbb C(\beta)$. The generators are $e_1,\ldots,e_{n-1}$ and $h_0=-\sum_{j=1}^{n-1}e_j$. Let $T_n(u,\beta)$ be the double-row operator (4.27) with $R(u)=\mathbf 1_2+ue$ and both boundary operators equal to $\mathbf 1_1$. Define $\widetilde T_n(x)$ by $T_n(u,\beta)=u^n\widetilde T_n(u+u^{-1})$. Write $c_n=\binom n{\lfloor n/2\rfloor}$ and let $U_m$ be the Chebyshev polynomial of the second kind.
