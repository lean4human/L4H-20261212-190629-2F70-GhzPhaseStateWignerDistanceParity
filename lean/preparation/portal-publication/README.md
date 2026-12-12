# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Wigner distance parity formula for Greenberger–Horne–Zeilinger phase states

## Original statement

    For every integer $n\ge 2$ and every real phase $0\le\phi<2\pi$, consider the Greenberger–Horne–Zeilinger phase state
    $$
    |\Phi_\phi^{(n)}\rangle=\frac{|0\rangle^{\otimes n}+e^{i\phi}|1\rangle^{\otimes n}}{\sqrt 2},
    \qquad
    \rho_\phi^{(n)}=|\Phi_\phi^{(n)}\rangle\langle\Phi_\phi^{(n)}|.
    $$
    Does the Wigner distance in the Wootters product frame satisfy the formula in Conjecture 8.7?
    $$
    C(\rho_\phi^{(n)})=
    \begin{cases}
    |\sin\phi|+|\cos\phi|-1,& n\text{ odd},\\
    2\bigl(|\sin\phi|+|\cos\phi|-1\bigr),& n\text{ even}.
    \end{cases}
    $$

## Source or original work

    Soumyojyoti Dutta and Tushar, A Phase-Space Geometric Measure of Magic in Qubit Systems, arXiv:2603.20792v4, 6 October 2026. DOI 10.48550/arXiv.2603.20792. Printed p. 14, Conjecture 8.7, Eq. (48), with the phase family on p. 13, Eq. (42), and the restatement on p. 15, Section 8.4(vi).

## Definitions and assumptions

    For a one-qubit phase point $(q,p)\in\mathbb F_2^2$, take the phase-point operator
    $$
    A_{q,p}=\tfrac12\bigl(I+(-1)^pX+(-1)^{q+p}Y+(-1)^qZ\bigr).
    $$
    Here $X,Y,Z$ are the standard Pauli matrices. For $\alpha=((q_1,p_1),\ldots,(q_n,p_n))$, set
    $$
    A_\alpha=\bigotimes_{k=1}^n A_{q_k,p_k},
    \qquad
    W_\omega(\alpha)=2^{-n}\operatorname{Tr}(\omega A_\alpha).
    $$
    The $n$-qubit Pauli group consists of tensor products of $I,X,Y,Z$ with overall phases in $\{1,-1,i,-i\}$. The set $\operatorname{Stab}_n$ consists of rank-one orthogonal projectors onto the one-dimensional common $+1$ eigenspaces of its abelian subgroups of order $2^n$. The distance uses the convex hull of all these pure stabilizer Wigner functions.
    $$
    C(\omega)=\min_{f\in\operatorname{conv}\{W_\tau:\ \tau\in\operatorname{Stab}_n\}}
    \sum_{\alpha}|W_\omega(\alpha)-f(\alpha)|.
    $$
    The phase interval includes $0$ and excludes $2\pi$. The phases of the four stabilizer states in the family are included.
