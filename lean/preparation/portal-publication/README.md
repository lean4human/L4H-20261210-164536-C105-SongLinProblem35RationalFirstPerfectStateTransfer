# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Rational first perfect state transfer and simultaneous reverse transfer (Song–Lin Problem 35)

## Original statement

    Let $a$ and $b$ be distinct vertices in a finite simple unweighted mixed graph. Suppose the complete class of vertices reached by perfect state transfer from $a$ is $\{a,b\}$. Let $T$ be the minimum positive period at $a$ and $\tau$ the first positive transfer time from $a$ to $b$. If $\tau/T\in\mathbb{Q}$, must perfect state transfer from $b$ to $a$ also occur at time $\tau$? If it need not, give a counterexample.

## Source or original work

    Xingkun Song and Huiqiu Lin, State transfer on mixed graphs, The Electronic Journal of Combinatorics 33(3) (2026), #P3.60. DOI 10.37236/14214. §8, Problem 35. Theorem 7.3 in Song’s arXiv:2610.08333v1 gives a counterexample.

## Definitions and assumptions

    The Hermitian adjacency matrix $H$ has zero diagonal. An undirected edge $ab$ gives $H_{a,b}=H_{b,a}=1$, an arc from $a$ to $b$ gives $H_{a,b}=\mathrm{i}$ and $H_{b,a}=-\mathrm{i}$, and a missing edge gives zero entries. Put $U_H(t)=\exp(-\mathrm{i}tH)$. Perfect state transfer from $a$ to $b$ at real time $t$ means $U_H(t)\mathbf{e}_a=\gamma\mathbf{e}_b$ for a complex phase $\gamma$ with $|\gamma|=1$, equivalently $|U_H(t)_{b,a}|=1$. The complete class includes $a$ and all vertices reached at some real time. A return to $a$ allows any unit phase, and $T$ is the least strictly positive return time.
