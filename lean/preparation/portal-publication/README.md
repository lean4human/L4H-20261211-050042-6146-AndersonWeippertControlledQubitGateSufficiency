# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Anderson and Weippert’s sufficiency question for controlled qubit gates

## Original statement

    For every nonnegative integer $n$, let $U$ be an $n$-qubit unitary. Suppose that $U$ belongs to a finite level of the $n$-qubit Clifford hierarchy and that its exact matrix order is $2^m$ for some integer $m\geq 0$. Must the gate
    $$
    C(U)=\operatorname{diag}(I_{2^n},U)
    $$
    belong to a finite level of the $(n+1)$-qubit Clifford hierarchy? The leftmost qubit controls the gate and applies $U$ on the $\lvert 1\rangle$ block.

## Source or original work

    Jonas T. Anderson and Matthew Weippert. Controlled Gates in the Clifford Hierarchy. Third arXiv version, 2025. Section Three, final paragraph on printed page six, the question about sufficiency.

## Definitions and assumptions

    Use the computational basis indexed by $n$ bits. The Pauli group $\mathcal P_n$ consists of all matrices $\lambda\bigotimes_{j=1}^{n} X^{a_j}Z^{b_j}$ with $|\lambda|=1$ and $a_j,b_j\in\{0,1\}$ at every site, where $X$ is the bit flip and $Z$ is the diagonal Pauli with entries $1,-1$. Set $\mathrm{CH}^{(n)}_1=\mathcal P_n$. For every integer $k\geq 1$, a unitary $V$ is in $\mathrm{CH}^{(n)}_{k+1}$ if and only if $VPV^\dagger\in\mathrm{CH}^{(n)}_k$ for every $P\in\mathcal P_n$. The empty tensor product for $n=0$ is the one-dimensional identity.
    
    The exact matrix order is the least positive integer $r$ for which $U^r=I$. It includes the phase of $U$ relative to the identity block, as captured by the signed equality in Theorem Two dot Four.
