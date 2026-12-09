# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Increasing-prefix backgammon outcomes as signed Motzkin sums

## Original statement

    Fix \(k\in\mathbb N\). For \(n>k\), let \(\pi_{n,k}\) be the permutation with increasing prefix \(1,\ldots,k\) and decreasing suffix \(n,n-1,\ldots,k+1\). Can the number of preference words with backgammon outcome \(\pi_{n,k}\) be expressed as a sum involving Motzkin numbers whose indices depend on \(n\)?
    
    Let \(M_m\) be the ordinary Motzkin number and \(C_i\) the \(i\)th Catalan number. Define the polynomials \(Q_k(T)\) by
    \[Q_0(T)=1,\qquad Q_{k+1}(T)=T^2Q_k(T)-T\sum_{i=0}^{k} C_iQ_{k-i}(T).\]
    
    Prove in Lean that for every \(k<n\),
    \[\left|O_B^{-1}(\pi_{n,k})\right|=\sum_{j=0}^{2k} [T^j]Q_k(T)\,M_{n-k+j}.\]

## Source or original work

    Alexander Clifton, Pamela E. Harris, and Maryam Khaqan, Parking Functions inspired by board games, arXiv:2611.29890v1 (2026). Section 5, Question 5.2, printed p. 27.

## Definitions and assumptions

    A preference word belongs to \([n]^n\), where \([n]=\{1,\ldots,n\}\). Each arriving car takes its preferred spot, and any car occupying that spot moves to the least vacant spot. The map \(O_B\) lists the cars in spot order. The prefix is empty for \(k=0\). \(M_m\) counts length-\(m\) walks with steps of height change \(-1,0,1\) that start and end at zero and stay nonnegative. \([T^j]Q_k(T)\) denotes the coefficient of \(T^j\). In Lean, outcomeWords enumerates the fiber, motzkinWalks enumerates the walks, and signedCoefficients lists the coefficients in increasing degree.
