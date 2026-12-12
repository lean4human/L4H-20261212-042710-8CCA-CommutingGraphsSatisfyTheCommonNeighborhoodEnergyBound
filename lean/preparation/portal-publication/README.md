# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nath et al.’s Conjecture Two on the common-neighborhood energy of commuting graphs of finite nonabelian groups

## Original statement

    Let $G$ be a finite nonabelian group with center $Z(G)$. Its commuting graph $\Gamma_c(G)$ has vertex set $V=G\setminus Z(G)$. Two distinct vertices $x,y$ are adjacent exactly when $xy=yx$. Write $N(x)$ for the neighbor set of $x$ and $n=|V|$.
    
    Let $C$ be the real symmetric matrix indexed by $V$ with $C_{xx}=0$ and $C_{xy}=|N(x)\cap N(y)|$ for $x\ne y$. Let $\lambda_1,\ldots,\lambda_n$ be the eigenvalues of $C$, counted with algebraic multiplicity, and let $E_{\mathrm{CN}}$ denote common-neighborhood energy.
    
    The conjecture asserts that for every such $G$, the common-neighborhood energy of its commuting graph is at most that of the complete graph $K_n$ on the same number of vertices.
    $$
    E_{\mathrm{CN}}(\Gamma_c(G))=\sum_{i=1}^{n}|\lambda_i|
    \le E_{\mathrm{CN}}(K_n)=2(n-1)(n-2).
    $$

## Source or original work

    Rajat Kanti Nath, Walaa Nabil Taha Fasfous, Kinkar Chandra Das, and Yilun Shang. Common Neighborhood Energy of Commuting Graphs of Finite Groups. Symmetry, volume 13, issue 9, article 1651, 2021. Section Four, Conjecture Two, printed page eleven.

## Definitions and assumptions

    The group is finite and nonabelian. Each vertex is an individual element outside the center.
