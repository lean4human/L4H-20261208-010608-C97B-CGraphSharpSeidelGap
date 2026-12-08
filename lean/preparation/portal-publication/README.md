# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The sharp Seidel spectral gap for C-graphs (Manna–Mandal–Tura, Open Problem 14.5)

## Original statement

    Determine the largest interval about zero containing no Seidel eigenvalues other than the possible values $-1$ and $1$ for the C-graphs of Definition 2.3. The proposed sharp interval is $[-\sqrt{2},\sqrt{2}]$.
    
    1. For every positive block list $\alpha=(\alpha_1,\ldots,\alpha_m)$ of total size at least two, if $\lambda$ is a real eigenvalue of $S(C(\alpha))$ and $-\sqrt{2}\le\lambda\le\sqrt{2}$, then $\lambda=-1$ or $\lambda=1$.
    2. For each $\varepsilon>0$, show that some $k\ge 2$ and $\mu\in(\sqrt{2},\sqrt{2}+\varepsilon)$ give both $\mu$ and $-\mu$ as Seidel eigenvalues of the same C-graph $C(1,\ldots,1)$ with $2k$ singleton blocks.

## Source or original work

    Manna, Mandal and Tura, arXiv:2611.06981v1, Open Problem 14.5, first clause (p. 23), also discussed in §8 (p. 17) and summarized in Table 1 (p. 22). The authors ask for a C-graph analogue of the adjacency gap in Theorem 3.17. The explicit endpoints and the sharpness formulation come from the trureturing result. Spectral determination for cographs is the separate second clause of 14.5.

## Definitions and assumptions

    Let $m\ge 1$, $\alpha_i\in\mathbb Z_{>0}$, and $\sum_i\alpha_i\ge 2$. In Definition 2.3, $C(\alpha_1)$ is the edgeless graph on $\alpha_1$ vertices, and $C(\alpha_1,\ldots,\alpha_i)=\overline{C(\alpha_1,\ldots,\alpha_{i-1})\sqcup K_{\alpha_i}}$ for $i\ge 2$, where $K_{\alpha_i}$ is the complete graph and the bar complements the entire disjoint union. Both block-list parities and the permitted one-block graphs are included. The Seidel matrix is $S(G)=J-I-2A(G)$, with $J$ the all-ones matrix, $I$ the identity and $A(G)$ the adjacency matrix.
