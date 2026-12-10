# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Unbounded additive error in the greedy wild-set algorithm (Anders et al., Question 7.5)

## Original statement

    Question 7.5 asks how many more edges Algorithm 5.10 can select than an optimal wild set. Prove the following precise strengthening.
    
    For every integer $r\ge 1$, there exists a finite connected simple graph $G$ with a surjective edge coloring $\gamma\colon E(G)\to\{1,2,3,4\}$ such that
    
    - the wild number $\operatorname{wld}(G)$ is $5r$.
    - Algorithm 5.10 has at least one output on $(G,\gamma)$.
    - every output $W$ on $(G,\gamma)$ has $|W|=6r$.
    
    The additive error is then $6r-5r=r$ for every legal tie choice, so it can exceed any prescribed bound.

## Source or original work

    Katie Anders, Briana Foster-Greenwood, Rebecca Garcia, and Naomi Krawzik, The Wild Number of an Edge-Colored Graph, arXiv:2508.06711v1 (2025). §7, Question 7.5, p. 21. Definitions in §1.1, pp. 1–2. Greedy selection and potential in §5.2, Algorithm 5.10 and Example 5.9, p. 15. Wheel example in Example 5.12 and Figure 9, pp. 17–18.

## Definitions and assumptions

    For a set of wild edges $W\subseteq E(G)$ and a color $c$, let $G_c^W$ be the spanning subgraph with edges $W\cup\gamma^{-1}(\{c\})$. The set $W$ is color-connecting if each $G_c^W$ is connected. The wild number $\operatorname{wld}(G)$ is the minimum size of a color-connecting set. Edge coloring may assign the same color to adjacent edges.
    
    Let $\kappa(H)$ denote the number of connected components of $H$. For an edge $e$, its dip at $W$ is
    
    $$
    \delta_W(e)=\sum_c\bigl(\kappa(G_c^W)-\kappa(G_c^{W\cup\{e\}})\bigr).
    $$
    
    The potential of $e$ is the list of values $\delta_{W\cup\{e\}}(f)$ for all $f\in E(G)$, sorted in nonincreasing order with repetitions. This counts each original edge, including edges whose dip is zero after contraction. Starting at $W=\varnothing$, the algorithm adds an unselected edge of maximum dip with lexicographically greatest potential among edges of that dip. All choices with the same maximal dip and potential are allowed. The algorithm returns $W$ once it is color-connecting.
