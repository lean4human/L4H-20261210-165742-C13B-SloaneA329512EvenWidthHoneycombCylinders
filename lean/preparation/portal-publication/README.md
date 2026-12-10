# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sloane’s Generating-Function Conjecture for Even-Width Honeycomb Cylinders

## Original statement

    Write the vertices of the planar honeycomb graph as $A(i,j)$ and $B(i,j)$ for $i,j\in\mathbb{Z}$. The neighbors of $A(i,j)$ are $B(i,j)$, $B(i-1,j)$ and $B(i,j-1)$.
    
    For each integer $n\ge 1$, form the cylinder graph by identifying vertices under all integer powers of the translation $(i,j)\mapsto(i+n,j+n)$, preserving the labels $A$ and $B$. Two classes are adjacent if some representatives are adjacent. This is the cylinder obtained by rolling up a strip of width $2n$ hexagons cut perpendicular to the grid lines. For each integer $m\ge 0$, let $c_n(m)$ count the vertices at shortest-path distance exactly $m$ from the class of $A(0,0)$, including the base vertex at $m=0$.
    
    Prove the following conjectured identity for the ordinary generating function of every row.
    
    $$G_n(x)=\sum_{m\ge 0}c_n(m)x^m=\frac{1}{1-x}\left(1+2x+\frac{3x^2(1-x^{2n-2})}{1-x}-(n-2)x^{2n}-(n-1)x^{2n+1}\right)$$.

## Source or original work

    N. J. A. Sloane, The On-Line Encyclopedia of Integer Sequences, A329512 (2019), revision 40 (5 November 2025), FORMULA, opening two paragraphs. NAME and COMMENTS specify the graph and seam.

## Definitions and assumptions

    The identity is in the formal power series ring $\mathbb{Z}[[x]]$. The factor $1-x$ is a unit, so Lean states the equivalent identity after multiplication by $(1-x)^2$. The coefficient $n-2$ is computed in $\mathbb{Z}$, including at $n=1$.
