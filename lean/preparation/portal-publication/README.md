# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do Hellinger balls always have a majorization minimizer?

## Original statement

    For every positive integer $d$, every center $p\in\mathcal P_d$, and every real radius $\varepsilon>0$, does the closed ball
    $$
    B_\varepsilon^H(p)=\{q\in\mathcal P_d:H(p,q)\le\varepsilon\}
    $$
    contain a vector $r\in B_\varepsilon^H(p)$ such that $r\prec q$ for every $q\in B_\varepsilon^H(p)$?

## Source or original work

    Eric P. Hanson posed the Hellinger distance question in Chapter Eight, Question One, of his 2020 University of Cambridge doctoral thesis, Entropic Continuity Bounds & Eventually Entanglement-Breaking Channels. See printed page 171, PDF page 187.

## Definitions and assumptions

    The probability simplex is $\mathcal P_d=\{x\in\mathbb R^d:x_i\ge 0\text{ for all }i,\ \sum_{i=1}^d x_i=1\}$. Use the normalized Hellinger distance
    $$
    H(p,q)=\sqrt{\frac12\sum_{i=1}^d\bigl(\sqrt{p_i}-\sqrt{q_i}\bigr)^2}.
    $$
    For a vector $x$, write $x_i^\downarrow$ for its $i$th largest coordinate, counting multiplicity. Write $r\prec q$ when
    $$
    \sum_{i=1}^k r_i^\downarrow\le\sum_{i=1}^k q_i^\downarrow\quad(1\le k<d),
    \qquad
    \sum_{i=1}^d r_i^\downarrow=\sum_{i=1}^d q_i^\downarrow.
    $$
