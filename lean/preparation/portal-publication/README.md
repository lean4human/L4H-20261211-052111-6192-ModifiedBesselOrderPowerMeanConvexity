# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Power-mean convexity and concavity in the order of the modified Bessel function

## Original statement

    For each fixed $u>0$ and arbitrary real $p,q$, classify the convexity and concavity of the order map $\nu\mapsto K_\nu(u)$ on $(0,\infty)$ with respect to the weighted power means. Establish the following necessary and sufficient conditions using the integral threshold $B_u(q)$ defined below.
    
    $$
    \begin{aligned}
    (p,q)\text{-convexity}\quad &\Longleftrightarrow\quad
    (q=0\ \land\ p\le 1)\ \lor\ (q>0\ \land\ p\le B_u(q)),\\
    (p,q)\text{-concavity}\quad &\Longleftrightarrow\quad q\le 0\ \land\ p\ge 2.
    \end{aligned}
    $$

## Source or original work

    Árpád Baricz, Saminathan Ponnusamy and Matti Vuorinen, Functional inequalities for modified Bessel functions, Expositiones Mathematicae, volume 29, issue 4, 2011, pages 399–414. Question Five in Section Five on printed page twelve of the second arXiv version. The Bessel integral is in Equation Three on printed page two. The weighted means and the convexity inequality are in Section Three on printed page seven.

## Definitions and assumptions

    For $u>0$, write the modified Bessel function of the second kind in its integral form.
    
    $$
    A_u(t)=e^{-u\cosh t},\qquad
    K_\nu(u)=\int_0^\infty A_u(t)\cosh(\nu t)\,dt.
    $$
    
    For $x,y>0$, $\lambda\in[0,1]$ and $r\in\mathbb R$, the weighted power mean is
    
    $$
    M_r^\lambda(x,y)=
    \begin{cases}
    \bigl(\lambda x^r+(1-\lambda)y^r\bigr)^{1/r},&r\ne 0,\\
    x^\lambda y^{1-\lambda},&r=0.
    \end{cases}
    $$
    
    The order map is $(p,q)$-convex if the following holds for every $x,y>0$ and every $\lambda\in[0,1]$. For $(p,q)$-concavity the inequality is reversed.
    
    $$
    K_{M_p^\lambda(x,y)}(u)\le M_q^\lambda\bigl(K_x(u),K_y(u)\bigr).
    $$
    
    For positive orders define the normalized moments $m_u(\nu)$ and $v_u(\nu)$ as below. For $q>0$, use them to define the threshold $B_u(q)$.
    
    $$
    \begin{aligned}
    m_u(\nu)&=\frac{\int_0^\infty t A_u(t)\sinh(\nu t)\,dt}{K_\nu(u)},\\
    v_u(\nu)&=\frac{\int_0^\infty t^2 A_u(t)\cosh(\nu t)\,dt}{K_\nu(u)}-m_u(\nu)^2,\\
    B_u(q)&=\inf_{\nu>0}\left(1+\nu\left(\frac{v_u(\nu)}{m_u(\nu)}+q\,m_u(\nu)\right)\right).
    \end{aligned}
    $$
