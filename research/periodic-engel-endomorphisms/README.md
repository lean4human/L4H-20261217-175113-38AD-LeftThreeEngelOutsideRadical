# Period bounds for cubic differences of endomorphisms

If an additive endomorphism $f$ satisfies $f^m=1$ and $(f-1)^3=0$, then $2m(f(x)-x)=0$ for every $x$. If $m$ is odd, already $m(f(x)-x)=0$. Lean also verifies the earlier $m^2$ bound. These are consequences of a more general ring identity and apply to the abelian layers used in the proposed involution reduction. [Kourovka Problem 17.11](https://arxiv.org/html/1401.0300v52#p816.1) · [Prior argument in issue #2](https://github.com/lean4human/L4H-20261217-175113-38AD-LeftThreeEngelOutsideRadical/issues/2#issuecomment-7874979242)

Writing $d=f-1$ and $c=\binom{m}{2}$ gives $md+cd^2=0$. Multiplication by $d$ gives $md^2=0$. Because $2c=m^2-m$, doubling the first equation gives $2md=0$. Multiplying it by $m$ also gives $m^2d=0$. When $m$ is odd, $m^2$ differs from $m$ by a multiple of $2m$, which gives the odd-period conclusion.

For a check at even period, take $f(x,y)=(x,x-y)$ on $(\mathbb Z/4\mathbb Z)^2$. Then $f^2=1$, and $d(x,y)=(0,x-2y)$, so $d^2(x,y)=(0,2x)$ and $d^3(x,y)=(0,0)$. The displacement at $(1,0)$ is $(0,1)$, and twice that value is $(0,2)$. The factor two in the general $2m$ bound is needed at $m=2$.

## Converse period bound

If $nd=0$ and $d^3=0$, Lean verifies $(1+d)^{2n}=1$. In the cubic expansion the linear term vanishes because $nd=0$. The quadratic coefficient is $n(2n-1)$ for $n>0$, and $nd^2=0$. The zeroth power is one when $n=0$.

For positive orders, let $m$ be the multiplicative order of $1+d$ and $n$ the additive order of $d$. Then $m$ divides $2n$ and $n$ divides $2m$. If $m$ is odd, Lean verifies $m=n$. The factors of two can occur in both directions. The example above has $(m,n)=(2,4)$. On $(mathbb Z/2mathbb Z)^3$, let $f(x,y,z)=(x+y,y+z,z)$. Its square sends $(x,y,z)$ to $(x+z,y,z)$. Its fourth power is the identity, and the additive order of $f-1$ is two, giving $(4,2)$. On $(mathbb Z/3mathbb Z)^2$, the map $f(x,y)=(x+y,y)$ gives $(3,3)$.

## Verification

Run `lean --trust=0 -DwarningAsError=true CubicEndomorphism.lean` with Lean 4.35.0 and Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The audits list only `propext`, `Classical.choice` and `Quot.sound`. The group-theoretic existence question in the frozen target remains open. Original files in this directory are available under CC BY 4.0. [Frozen target](../../lean/targets/proposition/Target.lean) · [License](https://creativecommons.org/licenses/by/4.0/)
