# Localization by a smooth nonnegative periodic potential

**Answer to [PC-623](https://openrsi.foundation/openrsi-physics/#commons/p/PC-623).** Yes. There is a smooth real radial potential $V\ge0$ in three dimensions, periodic in $t$ with period $2\pi$ and supported in one fixed ball, and a smooth normalized solution of
$$
                     i\partial_t\psi=(-\Delta+V)\psi
$$
of that same period. Outside the ball the solution is a constant times $e^{it-|x|}/|x|$. In particular every space-time derivative of $V$ is uniformly bounded and the orbit is uniformly tight.

The construction starts with a translating Gaussian on the reduced radial line. Its phase contains a second temporal harmonic chosen to leave a positive potential throughout the translating region. Cutting off this phase in space also cuts off the transport of probability. Using $\cos t$ as transport parameter makes the resulting density exactly periodic. The cutoff occurs deep in the Gaussian tail, where the positive curvature divided by amplitude dominates its errors. Two static modifications ensure regularity at zero and a free tail at infinity.

## 1. Phase and probability transport

Write $r=|x|$ and take
$$
                   r\psi(t,x)=A(t,r)e^{iS(t,r)}
$$
up to a constant normalization. For $r>0$, the radial equation is the one-dimensional equation for $r\psi$. Substitution gives exactly
$$
 (A^2)_t+\partial_r(2S_r A^2)=0,\qquad
 V=\frac{A_{rr}}{A}-S_t-S_r^2.                                      \tag{1}
$$

Fix a smooth function $\eta$ equal to one for $|s|\le2$ and zero for $|s|\ge3$, taking values in $[0,1]$. For a large number $N$ put $R=4N$, $d=r-R$, $\chi(r)=\eta(d/N)$. Set
$$
 S(t,r)=t+\chi(r)\big[-4d\sin t+11\sin(2t)\big],\qquad a=\cos t .
$$
The velocity has the form
$$
 2S_r=\dot a\,F(a,r),\qquad
 F(a,r)=8\chi(r)+(8d-44a)\chi'(r).                                 \tag{2}
$$
Let $T_a$ be the flow from parameter $0$ to parameter $a$ of $dr/da=F(a,r)$, and put $Y(a,\cdot)=T_a^{-1}$. These are smooth increasing diffeomorphisms of the half-line for $-1\le a\le1$, equal to the identity when $|d|\ge3N$. For any smooth positive amplitude $f$ on $r>0$ put
$$
                A(t,r)=f(Y(a,r))\sqrt{Y_r(a,r)} .                  \tag{3}
$$
Indeed $Y_a+F Y_r=0$, so differentiating $\int_0^{Y(a,r)} f(s)^2\,ds$ first in $r$ and then along the time-dependent transport gives the first equation of (1). The integral of $A^2$ on the half-line is constant by change of variables. Both $A$ and $e^{iS}$ are periodic. The parameter flow in (2) is used in both directions, including at the turning points where $\dot a=0$.

## 2. The reference amplitude

Up to radius $R+4N$ use the odd Gaussian difference
$$
 f_0(r)=e^{-(r-R)^2/2}-e^{-(r+R)^2/2}.
$$
It is positive for $r>0$. Its curvature and logarithmic slope are
$$
 \frac{f_0''(r)}{f_0(r)}
       =(r-R)^2-1-\frac{4rR}{e^{2rR}-1}\ \ge\ (r-R)^2-3,\qquad
 p_0(r)=\frac{f_0'(r)}{f_0(r)}=-(r-R)+\frac{2R}{e^{2rR}-1}.          \tag{4}
$$
Extend $f=f_0$ smoothly beyond $R+4N$ as follows. Throughout that exterior interval $p_0\le-2$ and $p_0'\ge-2$ for all large $N$, directly from the formula. Choose a smooth nondecreasing $\theta$ equal to zero up to $R+4N$ and one from $R+4N+1$ onward. Continue $f$ by its logarithmic slope
$$
 p=(1-\theta)p_0-\theta .
$$
Since $p'\ge-2(1-\theta)$ and $p^2\ge [1+(1-\theta)]^2$, we have $f''/f=p'+p^2\ge1$ there. Beyond $R+4N+1$, $f$ is exactly a positive constant times $e^{-r}$.

## 3. Positivity in three regions

**Core, $|d|\le N$.** For $N>8$, the whole backward trajectory from any such $r$ stays in $|d|\le2N$. Here $Y=r-8a$, $Y_r=1$ and $A=f_0(r-8a)$. With $y=d-8a$, the phase satisfies
$$
 S_t=1-4da+22(2a^2-1),\qquad S_r^2=16(1-a^2).
$$
Thus the exact potential in (1) is
$$
 V=(y+2a)^2+4-
       \frac{4(r-8a)R}{e^{2(r-8a)R}-1}\ \ge\ (y+2a)^2+2.            \tag{5}
$$
The quadratic is a translated attractive force toward a moving center, while the scalar potential stays positive.

**Buffer, $N\le |d|\le3N$.** For $0\le j\le3$,
$\|\partial_r^j F\|_\infty\le C_j N^{-j}$, with constants depending only on $\eta$. Integrating the flow backwards over parameter length at most one gives
$$
 |Y-r|\le C,\qquad Y_r=1+O(N^{-1}),\qquad
 Y_{rr}=O(N^{-2}),\qquad Y_{rrr}=O(N^{-3}).                          \tag{6}
$$
For clarity the first variation solves $J'=F_r J$ with starting value one. The second and third variations have the same linear coefficient and respective sources $F_{rr}J^2$ and $F_{rrr}J^3+3F_{rr}J J_2$, where $J_2$ denotes the second variation. Both start at zero. This proves the uniform bounds in (6).

Here $Y\ge N-C$, $|Y-R|\ge N-C$ and $Y<R+4N$ for large $N$. In particular $|p_0(Y)|=O(N)$. Differentiating (3) twice yields
$$
 \frac{A_{rr}}{A}
  =\frac{f_0''(Y)}{f_0(Y)}Y_r^2+2p_0(Y)Y_{rr}
      +\frac{Y_{rrr}}{2Y_r}-\frac{Y_{rr}^2}{4Y_r^2}.
$$
By (4) and (6) the right side is bounded below by $N^2-O(N)$, whereas $|S_t|=O(N)$ and $S_r^2=O(1)$. This proves strict positivity on the whole buffer for some fixed sufficiently large $N$.

**Static regions, $|d|\ge3N$.** Here $S=t$, $A=f(r)$ and $V=f''/f-1$. Formula (4) and the extension in Section 2 give $V\ge0$, with $V=0$ beyond $R+4N+1$.

## 4. Smoothness, normalization and tightness

Near zero, $f_0(r)/r$ is an even analytic function, positive at zero, because $f_0$ is odd analytic with nonzero first derivative. The same parity argument gives an even analytic extension of $f_0''/f_0$. These functions are analytic in $r^2$ near zero, hence smooth in $x$. The equation on $r>0$ extends there by continuity. Everywhere else smoothness follows directly from (1) and (3). Periodicity and fixed compact support now give all the required uniform derivative bounds for $V$.

The unnormalized squared norm is $4\pi\int_0^\infty f(r)^2\,dr$, finite and strictly positive. Divide by its square root. The resulting periodic state is in $C^1(\mathbb R;L^2)\cap C(\mathbb R;H^2)$ by its smoothness and explicit tail. It is therefore the Schrödinger evolution with initial value $\psi(0)$, also by uniqueness from the usual squared-norm identity for the difference. Its mass beyond any $L\ge R+4N+1$ is a fixed constant times $e^{-2L}$, independently of $t$. This concludes the construction.

## 5. Frozen Hamiltonians

This example also has empty point spectrum at every frozen time, as in the broader question in [Soffer, Section 14.2](https://arxiv.org/pdf/2408.14269#page=58). Here is a direct check. The energy form excludes negative eigenvalues. A zero eigenfunction would have zero gradient, so would vanish by square integrability. At a positive energy $k^2$ each spherical harmonic component of degree $\ell$, multiplied by $r$, would solve on the exterior
$$
                 u''+k^2u=\ell(\ell+1)r^{-2}u,\qquad
                 u\in L^2(dr).
$$
In the first-order system for $(u,u'/k)$ remove the free rotation. The remaining coefficient has norm at most $\ell(\ell+1)/(kr^2)$, integrable near infinity. The transformed vector is bounded by Gronwall and therefore converges. If nonzero at one exterior radius its norm stays bounded away from zero by the same inequality in reverse. In that case $u$ would be a nonzero sinusoidal combination plus $o(1)$ at infinity, incompatible with square integrability. Thus every component vanishes on the exterior, and then for all $r>0$ by uniqueness in its radial ordinary differential equation.

The example consequently has a localized periodic orbit although freezing the field at any time gives no eigenstate at all. At the shell center $r=R$ the potentials at $t=0$ and $t=\pi/2$ differ by more than $34$ by (5). The construction uses a genuinely time-varying barrier.

