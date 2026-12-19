# A second construction by direct change of radius

Here are formulas for the potential and the state, involving only quadratures and the inverse of an increasing real function. They give a second affirmative answer to [PC-623](problem.json) with support in the fixed ball of radius $6145$. The different radii below refer to this construction alone.

## 1. Moving coordinates

Take $N=192$, $R=16N$, $a=\cos t$, and let $\eta$ be the even convolution cutoff in [the constants note](CONSTANTS.md). It is supported on $[-3,3]$, equals one on $[-2,2]$, has integral $5$, and $\|\eta^{(j)}\|_\infty\le 11^j$ for $0\le j\le4$. Define
$$
 \chi(z)=\eta(z)-\tfrac12\big(\eta(z-6)+\eta(z+6)\big),
 \qquad h(z)=\tfrac15\big(\eta(z-12)-\eta(z+12)\big).
$$
Both have zero integral on the line. Their integrals on the positive half-line are $0$ and $1$, respectively. The supports have disjoint interiors, with vanishing jets at the contact points.

For $y\ge0$ write $z=(y-R)/N$ and set
$$
 D(t,y)=8a\chi(z)+\frac{6a^2}{N}h(z),\qquad
 T(t,y)=y+D(t,y),\qquad J=T_y .
$$
At each time $T$ is a smooth diffeomorphism of the half-line. Indeed $|D_y|\le 88/N<1/2$ and $T$ is the identity for $|y-R|\ge15N$. The two separate spatial profiles let us prescribe the phase of the moving shell while leaving zero displacement near both ends.

For the reference amplitude take $f_0(y)=e^{-(y-R)^2/2}-e^{-(y+R)^2/2}$, positive on $y>0$. Keep $f=f_0$ until $y=32N$. From there continue $f$ by the logarithmic slope $p=(1-\theta)p_0-\theta$, where $p_0=f_0'/f_0$ and $\theta$ is a smooth nondecreasing cutoff equal to zero up to $32N$ and one from $32N+1$ on. Thus $f(y)=C e^{-y}$ on the exterior, for some $C>0$.

Define the real amplitude and phase at physical radius $r=T(t,y)$ by
$$
 A(t,T)=\frac{f(y)}{\sqrt{J}},\qquad
 \Phi(t,y)=S(t,T)=t-\frac12\int_y^\infty D_t(t,s)\,ds+\frac14 D(t,y)D_t(t,y).
 \tag{1}
$$
The state is $\psi(t,x)=A(t,r)e^{iS(t,r)}/r$ up to normalization.

## 2. Exact equation

Since the time dependence on each component of the support is a single scalar factor, $D D_{ty}=D_tD_y$ everywhere. Consequently $\Phi_y=JD_t/2$ and $2S_r(t,T)=D_t$. The identity $A(t,T)^2J=f^2$ proves the continuity equation $(A^2)_t+(2S_r A^2)_r=0$ by differentiating at fixed label $y$. In particular the velocity and the current agree even at the turning times.

The real part of the reduced radial Schrödinger equation requires $V=A_{rr}/A-S_t-S_r^2$. Use $\partial_r=J^{-1}\partial_y$ and $S_t(t,T)=\Phi_t-S_r(t,T)D_t$. This gives the promised formula, with $p=f'/f$ throughout,
$$
 \begin{aligned}
 V(t,T)={}&\frac{f''}{fJ^2}-\frac{2pJ_y}{J^3}
       -\frac{J_{yy}}{2J^3}+\frac{5J_y^2}{4J^4}\\
       &-1+\frac12\int_y^\infty D_{tt}(t,s)\,ds-\frac14 D D_{tt}.
 \end{aligned} \tag{2}
$$
Here the two contributions quadratic in $D_t$ cancel. All terms are $2\pi$-periodic and real.

## 3. Positivity and the support ball

For the Gaussian difference the exact identities are
$$
 p_0=-(y-R)+\frac{2R}{e^{2yR}-1},
 \qquad \frac{f_0''}{f_0}=(y-R)^2-1-\frac{4yR}{e^{2yR}-1}\ge (y-R)^2-3 .
$$

In $|y-R|\le N$, $D=8a$ and $J=1$. By the half-line integrals and the flat central part,
$$
 \int_y^\infty D_{tt}(t,s)\,ds=8a(y-R)-12(2a^2-1).
$$
Hence
$$
 V(t,T)=(y-R+2a)^2+4-\frac{4yR}{e^{2yR}-1}\ \ge\ 2.
$$
At fixed physical radius $r=R$ we have $y=R-8a$, so the difference of the values of $V$ at $t=0$ and $t=\pi/2$ exceeds $34$.

On $N\le |y-R|\le15N$ we have $y\ge N$ and $|p_0|\le16N$. Furthermore
$$
 \begin{aligned}
 &1/2\le J\le3/2,\qquad |J_y|\le8(11/N)^2,\qquad |J_{yy}|\le8(11/N)^3,\\
 &|D|,\,|D_{tt}|\le 8,\qquad \int_0^\infty |D_{tt}|\,ds\le80N+24 .
 \end{aligned}
$$
The last estimate uses $\int|\chi|=10$ and $\int|h|=2$. Discard the positive $J_y^2$ term. Formula (2) gives
$$
 V\ge \tfrac49(N^2-3)-256N\cdot8(11/N)^2
             -4\cdot8(11/N)^3-1-40N-12-16>7300 .
$$

For $|y-R|\ge15N$ both $D$ and the integral in (1) vanish since the total integral of each profile is zero. Then $V=f''/f-1$ is positive where $f=f_0$. Over the interpolation region $p_0\le-2$ and $p_0'=-1-R^2/\sinh^2(Ry)\ge-2$. Thus $p'\ge-2(1-\theta)$, $p^2\ge[1+(1-\theta)]^2$, and $V=p'+p^2-1\ge0$. For $r\ge32N+1$ we get $V=0$.

Near the origin $f_0/y$ and $f_0''/f_0$ are analytic in $y^2$ since $f_0$ is odd analytic with a simple zero. This extends both the solution and the potential smoothly through $x=0$. Smoothness, compact spatial support and periodicity bound every derivative of $V$. The normalization factor is $(4\pi\int_0^\infty f^2\,dy)^{-1/2}$. Outside the ball the normalized solution equals a positive constant times $e^{it-r}/r$, proving uniform spatial tightness. It is smooth, periodic and a strong solution in $L^2$. The frozen spectrum argument in [Section 5](PROOF.md) applies unchanged.

## 4. Arbitrary multiplicities by the same change of radius

With the notation and reference state from [the angular extension](MULTIPLICITY.md), fix $k>0$, $\lambda>0$, $c=k(k-1)$, $M=1+k+\lambda$ and $b=8\sqrt M$. Use $R=16N$, now with $N$ sufficiently large, and replace the displacement by
$$
 D=ba\chi(z)+(6M a^2/N) h(z).
$$
In (1) replace $t$ outside the integral by $\lambda t$. In (2) replace $-1$ by $-\lambda-c/T^2$. Use the angular reference amplitude and its exterior continuation with the transition moved to $[32N,32N+1]$. The two profiles are still disjoint so that (1) gives the exact current as before. In the core the resulting bound is
$$
 V\ge (y-R+ba/4)^2+6M-\lambda-1-2k+c(y^{-2}-T^{-2}) .
$$
Here the last contribution is $O(N^{-3})$, with all angular parameters fixed. On the buffer $J=1+O(N^{-1})$, $J_y=O(N^{-2})$, $J_{yy}=O(N^{-3})$, $|p|=O(N)$, and the absolute integral of $D_{tt}$ is $O(N)$. Since $f''/f\ge N^2-O(1)$ in this region, (2) gives $V\ge N^2-O(N)$. The static interior, angular regularity at zero, exterior estimates, and multiplicity count are as in the angular extension.

