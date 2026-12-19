# Independent adversarial audit of PC-623

19 December 2026 UTC. I checked the written theorem against [the supplied problem](problem.json). I found no mathematical gap. This is a review of the analytic construction. I did not check a formal proof in Lean.

## The PDE and transport

Let $u=r\psi=Ae^{iS}$. Then $(iu_t+u_{rr})e^{-iS}$ has real and imaginary parts
$$
 A_{rr}-A S_t-A S_r^2,\qquad A_t+2A_r S_r+A S_{rr}.
$$
These are $VA$ and zero in the desired equation. The sign of $S_t$ agrees with the free exterior $e^{it-r}$, for which $iu_t=-u=-u_{rr}$. Away from the origin the radial conjugation cancels the entire first-order radial part of the Laplacian in three dimensions.

Writing $\sin 2t=2\cos t\sin t$ gives $2S_r=-\sin t\,[8\chi+(8d-44\cos t)\chi']$. Thus the parameter ODE is valid even where $\sin t=0$, without division by a vanishing time derivative. The inverse of the nonautonomous flow satisfies $Y_a=-Y_r F(a,r)$ by differentiating $Y(a,T_a(r))=r$. In particular the cumulative mass $M=\int_0^{Y(\cos t,r)} f^2$ obeys $M_t+2S_rM_r=0$. Differentiating in $r$ gives the imaginary equation including the Jacobian with the right exponent $1/2$. Periodicity is exact since the incoming and outgoing curves in parameter space retrace and $e^{iS}$ has the required period. No net transport through a cutoff surface has been presumed.

## Core, buffer and static region

For $x>0$ one has $f_0(x)=e^{-(x-R)^2/2}(1-e^{-2xR})$ and
$$
 f_0''(x)/f_0(x)=(x-R)^2-1-\delta(x),\qquad
 \delta(x)=4xR/(e^{2xR}-1)\in(0,2).
$$
The correction has negative sign in this formula. With $x=r-8a$ and $y=x-R$ the non-correction part of the potential is
$$
 y^2-1+21+4da-44a^2-16+16a^2
 =y^2+4+4ya+4a^2=(y+2a)^2+4 .
$$
Hence even a correction arbitrarily close to two is harmless. Along the entire backward characteristic the displacement in the core is at most eight, so for $N>8$ this linear translation remains in the flat part of the cutoff. At $r=R$ the potential changes with time, with the values at $a=1$ and $a=0$ separated by more than $34$. Thus the construction is genuinely time dependent.

For the buffer the product rule on $f_0(Y)\sqrt{Y_r}$ gives two equal contributions $p_0(Y)Y_{rr}$ and a cross-free Jacobian term $Y_{rrr}/(2Y_r)-Y_{rr}^2/(4Y_r^2)$. The variation equations as written hold with integration in either parameter direction. In particular the curvature contribution grows quadratically whereas the adverse time derivative grows at most linearly.

For the static extension the term arising from $\theta'$ in $p'$ is $-(p_0+1)\theta'\ge0$. With $h=1-\theta$ the lower estimate is $p'+p^2\ge -2h+(1+h)^2=1+h^2$. There is no negative layer near $h=0$. The constant multiplying the final exponential is positive by integration of a finite smooth slope. Near the origin $f_0(r)=2e^{-(r^2+R^2)/2}\sinh(rR)$ has a simple zero. Both quotients in the proof are even analytic, including $f_0''/f_0$ with limiting value $R^2-3$. Thus $V(t,0)=R^2-4$ and there is no point source in the radial conjugation. All spatial derivatives across the static joins agree because the smooth switches are constant on one side. Time periodicity plus compact support gives bounded derivatives individually in every order. The normalized tail estimate includes the radial Jacobian, leaving exactly an exponential in the cutoff radius.


## One entirely explicit choice of scale

As an extra check, choose $N=10^9$ and let $\eta$ be the convolution of $\mathbf1_{[-5/2,5/2]}$ with four normalized box kernels on $[-1/20,1/20]$ and a nonnegative smooth unit-integral mollifier supported in $[-1/4,1/4]$. The extra radius is $0.45$. Each box derivative has total variation $20$, so $\|\eta^{(j)}\|_\infty\le20^j$ for $0\le j\le4$. Direct differentiation of (2) gives
$$
 \|F\|_\infty\le508,\quad
 \|F_r\|_\infty\le10320/N,\quad
 \|F_{rr}\|_\infty\le209600/N^2,\quad
 \|F_{rrr}\|_\infty\le4256000/N^3.
$$
Here $|8d-44a|\le25N$ on the derivative supports. The first variation is in $[0.9999,1.0001]$ since the exponential exponent is at most $0.00001032$ in modulus. Inserting this into the second and third variation equations gives $|Y_{rr}|\le3\cdot10^5/N^2$ and $|Y_{rrr}|\le10^7/N^3$. In the buffer $|Y-r|\le508$ and $|p_0(Y)|\le4N$. Thus $A_{rr}/A\ge0.99N^2$ by (4), while $|S_t|\le12N+23$ and $S_r^2\le254^2$. For the exterior log-slope, $p_0'=-1-4R^2 e^{-2rR}/(1-e^{-2rR})^2\ge-2$ when $r\ge8N$. These constants provide independent sufficient margins for every region. Such a large $N$ is unnecessary for an existence proof. It also explains why this does not fall into a small height-radius or weak-drive regime.


## Addendum on the extensions

I also checked §5 of the main proof against [Soffer, §14.2](https://arxiv.org/pdf/2408.14269#page=58). The absence of point spectrum for each frozen field addresses the broader formulation there. The rotating frame of each positive-energy radial system has integrable coefficient, so its solution converges and a nonzero initial value at any exterior radius has nonzero limiting norm. Complex sine and cosine coefficients still give a strictly positive mean squared amplitude over a period. The energy and zero-gradient arguments cover nonpositive eigenvalues. This reasoning also works with any real inverse-square coefficient in the higher-dimensional exterior after taking its absolute value in the norm estimate.

In [MULTIPLICITY](MULTIPLICITY.md), the angular coefficient is $\ell(\ell+n-2)+\nu(\nu-1)=k(k-1)$, including $-1/4$ in the two-dimensional $s$ wave. The reduced regular function after undoing the radial weight has an even analytic factor times the homogeneous harmonic. The apparent odd terms in (2) cancel since $(r-R)^2+2rR(1-\tanh Rr)=r^2+R^2-2rR\tanh Rr$. The free integral gives $\phi''-\lambda\phi=-(2k/r)\phi'$ by integration by parts for every $k>0$. Its large-$r$ estimate also holds for $k<1$ by domination by $2^{k-1}u^{k-1}e^{-\kappa u}$. I obtain the same positive log-slope interpolation and the same core square using $b^2=64M$. The phase is indeed $e^{2\pi i\lambda}$. The unbounded finite multiplicity as the chosen degree varies applies in dimensions at least three. In dimension two the degree-$\ell$ span has dimension two for $\ell>0$, consistent with the theorem statement.

The smaller explicit scale in [CONSTANTS](CONSTANTS.md) also works. The four box widths and last mollifier give added radius exactly $1/2$. The total variation of one normalized box derivative is $32/3$, and the derivative bounds $307(11/N)^j$ imply the displayed first through third variation estimates. The lower curvature bound remains larger than the phase costs at $N=32768$. I found no new obstruction.

