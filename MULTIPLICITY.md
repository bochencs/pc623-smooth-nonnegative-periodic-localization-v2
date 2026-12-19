# Quasienergy, dimension and multiplicity

This extension of the [three-dimensional construction](PROOF.md) uses a single angular momentum sector to produce arbitrarily high multiplicities. It also allows any prescribed positive exterior decay exponent, including nonintegral Floquet shifts.

**Theorem.** Fix an integer $n\ge2$, a spherical harmonic degree $\ell\ge0$, and a real number $\lambda>0$. There is a smooth real nonnegative radial potential on $\mathbb R^n$, $2\pi$-periodic in time and supported in one fixed ball, such that the evolution from $0$ to $2\pi$ has eigenvalue $e^{2\pi i\lambda}$ on a subspace of dimension at least the dimension of the degree-$\ell$ spherical harmonics. The solutions in this subspace are exponentially localized, with exterior radial factor asymptotic to a nonzero multiple of $e^{-\sqrt\lambda\,r}r^{-(n-1)/2}$. For $n=1$ an even potential and odd state give the same statement with multiplicity one.

In three dimensions this gives at least $2\ell+1$ independent states, in particular with a common exact period if $\lambda$ is an integer. The potential can depend on the degree and on $\lambda$. Taking $\ell$ to infinity does not assert infinite multiplicity for one fixed drive.

## 1. Reduced equation

Let $H_\ell$ be a spherical harmonic on the unit sphere, $r=|x|$, and set
$$
 \nu=(n-1)/2,\qquad k=\ell+\nu,\qquad c=k(k-1).
$$
In one dimension take $\ell=1$, $\nu=0$ and use $\operatorname{sgn}(x)$ in place of the spherical harmonic. In every case $k>0$. The reduced form
$$
 \psi=r^{-\nu} H_\ell(x/r)\, A(t,r)e^{i S(t,r)}
$$
has radial squared norm proportional to $\int_0^\infty A^2\,dr$. The standard polar Laplacian gives the reduced operator $-\partial_r^2+c/r^2+V$. Consequently the transport equation stays unchanged, and the potential becomes
$$
              V=A_{rr}/A-c/r^2-S_t-S_r^2.                         \tag{1}
$$

Use the same cutoff $\chi(r)=\eta((r-R)/N)$ with $R=4N$ and $d=r-R$ as in the main proof. Write $M=1+k+\lambda$, $b=8\sqrt M$ and $a=\cos t$. Choose
$$
 S=\lambda t+\chi(r)\big[-(b/2)d\sin t+11M\sin(2t)\big],\qquad
 F=b\chi+(bd-44Ma)\chi'.
$$
Then $2S_r=\dot a F$. The same inverse flow $Y$ for $F$ and $A=f(Y)\sqrt{Y_r}$ ensure exact transport. All constants below may depend on $k,\lambda$ and the cutoff, which are held fixed as $N$ increases.

## 2. A regular reference state and a free exterior

Up to $R+4N$ take
$$
 f_0(r)=r^k e^{-(r^2+R^2)/2}\cosh(Rr).
$$
Direct differentiation gives
$$
 \begin{aligned}
 p_0(r)&=f_0'(r)/f_0(r)=k/r-r+R\tanh(Rr),\\
 f_0''(r)/f_0(r)-c/r^2
   &=(r-R)^2-1-2k+2rR(1-\tanh(Rr))
                   +2kR\tanh(Rr)/r \\
   &\ge (r-R)^2-1-2k .
 \end{aligned}                                                       \tag{2}
$$
The expression on the second line extends as an even analytic function at zero. Also $r^{-\nu} f_0(r) H_\ell(x/r)$ is a homogeneous harmonic polynomial times an even analytic radial factor. This verifies regularity there, including in odd spatial parity when $n=1$.

Set $\kappa=\sqrt\lambda$ and define for $r>0$
$$
 \phi(r)=\int_1^\infty e^{-\kappa r s}(s^2-1)^{k-1}\,ds,\qquad
 f_*(r)=r^k\phi(r).
$$
Convergence holds even for $0<k<1$. Integration by parts in $s$ using $(s^2-1)^k$ gives $\phi''-\lambda\phi=-(2k/r)\phi'$. Hence
$$
       f_*''/f_*=\lambda+c/r^2,\qquad
       f_*(r)\sim C_{k,\lambda} e^{-\kappa r}
$$
with $C_{k,\lambda}>0$. The asymptotic follows on substituting $s=1+u/r$ and applying dominated convergence to
$e^{-\kappa u}u^{k-1}(2+u/r)^{k-1}$ for $r\ge1$. The same calculation with an extra factor $s$ gives $\phi'/\phi\to-\kappa$. Thus $p_*=f_*'/f_*\to-\kappa$ and $p_*'=\lambda+c/r^2-p_*^2\to0$.

On $r\ge R+4N$ continue $f=f_0$ with logarithmic slope $p=(1-\theta)p_0+\theta p_*$ for the same nondecreasing cutoff $\theta$ transitioning in $[R+4N,R+4N+1]$. Here $p_0\le-4N+O(1)$ and $p_0'\ge-2$ for large $N$, whereas $p_*\le-\kappa/2$, $p_*'\le1$. Hence $p_*-p_0\ge3/\kappa$ when $N$ is sufficiently large. It follows that
$$
 \begin{aligned}
 p'-p_*'&=(1-\theta)(p_0'-p_*')+\theta'(p_*-p_0)
                                      \ge -3(1-\theta),\\
 p^2-p_*^2&=(1-\theta)(p_*-p_0)(-p-p_*)\ge3(1-\theta).
 \end{aligned}
$$
This gives $f''/f\ge\lambda+c/r^2$, with equality once $f$ is a constant multiple of $f_*$.

## 3. Bounds through the motion

In $|d|\le N$ we have $Y=r-ba$, $A=f_0(Y)$ and $y=Y-R=d-ba$. Completing the square gives
$$
 y^2-S_t-S_r^2=(y+ba/4)^2+6M-\lambda .
$$
Equations (1) and (2) therefore give the uniform bound
$$
 V\ \ge\ (y+ba/4)^2+6M-\lambda-1-2k + c(Y^{-2}-r^{-2}).
$$
The last term is $O(N^{-3})$ because $|Y-r|\le b$ and $r\ge3N$. The constant term $6M-\lambda-1-2k$ is positive.

For $N\le|d|\le3N$ all flow estimates in Section 3 of the [main proof](PROOF.md) still hold, with fixed new constants. Here $|p_0(Y)|=O(N)$, $|Y-R|\ge N-O(1)$, and both $Y$ and $r$ are bounded below by $N-O(1)$. Thus $A_{rr}/A\ge N^2-O(N)$ and $V>0$ for large $N$. In $|d|\ge3N$ the transport is static, so (2) and the exterior interpolation give $V\ge0$ all the way to the free exterior.

All terms in (1) are periodic, smooth and independent of the harmonic chosen in degree $\ell$. The regularity checks at the origin apply because transport and the cutoff phase correction vanish there. The exact exterior formula gives spatial tightness and smooth square-integrable solutions after normalization. Orthogonal harmonics remain orthogonal with the same radial norm. Finally $A$ is periodic and $S(t+2\pi,r)-S(t,r)=2\pi\lambda$. This proves the claim.

