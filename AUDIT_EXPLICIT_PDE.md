# Independent check of the direct radial map

19 December 2026 UTC. I checked [the second proof](EXPLICIT.md) separately from the original velocity-flow construction. The change of radius, all signs, the explicit scale, and the angular extension pass this review.

## Phase and current

The half-line consists of all five translated cutoff supports together with static regions. The support endpoints only touch at points where the entire profile jets vanish. On the interior of any component $D(t,y)=g(t)w(y)$, so $D D_{ty}=D_t D_y$ without dividing by any of the factors. In particular this identity remains true when $g(t)=0$. The half-line integral from $y$ to infinity need not remain in that component. Its derivative at the lower endpoint nevertheless uses only the displayed local $D_t$. The derivative of the quadratic endpoint term then gives $D_tD_y/2$. Thus $\Phi_y=JD_t/2$ and $S_r=D_t/2$ exactly. Conservation of the reduced radial mass follows from $A^2 J=f^2$.

For an independent calculation write $L=J_y$ and $K=J_{yy}$. At fixed $t$ the derivative of $\log A$ in $y$ is $p-L/(2J)$. Consequently
$$
 \frac{A_{rr}}A=
 \frac{p'-K/(2J)+L^2/(2J^2)+(p-L/(2J))^2}{J^2}
                   -\frac{(p-L/(2J))L}{J^3}.
$$
This expands to the four spatial terms of (2). Also $S_t+S_r^2=\Phi_t-D_t^2/4$, giving cancellation of the two squared-velocity terms. This check uses fixed physical radius in the Schrödinger equation.

## Constants and joins

On the positive side of the centered coordinate the central profile contributes $5/2$ to the integral of $\chi$, precisely canceled by the right neighbor. The positive part of $h$ integrates to one. In the core the rightward integral of $D_{tt}$ is therefore $8a(y-R)-12(2a^2-1)$. Combining with $-D D_{tt}/4$ gives the displayed square and leaves the reflected Gaussian correction bounded by two. Throughout the entire buffer the factor $|2p|/J^3$ is at most $256N$. The third derivative coefficient is bounded by four, and the absolute integral term costs at most $40N+12$. My exact lower bound from the stated constants is $1633000141/221184>7300$. Monotonicity and identity of the map on the static regions ensure that the radius bound is in physical coordinates. At the left end, both profiles have zero full integral so the phase has no additional term there. The static argument in [the main proof](PROOF.md) applies directly.

For the angular extension, the core terms after removing the static constant and the centrifugal contribution combine as
$$
 d^2+\tfrac12(ba d-12M(2a^2-1))+(ba)^2/4
       =(d+ba/4)^2+6M,\qquad d=y-R .
$$
In the buffer both $y$ and $T$ are bounded below by a fixed positive multiple of $N$ when the angular parameters are held fixed. Thus the centrifugal comparison and the $O(N)$ loss against the $N^2$ lower bound are valid. This gives the multiplicity conclusion with the same qualifications as [the angular proof](MULTIPLICITY.md).

## Local checks

I reran [direct_map.py](direct_map.py) independently. Its symbolic and rational tests passed. In [ExplicitPDE.lean](ExplicitPDE.lean) I also checked five finite lemmas for the two phase identities, curvature formula, square completion and exact buffer lower bound at $N=192$. [The Lean log](explicit-lean-pde.log) lists only the usual propositional extensionality, choice and quotient principles. These lemmas are local algebra and inequalities, without a formalization of the analytic Schrödinger theorem.

