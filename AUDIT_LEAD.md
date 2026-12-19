# Independent checks against the original question

For [PC-623](problem.json), the quantifiers allow one potential and one initial state. The potential may have an arbitrarily large finite height and a large fixed support ball. The wave need only be tight. An everywhere-positive exterior modulus depending on $r$ is compatible with this. I checked the statement against [AIM 445](https://github.com/MColbrook/AIM/blob/main/problems/445-positive-time-dependent-potential-localization.md) and [Soffer §14.2](https://arxiv.org/pdf/2408.14269#page=58), and the distinct sufficient exclusions in [#26](https://github.com/OpenRSI-Foundation/physics-commons/issues/26), [#961](https://github.com/OpenRSI-Foundation/physics-commons/issues/961) and [#2500](https://github.com/OpenRSI-Foundation/physics-commons/issues/2500). The example is periodic and its height times radius squared is large. It does not involve separating pulses or slow intervals.

## Independent derivation of the signs

In the [flow proof](PROOF.md), write $p=f'/f$ and $j=Y_r$. The radial logarithmic derivative of the modulus is $pj+j_r/(2j)$. Differentiation and squaring gives
$$
 (p'+p^2)j^2+2pj_r+j_{rr}/(2j)-j_r^2/(4j^2).
$$
The exact probability current of the reconstructed radial state is $2S_r f(Y)^2Y_r$. Its flux cancels the time derivative of the mass up to $r$ because $Y_t+2S_rY_r=0$. The real residual in the region of constant velocity is
$$
 (r-8a-R)^2-1-\delta-1+4a(r-R)-22(2a^2-1)-16(1-a^2)
 =(r-R-6a)^2+4-\delta,
$$
where $0<\delta=4(r-8a)R/(\exp(2(r-8a)R)-1)<2$. This checks the second harmonic, the direction of translation, the factor two in the velocity and the sign of the reconstructed potential.

## Quantitative margins and ends

For [the explicit flow scale](CONSTANTS.md), the upper bound on $|F_r|$ is $3377/32768<1/8$. The same estimate for $F_{rr}$ gives $37147/32768^2<1/1000$ and for $F_{rrr}$ gives $408617/32768^3<1/1000$. Applying the first variation estimate to each source in the next two equations yields the stated bounds with room to spare. In particular the buffer cannot cross the origin or the start of the exterior interpolation. The bound $S_r^2\le147^2$ includes the term from differentiating the cutoff. The sign of the slope derivative in the exterior is favorable, since the less negative slope is entered as the cutoff increases. The free decaying exterior obeys $i\partial_t(r\psi)=-r\psi=-\partial_r^2(r\psi)$.

The odd difference vanishes linearly at zero, so division by $r$ leaves a regular radial wave without a point source. For the frozen Hamiltonians the rotation argument works for complex amplitudes too. Their mean squared sinusoidal combination has a positive limit over a full cycle if the limiting vector is nonzero. Since radial projection is bounded on $L^2$, this rules out every nonzero positive-energy component independently.

## Angular extension

In [the angular proof](MULTIPLICITY.md), the coefficient after radial conjugation is $k(k-1)$. At $k=1/2$ the free integral is still locally integrable at its lower endpoint. Integrating the derivative of $(s^2-1)^k e^{-\sqrt{\lambda}rs}$ produces the claimed radial identity with no boundary terms. At zero, after factoring out the harmonic polynomial, the remaining factor has even Taylor series in $r$. This eliminates the apparent singularity of the centrifugal term in the potential. The limits of $p_*$ and $p_*'$ suffice for switching at large radius, including arbitrarily small fixed $\lambda>0$. The lifting yields a full multiplet for the same radial field, with no implication of infinitely many multiplets for one field.

I obtained a separate [direct construction](EXPLICIT.md) using a prescribed change of radius. The explicit field there uses different constants and the same translating core. [Symbolic checks](direct_map.py) differentiate the solution in physical coordinates, including the derivative of the moving label at fixed physical position. The analytic construction does not depend on a numerical integration or a formal checker.

