# One explicit scale for the three-dimensional example

The proof of [PC-623](PROOF.md) only needs sufficiently large $N$. The following values suffice and avoid any limit in the construction itself.

Set $N=32768$ and $R=4N$. To specify $\eta$, start with the indicator of $[-5/2,5/2]$. Convolve with four copies of the uniform probability on $[-3/32,3/32]$ and once with the smooth probability density proportional to $\exp(-1/(1-64s^2))$ for $|s|<1/8$ and zero elsewhere. The total added support radius is $1/2$. This gives the required smooth cutoff. For $0\le j\le4$, differentiating one box per derivative gives
$$
         \|\eta^{(j)}\|_\infty\le (32/3)^j\le11^j
$$
because a differentiated box has that first factor as total variation. For $\theta$ in the exterior take the cumulative distribution of the same smooth density dilated by four and centered at $R+4N+1/2$.

For $0\le j\le3$ the formula for the velocity in parameter $a$ gives
$$
 \|\partial_r^j F\|_\infty
 \le N^{-j}11^j\big[8(j+1)+(24+44/N)11\big]
 \le 307(11/N)^j.
$$
The zeroth bound gives $|Y-r|\le307$. The first derivative bound is less than $1/8$, and the next two are less than $1/1000$. Thus the first variation along any part of the backward trajectory lies between $1/2$ and $2$, since $e^{1/8}<2$. The second variation is bounded by $2\cdot4/1000<1$, and the third by $2(8+6)/1000<1$, using the displayed variation equations in the main proof.

In the buffer, $N-307\le Y\le7N+307$ and $|Y-R|\ge N/2$. The term $2R/(e^{2RY}-1)\le1/Y$ gives $|p_0(Y)|\le4N$. Consequently
$$
 \frac{A_{rr}}A\ \ge\ (N^2/4-3)/4-8N-2.
$$
The time derivative of the phase has absolute value at most $12N+23\le13N$ and $|S_r|\le4+(12N+11)11/N\le147$. Combining these bounds gives
$$
                 V\ge (N^2/4-3)/4-21N-2-147^2>0 .
$$

For the exterior interpolation, $r\ge8N$ gives $p_0\le-4N+1/r\le-2$ and $p_0'=-1-R^2/\sinh^2(Rr)\ge-1-1/r^2\ge-2$. The core bound was already explicit. This verifies the entire example at the specified scale. There is no claim of a small barrier or of an optimized spatial radius. If a particular support ball centered at the origin is desired, the transformation
$$
  V(t,x)\mapsto h^2 V(h^2t,hx),\qquad
  \psi(t,x)\mapsto h^{3/2}\psi(h^2t,hx)
$$
with $h$ sufficiently large puts the support inside it while preserving normalization, periodicity with a rescaled period, and all boundedness properties.

