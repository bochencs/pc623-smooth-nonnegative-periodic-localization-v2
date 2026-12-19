# Reproduction and scope of checks

19 December 2026 UTC. All tests here were run locally. The analytic [proof](PROOF.md) stands independently of the checks.

## Symbolic identities and rational bounds

Run in this directory with Python 3.12 and SymPy 1.14.

~~~sh
python -B -W error checks.py
~~~

[Source](checks.py) and [run log](CHECKS.log). Ten identities verify the radial Schrödinger equation, continuity with the Jacobian factor, the transformed curvature, the phase velocity and square completion, the Gaussian reflection correction and four angular and exterior formulas. The remaining tests use rational bounds for the cutoff derivatives, the variational equations and the explicit margin. The lower bound for the potential throughout the buffer at $N=32768$ is $265596497/4$.

## Flow diagnostics

Run with NumPy 2.5.5 and SciPy 1.18.1.

~~~sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 python -B -W error flow_test.py
~~~

[Source](flow_test.py) and [run log](FLOW.log). This test uses a smooth logistic cutoff with flat ends at scales 256 and 1024. It samples the core and both transition regions. In addition to composing the forward and inverse flows and checking the Jacobian product, it compares the constructed potential with
$$
        i\,\partial_t U+\partial_r^2 U+(\partial_r U)^2,\qquad
        U=\log A+iS,
$$
using fourth-order finite differences on $U$. This avoids evaluating underflowed amplitudes directly. In 2,674 point-time samples the largest discrepancy divided by $1+|V|$ was below $4\cdot10^{-9}$. The largest round-trip displacement was below $1.4\cdot10^{-12}$. This is a finite numerical check at smaller illustrative scales. The rigorous [choice of constants](CONSTANTS.md) uses a separate convolution cutoff.

## Lean

Use Lean 4.35.0 and a Mathlib checkout at revision 56a005855ea17e0b0958f73ec801ae140b0a1679. From a prepared Mathlib project run

~~~sh
lake env lean /absolute/path/to/PingPong.lean
~~~

[Source](PingPong.lean) and [second run](lean-second.log). The twelve lemmas check the phase derivative formula, the imaginary part after transport, curvature, the Gaussian correction conditional on the exponential tangent inequality, the core and exterior comparisons, numerical scale inequalities, the buffer lower bound given the indicated variation estimates, and the angular identities and exterior comparison. The printed axiom lists contain only the usual propositional extensionality, choice and quotient principles. No lemma here asserts the global existence of the smooth flow, the bounds for its derivatives from the differential equations or the Schrödinger evolution theorem. No official checker verdict is claimed.


## Direct change of radius

For the [second construction](EXPLICIT.md) run

~~~sh
python -B -W error direct_map.py
~~~

[Code](direct_map.py) and [log](DIRECT.log). This computes both residuals of the complex equation directly. On each support component write $D=g(t)w(y)$ and choose a primitive $W'=-w$. The other components contribute only a time-dependent phase in a neighborhood, included as an arbitrary function of time. Smoothness extends the identities across the endpoints. Disjointness, exact half-integrals, the pointwise Jacobian bound and the integrated error are checked with rational arithmetic, using the cutoff estimates in [the constants note](CONSTANTS.md). The lower bound on the potential in the moving buffer is $1633000141/221184>7300$.

