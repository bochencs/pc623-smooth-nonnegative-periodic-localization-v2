# Scope and prior results

Public records checked 19 December 2026, 13:51–14:07 UTC. This is a comparison with the sources found in that search. It makes no priority claim.

## The question

[Avy Soffer's survey, Section 14.2](https://arxiv.org/pdf/2408.14269#page=58), poses the time-dependent localization question and a variant with empty point spectrum for each instantaneous Hamiltonian. [Soffer's ICERM slides](https://app.icerm.brown.edu/assets/490/7834/7834_4682_Soffer_082020241530_Slides.pdf#page=37) also ask about bounded nonnegative localized interactions. The precise combination of three dimensions, all derivatives bounded, one fixed support ball, nonnegativity and uniform spatial tightness is in [AIM 445](https://github.com/MColbrook/AIM/blob/main/problems/445-positive-time-dependent-potential-localization.md) and [PC-623](https://openrsi.foundation/openrsi-physics/#commons/p/PC-623). These are the hypotheses used in the proof. The conclusion for empty frozen point spectra is included for clarity.

## Previous exclusions for PC-623

* [Soga, issue 26](https://github.com/OpenRSI-Foundation/physics-commons/issues/26) treats arbitrarily long intervals of sufficiently slow driving and a pulse condition.
* [Titov, issue 961](https://github.com/OpenRSI-Foundation/physics-commons/issues/961) gives a height-radius exclusion and temporal averaging criteria. [Review 2500](https://github.com/OpenRSI-Foundation/physics-commons/issues/2500) gives an explicit sufficient exclusion at height times squared support radius at most $28.5$.
* The present example has $V(t,0)=R^2-4$ with $R=4N$ and its support reaches at least $R$. In particular the explicit scale is far outside that smallness criterion. Its variation over every period is bounded below at the center of the moving shell. The construction gives no sharp threshold for barriers and requires no previous exclusion result.

## The different localization problem PC-1133

[PC-1133](https://openrsi.foundation/openrsi-physics/#commons/p/PC-1133) allows a broader choice of dimension, sign and spatial decay. [Zhang, issue 900](https://github.com/OpenRSI-Foundation/physics-commons/issues/900) reports formal verification for a one-dimensional sign-changing potential with a spatial tail. [Titov, issue 850](https://github.com/OpenRSI-Foundation/physics-commons/issues/850) supplies a nonnegative example with increasing support in each dimension. Its separate fixed-support example allows both signs and uses dimension at least five. [Review 2131](https://github.com/OpenRSI-Foundation/physics-commons/issues/2131) adds uniform polynomial moment bounds. The [response to challenge 2092](https://github.com/OpenRSI-Foundation/physics-commons/issues/2092) likewise distinguishes the fixed-support three-dimensional nonnegative question. None of these claims is needed for the construction here.

The distinction in the current proof is the combination of exact periodic motion, nonnegativity and a common compact support. It uses an inverse construction by phase and transported density, with retracing in a scalar parameter and a separate static interpolation to a free tail. Neither the general use of phase and amplitude nor the existence result for the broader PC-1133 is claimed as new. No assertion about stability under perturbations of this drive is made.

