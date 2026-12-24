# References

- **Champneys, Várkonyi (2016)**, *The Painlevé paradox in contact mechanics*, IMA J. Appl. Math.
  81(3):538–588, doi:10.1093/imamat/hxw027, arXiv:1601.03545 — Eq. (3) is our `normal_accel_eq`, Eq. (5):
  `μ > μ_P(θ) = (r² + ℓ² cos²θ) / (ℓ² sin θ cos θ)`; uniform rod `r² = ℓ²/3`;
  min `μ = 4/3` at `θ = arctan 2`; `μ_c = 8/(3√3)` (Génot–Brogliato).
- **Stewart (2000)**, *Rigid-body dynamics with friction and impact*, SIAM Review 42(1):3–39 —
  linear complementarity formulation; existence/uniqueness of the contact problem.
- **Génot & Brogliato (1999)**, *New results on Painlevé paradoxes*, Eur. J. Mech. A 18(4):653–677,
  doi:10.1016/S0997-7538(99)00144-8 — read in full; critical value `8/(3√3)` of the uniform rod, proof by
  linearization in rescaled time and the centre-manifold theorem.
- **Kristiansen & Hogan (2018)**, *Le canard de Painlevé*, SIAM J. Appl. Dyn. Syst. 17(1):859–908,
  doi:10.1137/17M1122256, arXiv:1703.07665 — Eq. (16): `μ_C = (2/√3) μ_min` for general bodies, stated there
  as new. The general formula is therefore **not** ours.
- **Or & Rimon (2012)**, *Investigation of Painlevé's paradox and dynamic jamming during mechanism sliding
  motion*, Nonlinear Dyn. 67:1647–1668, doi:10.1007/s11071-011-0094-3 — read only through later citations.
- **Stewart (1998)**, *Convergence of a time-stepping scheme for rigid-body dynamics and resolution of Painlevé's
  problem*, Arch. Rational Mech. Anal. 145:215–260, doi:10.1007/s002050050129 — main parts read. Lemma 2:
  one time step has a solution (Brouwer). Theorem 1: a subsequence of the time steps converges to a solution of the
  measure differential inclusion, with nonincreasing energy; Lemma 16: Coulomb's law holds in the limit for one planar contact, which
  covers Painlevé's examples. Uniqueness is not treated.
- **Anitescu & Potra (1997)**, *Formulating dynamic multi-rigid-body contact problems with friction as solvable linear
  complementarity problems*, Nonlinear Dyn. 14:231–247, doi:10.1023/A:1008292328909 — solvability of one time step;
  only the abstract read.
- **Nordmark, Várkonyi, Champneys (2018)**, *Dynamics beyond dynamic jam*, SIAM J. Appl. Dyn. Syst.
  17:1267–1309, doi:10.1137/17M1141242, arXiv:1707.08343 — beyond the singular point, with compliance.
- **Hogan & Kristiansen (2017)**, *On the regularization of impact without collision: the
  Painlevé paradox and compliance*, Proc. R. Soc. A 473:20160773, arXiv:1610.00143.
- **Cheesman, Hogan, Kristiansen (2022)**, *The geometry of the Painlevé paradox*, SIAM J. Appl.
  Dyn. Syst. 21(3):1798–1831, arXiv:2110.14324 — slender rod in three dimensions; Eq. (4.2) is the rate of `p` at
  `p = 0`, Corollary 4.3 the open set of initial conditions that reach the inconsistent states for `μ > μ_P`.
- Demo: chalk bouncing on a blackboard (Walter Lewin); robot-arm realization: Zhen et al. (2008),
  J. Appl. Mech. 75:041006.
- Index site: https://paperswithlean.com
- Libraries: `raphos-com/lean-mechanics` (v4.34.1), `AnandGokhale/ControlLib`.

## General mechanisms

- A. Peiret, J. Kövecses, J. M. Font-Llagunes, Analysis of friction coupling and the Painlevé paradox in multibody systems,
  Multibody Syst. Dyn. (2019), doi:10.1007/s11044-018-09656-y
- Y. Or, Painlevé's paradox and dynamic jamming in simple models of passive dynamic walking, Regul. Chaotic Dyn. 19 (2014),
  doi:10.1134/S1560354714010055
- Y. Or, E. Rimon, Investigation of Painlevé's paradox and dynamic jamming during mechanism sliding motion, Nonlinear Dyn. 67
  (2012), doi:10.1007/s11071-011-0094-3

## Lean search

- https://loogle.lean-lang.org
- https://leansearch.net
- Mathlib docs: https://leanprover-community.github.io/mathlib4_docs/
- **Cheesman, Hogan & Kristiansen (2023)**, *The Painlevé paradox in three dimensions: resolution with regularization*, Proc. R.
  Soc. A, doi:10.1098/rspa.2023.0419.
- **Várkonyi**, arXiv:1602.04043 — rigid bodies with two contacts and friction, classification near the singular states.
- arXiv:1907.04070, *Control of Painlevé paradox in a robotic system* — motors; read only in part.
