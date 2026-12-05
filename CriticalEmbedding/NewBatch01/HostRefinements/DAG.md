# Same-witness refinements of the actual host consumers

This is a later scope than the seven-source, twelve-declaration ActualHosts
packet. Its sources are excluded from that frozen packet's aggregate imports.
The initial reuse/claim check covers main
2a5ffede6cbd84f8ec5c9e2e9f3b40401895845a and Issue 1 through 7443051248.

| Node | Frozen interface and dependency | Owner / path |
|---|---|---|
| AH8a | Derive homogeneousCoefficientNorm Q = 0 iff Q = 0 and its scalar law directly from quadraticCoefficientLinearMap, its injectivity and the fixed coordinate equivalence. At a host mark, use nonzero directional iterated derivatives for every norm-one quadratic to derive nonzero germs for every original nonzero Q, by actual rescaling. The original host map and point stay fixed; order zero is included. No analyticity is needed for the implication from a nonzero jet to a nonzero germ. | reuse / QuadraticNormalization.lean |
| AH8b | Consume the exact chart, source point, positive-radius closed ball and finite menu produced once by AH2 for the original mixedStressPencil. Transport the same original quadratic through the specified projective equivalence, use AH8a to recover its nonzero germs, and apply AH5 to that same chart and ball. Return both the original jet statement and the model Haar sublevel estimate for the same witnesses, with chart and guard before the measure and quadratic. | proof / MixedStressSublevel.lean |
| AH9a | Use SC1's actual analytic submersion chart and RC's actual pivot choice to construct the very same ordinaryImmersionChart as in AH4. Produce one original Schur-rank host e, an ambient readout Psi, and a point over each actual ordinary x. On its source output analytic ambient maps, the local identity Psi composed with host = id, split derivative and injective derivative. The same e also carries the original nonzero-Q germs from the existing first-packet detector. | root / ImmersedOrdinaryHosts.lean |
| AH9b | Apply CompactHostJetGuard and AH5 to the very chart e produced by AH9a. Retain the same Psi and split derivative and select one positive-radius compact ball inside its source/readout neighborhood. Supply both the finite original-Q jet floor and the true model Haar sublevel bound on that ball. No independently selected chart is substituted in the conclusion. | root / ImmersedOrdinaryHosts.lean |
| AH10 | For an actual host family sigma:P times Z to E that is jointly smooth on an open O containing the reference slice {p0} times compact K, require angular analyticity and original nonzero-Q germs only at p0. Apply B07's finite unit angular menu to the reference material, genuine quadratic coefficient sphere and K. Pull its open witness union back by product reassociation and use Mathlib's generalized tube lemma to obtain one open V containing p0 and the same finite menu, order bound and positive floor for every p in V, normalized original Q and x in K. Return V times K contained in O as well. Perturbed slices need not be analytic. | reuse / QuadraticPersistence.lean |

AH8a uses Mathlib's eventual-equality congruence for iterated derivatives and
the zero-function derivative, including order zero. B07's generic nonzero-germ
witness and sublevel producers remain unchanged. AH8b is a consumer of AH2,
not a new selection of physical frames, roots, signs or Gaussian Hessians.

AH9 does not infer immersion from an arbitrary analytic open partial
homeomorphism. The real left inverse is the one constructed in AH4. An
analytic homeomorphism alone can have singular derivative, as x maps to x^3.
The model Haar measure is not identified with higher-dimensional ambient Haar
or physical sampling measure. The original determinant-Hessian and physical
opening producers remain with their existing owners.

AH9 retains the model dimension identity and ordinary accumulation by direct
calls to SC3 and the first packet's accumulation theorem. These are outputs
from the same S and T, not further hypotheses.

AH10's additional bounded claim check covers main
390285f369f4e53786cd272ccb2609dba6b7e463 and Issue 1 through 7443228935.
The witness index can vary with p, Q and x within the one fixed finite menu.
This does not assert a prescribed individual index is valid on each elected
box; that different conclusion must consume B07's finite_angular_ray_floor
with its actual per-box hypotheses. The actual host family and its joint
smoothness remain geometric upstream inputs. Only the original quadratic
coefficient adapter is new; no generic persistence theorem is reproved.
