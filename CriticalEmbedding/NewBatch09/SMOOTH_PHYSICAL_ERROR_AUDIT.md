# Independent audit of the smooth and symmetric physical errors

Three public theorems passed on build base b9bee3773debda321e6c110cda2e4ce3fa0f70e5. Each full public statement matches the registered plan in both archived source revisions. In the successful run the deep type from the fresh Lean process also matches the corresponding Lake type in full. [Registered plan](SMOOTH_PHYSICAL_ERROR_PLAN.md) · [Machine audit](Logs/smooth-physical-error-audit.json) · [Type and axiom mapping](Logs/smooth-physical-error-source-scan.json)

## Results on the same physical fibers

Let $R(P)=g-\gamma(P)$ be the original physical residual. The update is $F+\mu N$. Define $\Delta R=R(F+\mu N)-R(F)$, $E=(\mu^2)^{-1}\Delta R-T$ and $A=\Delta R-\mu^2T$. In the formulas $T$ denotes the underlying bilinear form of the supplied continuous section. The quantifiers allow $\mu=0$, where the endpoints coincide, $E=-T$ and $A=0$. All three results concern the full two-slot forms. [Smoothness source](Normal/SmoothPhysicalErrors.lean) · [Symmetry source](Normal/PhysicalErrorSymmetry.lean)

| Verified declaration | Dependency and scope |
|---|---|
| physicalResidualErrors_contMDiff_sections | Smoothness of $F,N$ and of the genuine Hom-bundle section $T$ gives global smoothness of the sections representing $E$ and $A$. Both endpoints use the same metric and the actual derivative Gram. Subtraction and scalar multiplication act in each tangent fiber. This applies to arbitrary smooth forcing, including skew forcing. |
| chartSourceTensor_physicalErrors_isSymmetric | Symmetry of $W(z)$ on the actual chart target gives symmetry of the chart-source extension and both actual errors on every physical fiber. Both slots use the same forward frame. Outside the source the forcing is the fiberwise zero. This implication uses the symmetry of the actual metric and of the induced Gram for any map. |
| inImage_forcing_isSymmetric_of_tsupport | Under the established supported canonical normal-strain hypotheses, the original identity identifies $-W$ with the scaled two-term mixed Gram. Swapping slots preserves that full Gram. Cancelling the negatives gives symmetry at every point. This proof works at $\mu=0$ and inherits the older producer's hypotheses. |

The mixed term is twice the symmetrized Gram. Comparing the two readings of the full strain identity gives equal values of $W$ even when $\mu=0$. The two geometric regularity results by themselves supply neither an incoming comparison estimate nor the uniform Q04 rate for that forcing. [Canonical identity and its consumer](Normal/NormalForcingSymmetry.lean) · [Established supported strain](Normal/SupportedNormalStrain.lean)

## Independent consumers

1. The checks invoke the smoothness and symmetry theorems on the same reconstructed $T$, the same $F,N,\mu$ and the same two errors. They construct the existing Phase1.IsSmoothSymmetricTensor proof for all three actual fields. The conversion from the bilinear field to its continuous representative preserves both slot evaluations.
2. The constant field on $\mathbb R^2$ with value $B(v,w)=v_1w_2-v_2w_1$ is smooth. Its evaluations at the two orders of the standard basis are $1$ and $-1$. Therefore regularity alone cannot discharge the symmetry requirement.
3. In dimension zero, faithful ordered-entry coordinates force every actual tensor $T$ to be zero. The divided and raw formulas at $\mu=0$ both vanish on this same fiber. In positive dimension a nonzero $T$ still gives $E=-T$ at zero scale.

These are three anonymous checked examples and introduce no public declarations. [Checks and native queries](Normal/SmoothPhysicalErrorChecks.lean)

## Actual execution and repairs

| Attempt | Result | Source and diagnostic reconciliation |
|---|---|---|
| First | Lake exited 1 after 118.06 s. | PhysicalErrorSymmetry lines 41 and 49 resolved a field access on a continuous bilinear form to the sesquilinear LinearMap.IsSymm. The goal and subtraction algebra use LinearMap.BilinForm.IsSymm. The two predicates have equivalent real slot equalities and distinct Lean structures. The smoothness and canonical forcing producers built in this attempt. The checker and fresh strict stages did not run. [First raw output](Logs/smooth-physical-error-first/lake.log) |
| Second | Lake built 3,895 jobs in 78.07 s. Four fresh strict commands passed in 39.56, 21.08, 37.89 and 47.36 s. | The symmetry proof made the two bilinear structure references explicit. In the first anonymous consumer the forcing branch now constructs the receiving structure from equality of the two actual slot values, as the two error branches already did. This consumer adjustment followed inspection of the first producer error. It was never reported as a separate first-round kernel error. All three public heads and all example statements remained the same. [Successful receipt](Logs/smooth-physical-error-second/receipts.json) · [Complete strict output](Logs/smooth-physical-error-second/strict-SmoothPhysicalErrorChecks.log) |

Before the first command of each attempt the coordinator archived four sources and the driver. The independent validator inspected all eight source copies, the two identical driver copies and six raw logs. For each attempt it reconstructed all 53 recursive project sources from the archived versions and verified the three controls. Both Lake runs replayed eleven module-format notices from earlier B09 modules. All four successful strict invocations, which promoted warnings to errors, were free of warnings. [First source snapshot](Logs/smooth-physical-error-first/source-snapshots.json) · [Second snapshot](Logs/smooth-physical-error-second/source-snapshots.json) · [Independent validator](Verification/validate_smooth_physical_error.py)

The eight native axiom reports agree between the accepted strict and Lake logs. They cover the three new declarations and the five reused operations for the physical Gram, section subtraction, constant section scaling, supported canonical strain and symmetric Gram slot exchange. Every observed dependency set is exactly propext, Classical.choice and Quot.sound. The four source scans found no proof placeholders or custom axioms. [Kernel and source results](Logs/smooth-physical-error-source-scan.json)
