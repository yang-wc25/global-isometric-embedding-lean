# New batch 06: actual spectrum and transverse-plane consumers

## Provenance and scope

Initial inspected main: a862fc21c96dc7041e485a5c4f620df6d0a19391.
The original frame is now published at 6625cb0f0b998ada37c46741b9f28c1e6d3fa75f.
Mathematical source: global-isometric-embedding@60a95780c6dbbfca98a43b67b6837965cf17ff1d,
papers/sn-critical-global-r30/critical-dimension-prescribed-metric.tex,
blob c823daa54a9eac94ac2c2fc5926082c84ab415ab, especially original lines 1946–1957.

Only CriticalEmbedding/NewBatch06/ is owned here. The shared DAG remains unfrozen.
No root entry, package pin, coordination file, or other team's path is edited.
Issue #1 comments 7440977130, 7441001905, 7441020276, 7441228044 and 7441385149
record the evolving scope and exact current interfaces.

All L1–L4 were returned to original window 6 after reading its MaximalRankExtraction.
T1/T2 frame selection was also removed from publication after original
HermitianCrossing.exists_positive_crossing_frame appeared. This batch consumes
the same actual a,c₀,c₁ and does not add the unnecessary hypothesis a ∈ P.

## Frozen helper DAG

| Node | Exact obligation | Dependencies | Source |
|---|---|---|---|
| G1 | For actual two-column U, set T=UᴴU and K=UJUᴴ, J=[[0,2i],[-2i,0]]; prove Hermitian K, tr(JT)=4 Im T₀₁, det(JT)=−4det T. | Mathlib matrix, adjoint, Fin 2 | GramSpectrum.lean |
| G2 | Nonzero spectrum of that K is exactly z²−4az−4d=0; retain the zero factor in its charpoly. | G1, rectangular charpoly identity | GramSpectrum.lean |
| G3 | For d>0 compute actual signed spectral roots and prove uniqueness among signed real eigenvalues. | G2, square-root inequalities | GramEigenvaluePair.lean |
| G4 | Prove sqrt R−1/sqrt R=2a/sqrt d and R'=2a'/sqrt d at a=0, allowing d'≠0. | G3, real calculus | SpectralRatio.lean; GramEigenvaluePair.lean |
| G5 | Prove Cⁿ smoothness on d>0 and persistence of positive derivative on an actual C¹ crossing interval. | G4, ContDiff/Deriv | SpectralRatioSmooth.lean |
| T3 | From the SAME frame with Saa>0, Sc₀c₀>0, Sac₀=0 and Ja(c₀+tc₁)=t, prove actual determinant positive near 0. | Polynomial continuity and actual readings | TransversePlane.lean |
| T4 | For symmetric S and alternating J, identify actual complex S+iJ block, determinant, and complex PosDef. | T3, complex matrix positivity | TransversePlane.lean |
| T5 | Prove independent ordered pair and full A/B restrictions zero on span{a,c₀+tc₁}. | Same-frame A/B/J readings, alternation, T4 | TransversePlaneRestriction.lean |
| T6 | One common interval supports T4/T5 and positive derivative of R itself; choose arbitrarily small positive t with imaginary cross entry and derivative nonzero. | T5,G5 | TransverseSpectralCurve.lean |
| I1 | Symmetric real form rank≥2k+1 gives actual (k+1)-dimensional positive subspace for one sign; specialize rank≥9 to dimension≥5. | Signature, radical, rank-nullity | Inertia.lean |
| G6 | For U=sqrt(B)X, prove actual Gram XᴴBX; simultaneous rectangular pullback preserves nonzero spectrum, signed roots and ratio. | CFC sqrt, G1/G3 | GramTransport.lean |
| G1c | For SAME symmetric complex H and HX=F, prove Ω=0 and T=(XᴴF−FᴴX)/(2i)=Xᴴ(Im H)X, then identify G6's actual Gram. | G6, matrix adjoint algebra | PhysicalGram.lean; second verified group |
| I2 | Prove T(conj X,conj F)=−conj T for actual rows; use I1 to choose actual original or conjugated rows with five-dimensional positive subspace. | I1, G1c generic phaseRowGram | ConjugateInertia.lean; second verified group |
| G1d | Restrict the SAME physical tables by the actual real pair; identify its whole phaseRowGram with the Hermitian block and its weighted-column Gram. | G1c, I2, T4, rectangular pullback | PhysicalPairRestriction.lean; second verified group |
| G7 | Choose a positive explicit quadratic irrational and strict margins inside the SAME noncentral closed plane interval, preserving the actual tests and derivative floor. | T6, G4, rational density, mean-value theorem | QuadraticRatioBracket.lean; second verified group |
| T7 | Call the original public frame producer ONCE and pass its same witnesses to the spectral-window consumer. | Original HermitianCrossing, T6 | SelectedFrame.lean; second verified group |
| G1e | For the SAME physical two-column restriction and interpolating H, identify the actual weighted operator's signed ratio and its local derivative germ. | G1d, G3, G4, eventual equality | PhysicalPairSpectrum.lean; third source group |
| G7b | Produce the unique interior quadratic center and residual-to-distance inverse bound on G7's SAME closed interval and same ratio. | G7, intermediate-value and mean-value theorems | SpectralCenter.lean; third source group |

G1c fixes phaseRowGram(X,F)=(2*Complex.I)⁻¹ • (XᴴF−FᴴX), for any column
index κ; only its spectral consumer specializes κ=Fin 2. The square-root
positivity input is the actual imaginary weight of H, never the desired Gram equality.
I2 acts on the real bilinear form represented by Re(phaseRowGram X F) and
must specify original versus entrywise-conjugate rows. It may not replace
them by an arbitrary matrix. These signatures precede implementation.

## Reused original producer and remaining edges

The original team supplies positive-cone election, independent readings,
compatibility quadratic, and continuation. A thin consumer may import the
published frame theorem; no copy of its proof is allowed.

The complex root variable in b+s*conj b is different from real left-plane
parameter t. The physical pairing identification is not deduced from t≠0 alone.
Original window 6 retains positive Lagrangian completion, positive Hessian
graph, true Schur opening, and physical angular production. Our independently
examined completion formula is only reference material sent to that owner,
not a Lean result or a claim. P02 and unrestricted global Theorem 1 remain open.

## Verification

Checks.lean and AUDIT.md belong to the independent audit agent. They check
actual nonzero/degenerate examples, varying determinant at crossing,
all public signatures, and individual #print axioms. Strict checks use
-j1 -DwarningAsError=true and the common voluntary compiler lock.
Failed attempts are retained separately. Both the explicit helper Lake target
and default target must actually run; default Target is not Theorem 1.

The first ten-source group is published and readback-built at d75ef15b3be1.
The second six-source group has actual explicit Lake, default Lake and strict
35-declaration checks, documented in CONTINUATION_VERIFICATION.md. Further
G1e/G7b/R1/R2/E1/R3 nodes are separately planned in NEXT.md and must retain
their individual proof, build and publication status.

## Physical continuation DAG

The exact contracts were frozen in NEXT.md before their implementation.

| Node | Exact obligation | Dependencies | Source |
|---|---|---|---|
| R1 | Identify the actual right chart and its finite simple root | Original BinaryCompatibility, G1c | PhysicalCompatibilityChart.lean |
| R2 | Actual alternating compatibility forms and conjugate independence | G1c, I2, real/imaginary parts | PhysicalCompatibilityForms.lean |
| R3 | Same right columns commute with real left restriction | R1, finite matrix products | PhysicalLeftRestriction.lean |
| E1 | One actual table choice and frame with common center and physical interval | I2, R2, original frame, G7/G7b | PhysicalPlaneElection.lean |
| R4 | Positive real Gram rank forces independence of the supplied right pair | Actual real-linear maps and proportional columns | PhysicalRightIndependence.lean |
| E2 | One right sign and the actual simple root at every elected real parameter | E1, R1, R3 | PhysicalRightElection.lean |
| R5 | Smooth physical contraction tables and local unique compatibility root | R1, original CompatibilityNeighborhood | PhysicalCompatibilityContinuation.lean |
| H1/H2 | Produce an actual positive interpolating Hessian, also in smooth families | Original MarkedPhasePivots/Neighborhood, R2, G1c | PhysicalHessian.lean |
| H3 | Same produced local Hessian realizes the selected plane's actual signed spectrum and ratio germ | H2, G1e | PhysicalSpectralRealization.lean |
| H4 | Shrink a closed bracket into a neighborhood of the same center, producing new positive margins | Mathlib neighborhood and mean-value APIs | InnerSpectralBracket.lean |
| H5 | One Hessian and actual spectral ratio on one inner closed interval, keeping the original center and quadratic value | H3, H4, G7b | PhysicalSpectralWindow.lean |
| H6 | One actual right election and one produced Hessian on the same closed spectral window, retaining the right compatibility chart | R4, E2, H5 | ElectedPhysicalSpectralChart.lean |
| H7 | Given the same actual continued root, produce one positive Hessian on its smooth chart columns | R5 definitions, H2, two-column skew symmetry | PhysicalRootHessian.lean |
| H8 | Produce the physical root once, then its same-column Hessian, retaining joint local root uniqueness | R5, H7 | PhysicalRootHessian.lean |
| H9 | Same continuous position columns retain independence and actual Gram positivity under the same interpolating H | Original position pivot, Mathlib LI.eventually, G1c | PhysicalGramPersistence.lean |
| H10 | The same continued root and Hessian have actual positive Gram and the same weighted signed spectrum and ratio | H8, H9, G1c, G3 | PhysicalRootSpectrum.lean |
| H11 | Actual signed values and ratio inherit any real C^n regularity from the physical Gram germ, without regularity of H or its square root | G1c, G4/G5, finite Gram/determinant polynomials | PhysicalSpectralSmooth.lean |
| H12/H13 | Joint C^1 gives continuity of the actual signed slice derivative and a prescribed strict floor on one point or a compact central guard | Mathlib fderiv_succ, compact product neighborhood API | PartialDerivativeFloor.lean |

R1/R2/R3/E1 are the fourth verified group. R4/E2/R5/H1-H2/H3 are a separate
fifth verification group. H4/H5 are later consumers and their success is
never inferred from a previous group's completed audit.

H4/H5/H6 form the next three-theorem consumer group. H7/H8/H9 remain outside
that frozen scope. The original opened-right coordinate, determinant and
frame results are not duplicated; their later expression bridge is described
in NEXT.md and is blocked on their actual publication.

| H14 | Identify the same continued actual weighted ratio and its ordinary derivative with the elected central-plane ratio on a two-sided germ | E2 zero-only curve, actual graph isotropy, G1e | PhysicalRootSlice.lean |

| H15 | Produce one parameter neighborhood and a new inner closed interval with the same actual root/H, fixed quadratic target, signed floor, strict endpoint margins and slice inverse bound | H10, H14, H11, H12, H4, SpectralCenter | PhysicalRootWindow.lean |

| H16 | Uniform positive lower and finite upper bounds for the same actual two spectral values over a compact mark set and a genuine parameter ball | G1c, G3, original finiteWindowReserve, continuous scalar branch formulas | PhysicalSpectralBounds.lean |

| H17 | One genuine closed parameter ball retains the same continued physical spectral window, unique crossing, inverse bound and both signed spectral magnitude bounds | H15 once, H16 once, Mathlib closed-ball neighborhood basis | PhysicalRootReserve.lean |

| H18/H19 | Retain the original complete physical crossing certificate and realize its common conjugation by one actual right sign; preserve old E1 statement | Original HermitianCrossing once, I2, R2, R4 | PhysicalCrossingCertificate.lean; PhysicalPlaneElection.lean proof-prefix refactor |

| H20 | Select a smooth time from the same open-window residual certificate | Original smoothAt_implicit_branch, residual continuity, scalar vertical derivative | SmoothBracketTime.lean |
| H21 | Keep one smooth hitting time and all actual physical spectrum data on a smaller closed ball | H17 once, H20 once, old unique center | PhysicalRootTime.lean |

| H22 | Produce a positive original Q01 Diophantine reserve for every fixed rational translate of sqrt2 | Existing irrational/quadratic facts, Mathlib Liouville and polynomial degree | QuadraticDiophantine.lean |
| H23 | Uniform original shifted denominator floor from the same fixed ratio and negative magnitude reserve | H22 once, original shiftedCurlFloor_of_diophantine | QuadraticDiophantine.lean |

| H24 | Actual same-operator shifted denominator reserve at the same smooth hitting time on one parameter ball | H21 once, H23 once, actual spectralRatio definition | PhysicalRootDivisors.lean |

| H25 | Jointly smooth fixed-material position/covector tables from the same lifted frames and actual physical formulas | Public contraction/metric row coefficient, fixed kernel Riesz, Mathlib CLM calculus | FixedMaterialReadings.lean |
| H26 | Actual central complex tables equal the reference tables times the same real left-pair columns | Physical primitive central germs, dual basis expansion, real linearity, R3 | FixedMaterialCentral.lean |
| H27 | Jointly smooth moving-material tables from the original joint shape family and true material partial derivative | Mathlib parametric fderiv, original KernelUniform canonical inverse, CLM calculus | MovingMaterialReadings.lean |

| H28 | Left evaluation of the actual Riesz pencil equals the same stress reading, and left annihilation is equivalent to the true material contraction vector vanishing | B01 mixedStressRieszPencil, Riesz symmetry, original stress symmetry, dual separation | MixedStressLeftReading.lean |
| H29 | Produce the two joint smoothness germs and same-table central matching required by H24 from the primitive frame | H25 once, H26 once, Fintype linearCombination at single vectors | FixedMaterialSpectralInputs.lean |


### H30 claimed: preserve one crossing frame through quadratic centering

H19 same complete crossing certificate + actual H29-at-zero hX/hF/hmatch
-> neighborhood-of-neighborhood host -> one SpectralCenter quadratic
center under min(delta,host radius) -> actual real-pair Gram identities
+ physicalCompatibility_simple_root -> all H24 input germs, positive
Gram, imaginary pivot, derivative floor and same quadratic ratio.
One new public theorem in CrossingSpectralInputs.lean; no new definitions
or independent frame choices. Full contract: CROSSING_SPECTRAL_INPUT_PLAN.md.
Original geometric family/identity producers remain original-window work.


### H31 claimed: raw actual readings to one continued divisor reserve

Primitive joint angular/right/left germs + their original central germs
-> H29 actual X/F and same-reference input germs at zero
-> H30 same-certificate positive center inside delta
-> H24 same g/H/tau and actual weighted spectrum/divisor reserve.
The H19 certificate is already fixed on the computed reference tables;
it is not re-elected after the physical family has been given.
No extra root, frame, or independent compatibility/spectral hypothesis.
Full preimplementation contract: FIXED_MATERIAL_DIVISOR_PLAN.md.

Frozen H31 plan SHA256: `792edc9475cf3cd632a3af53e8eab78acf32463ac42a3b4d1c5674b69809bc16`.


### H32 claimed: moving primitive jets to one central spectral input pair

Joint B(z,x), moving m/H/ξ/r/Q on open O -> H27 actual X/F regularity
+ fixed B₀/D₀/H₀ central jet and same Riesz rows -> H26 once
-> same computed X₀/F₀ and H30 hX/hF/hmatch at zero.
Only MovingMaterialSpectralInputs.lean adds a public theorem. No new
Schur opening, kernel transport or reference-frame election is claimed.

Frozen H32 plan SHA256: `f5196cec61a74a190b3ad6cfad5fca2c568bf216945c886c371ad86dd16154fd`.
