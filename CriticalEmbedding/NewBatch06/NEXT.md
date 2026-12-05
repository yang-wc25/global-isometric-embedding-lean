# Next exact consumers in the retained B06 spectrum subtree

Registered after reading Issue #1 through 7441475782. These are next-batch
interfaces, not claims that the first batch has proved geometric production.

## T7: direct consumption of the published original frame

Import `CriticalEmbedding.SignedPencils.P04.HermitianCrossing` from published
main 6625cb0f0b998ada37c46741b9f28c1e6d3fa75f. Given the original actual
continuous real symmetric form S, three alternating forms A, a positive
subspace of dimension at least five and one independent three-reading point,
call `exists_positive_crossing_frame` ONCE. Pass those same witnesses and
readings to `transverse_spectral_window_of_readings`. Output the actual
whole-plane restrictions, actual complex PosDef block and actual R' > 0
on a common interval. No separate frame election proof or extra a∈P premise.

File: `SelectedFrame.lean`; dependency: published original frame -> B06 T6 -> T7.

## G7: bracket an explicitly quadratic irrational by the same actual ratio

First use Mathlib rational density to find q : ℚ with a < q+sqrt 2 < b for
any a<b. Set alpha=q+sqrt 2. Use `irrational_sqrt_two.ratCast_add` for
irrationality. Produce the concrete integer polynomial

    (q.den * alpha - q.num)^2 - 2*q.den^2 = 0,

whose leading coefficient is positive; this is not just an arbitrary irrational.

For a differentiable real function R with R'(t)>0 on a nonempty interval,
use the actual mean value theorem to obtain strictly ordered endpoint values.
Choose positive endpoints inside the noncentral part of T6's interval, retain
R>0 there, and choose alpha strictly between them. Produce a positive margin
eta with R(tMinus)+eta<alpha and alpha+eta<R(tPlus). The same endpoints and
alpha must occur in all conclusions. No requested inequality is an input.

File: `QuadraticRatioBracket.lean`; dependencies: T6, Mathlib MeanValue,
rational density and irrational_sqrt_two. The installation Diophantine bound,
actual opened Schur/physical curve and positive-Hessian producer remain outside
this auxiliary scope. No public entry, original path or shared Lake file changes.

## G1d: same physical rows restricted by the elected real pair

After checking the original team's MarkedPhaseSpan/MarkedPhasePivots sources,
the missing matrix consumer is isolated in PhysicalPairRestriction.lean.
Reuse ConjugateInertia.physicalRealForm for S, and define J by the imaginary
part of the SAME phaseRowGram(X,F). Prove J alternating. For every complex
column map P prove phaseRowGram(XP,FP)=Pᴴ phaseRowGram(X,F) P. For the actual
real pair a,c, use its real-to-complex column matrix P to identify this with
restrictedHermitianBlock S J a c. Finally, for the same H satisfying just
H(XP)=FP, identify the actual sqrt-weighted two-column Gram with that block.
No independent copy of the row table, Gram-equality assumption, positive-H
producer, or frame election is allowed. This is a successor to G1c/I2/T4.

The G7 actual-plane consumer instantiates d(t) with the same elected
planeDiscriminant, uses planeSpectralRatio_eq as equality of whole functions
(including derivatives), and intersects its scalar radius with the T6
compatibility/PosDef radius. Its closed noncentral interval retains every
actual plane test and the uniform derivative floor.

## G1e/G7b: terminal consumers of the same established spectrum

PhysicalPairSpectrum.lean will consume G1d and the existing signed-root
theorems. Its position/covector table, pair columns and H must be the same
objects throughout. It identifies the actual weighted operator's scalar
spectral ratio with the plane ratio; an eventual same-plane phase equation
then gives equality of derivatives by Mathlib EventuallyEq.deriv_eq, without
an unnecessary assumption that H or its CFC square root is differentiable.
This does not construct H or the physical ordinary opening.

SpectralCenter.lean is a scalar consumer of G7: for a given real function f,
closed interval [l,r], positive derivative floor mu and an actual endpoint
bracket f(l)<alpha<f(r), use Mathlib IVT and mean-value bounds to produce the
unique interior t with f(t)=alpha and the quantitative inverse bound
abs(s-t) <= abs(f(s)-alpha)/mu for every s in [l,r]. Then specialize to G7's
same quadraticSurd q and same actual plane curve. This is not the
Installation module's parameter-dependent geometric center or Diophantine
estimate. No new convexity/mean-value theorem is reproved.

## R1/R2: physical compatibility inputs, without a phase-existence assumption

After checking the original BinaryCompatibility, CompatibilityContinuation,
CompatibilityNeighborhood and current marked-phase sources, isolate two
consumer nodes. They do not redo the original quadratic expansion or IFT.

R1, PhysicalCompatibilityChart.lean: for the same real-linear position and
covector maps X,F on a right space and the same b₁,b₂, construct the actual
real contraction tables Pνμ=F(bν)[:,1] dot X(bμ)[:,0] and
Qνμ=F(bν)[:,0] dot X(bμ)[:,1]. Identify the original compatibilityChart(P,Q,s)
with the actual Ω₀₁ of Xb+s*conj Xb,Fb+s*conj Fb, and its hermitianOffDiagonal
with phaseRowGram(Xb,Fb)₀₁. Then call the original compatibility_simple_root
from actual Ω₀₁=0 and Im T₀₁≠0. No independent right-basis assumption or
positive-H producer is needed for these identities.

R2, PhysicalCompatibilityForms.lean: define A,B as the real/imaginary real
bilinear forms of the SAME Ω=XᵀF−FᵀX, prove them alternating, and prove the
selected real pair's Ω matrix is zero from its two actual A/B readings.
Provide the matrix/conjugation covariance needed to retain independence of
the same three evaluation rows (A,B,J) after the I2 sign choice. Reuse the
existing matrix-pair and sign-scaling APIs; do not assume compatibility from
an H whose existence itself requires compatibility. The original positive
Hessian existence producer remains the original team's responsibility.

## E1: one election from the same physical table

PhysicalPlaneElection.lean will compose already assigned producers rather
than select any new unrelated frame. Inputs are actual X,F, rank(Re T)≥9,
and existence of one independent evaluation of physicalReadingForms(X,F).
I2 selects original versus conjugated X,F and a positive ≥5-dimensional P;
R2 preserves the same three-reading independence through that choice.
Call the original exists_positive_crossing_frame exactly once on these
selected tables and pass its same a,c₀,c₁/readings to SpectralCenter.
The output retains the table choice and produces the closed noncentral
interval, one positive quadraticSurd, its margins and unique center, and
for every interval parameter the actual two-column Ω=0, phaseRowGram.PosDef
and the ratio derivative floor. The matrix Ω conclusion comes from R2's
actual A/B readings, not from a hypothetical H. H existence and the
actual physical pencil/table production remain upstream and are not inputs
disguised as a proof of the global theorem.

## R3: commute the same right input with the same real left restriction

After the R1/R2 registrations and a fresh check of all 207 Issue comments,
isolate PhysicalLeftRestriction.lean. For a real-linear table map
M : W →ₗ[ℝ] Matrix ι κ ℝ and the same real a,c : κ → ℝ, define
restrictPhysicalLeftPair M a c as right multiplication by the actual real
two-column matrix [a,c], using mulRightLinearMap and LinearMap.comp.
Prove that physicalRightColumns of this map at the same b : Fin 2 → W
equals columnsOfRealImag (M (b 0)) (M (b 1)) * realPairColumns a c.
Only the contracted left index κ needs Fintype; no right-basis independence,
ambient finiteness or extra phase assumption is introduced. This is the
missing semantic exchange needed to feed R2's actual compatibility and
Gram identity into R1. The complex right-chart parameter and real
left-plane parameter remain distinct. The proof agent owns this new file;
all already frozen sources remain unchanged.

## E2: the same real right pair through the elected plane and simple root

PhysicalRightElection.lean consumes E1, R3 and R1. Start from the same two
real-linear large table maps X,F : W →ₗ[ℝ] Matrix ι κ ℝ and b₁,b₂ : W.
The rank≥9 and independent-reading hypotheses refer to their actual
columnsOfRealImag (X b₁) (X b₂) and (F b₁) (F b₂). E1's single table choice
determines one common d=b₂ or d=−b₂ for BOTH maps; no uniqueness of this
existential sign choice is asserted. The elected a,c₀,c₁, noncentral interval,
quadratic surd, margins, center and inverse bound are exactly E1's witnesses.
For every fixed real τ in that interval, R3 identifies the actual right
columns of restrictPhysicalLeftPair X/F a (c₀+τ c₁) at [b₁,d] with E1's
selected two-column matrices. Retain Ω=0, T.PosDef, Im T₀₁=τ and the ratio
floor. Then call R1 at the distinct complex right-chart variable z, giving
HasDerivAt of the SAME physicalCompatibilityCurve at z=0 with derivative
(-4τ : ℂ), nonzero, and its unique zero in this affine chart. Positivity
0<l≤τ produces the nonzero premise. Neither compatibility nor Gram identity
is assumed; neither frame election nor quadratic expansion is duplicated.
No right-pair basis premise or positive-H/Schur existence producer is added.
The reuse_bridge agent owns this new file after registration; E1 and R3
remain dependencies requiring their own actual successful checks.

## R4: the actual right pair is independent from the existing rank input

PhysicalRightIndependence.lean is a consequence of the given physical data,
not a new election of right vectors. For real-linear X,F on W, prove that
0 < rank(Re(phaseRowGram (columnsOfRealImag (X b₁) (X b₂))
  (columnsOfRealImag (F b₁) (F b₂))))
implies LinearIndependent ℝ [b₁,b₂]. The private algebraic step proves that
columns reconstructed from cA,dA and cB,dB, with the same real scalars c,d,
have zero real Gram part. Reuse Mathlib linearIndependent_fin2 and rank_zero.
This adds no right-basis assumption to E2: its rank≥9 already suffices.
The original OpenedCompatibility keeps the coordinate determinant and
smooth continuation producer; the present leaf does not reproduce either
the determinant calculation or its chart-opening result. It only verifies
that the original real frame in that chart is an actual independent pair.
The root owns this file; no already frozen source is changed.

## R5: pull back the published smooth root along the actual physical tables

PhysicalCompatibilityContinuation.lean uses the original published
CompatibilityNeighborhood producer, without a new implicit-function proof.
Let E be any real normed parameter space and W any real module. Families
X,F : E → (W →ₗ[ℝ] Matrix ι (Fin 2) ℝ) use one fixed b : Fin 2 → W.
Near x₀, assume ContDiffAt ℝ ∞ only for the four actual evaluated matrix
families X(·)(b v), F(·)(b v), v : Fin 2. First prove smoothness of the
actual finite-sum rightPhysicalTable X(·) F(·) b i j. At the base point,
the actual Ω₀₁=0 and Im T₀₁≠0 provide the original root hypotheses through
R1's identities. Directly consume exists_nearby_smooth_compatibility_root
and rewrite its output as the same physicalCompatibilityCurve: one g with
g(x₀)=0, C∞ at every nearby parameter, vanishing actual curve at g(x),
and the original joint local graph uniqueness near (x₀,0).
The eventual C∞ premise matches the published upstream theorem and is not
silently weakened to one ContDiffAt ∞ assertion. W needs no topology, and
no smoothness of an entire unevaluated LinearMap family is introduced.
This is a semantic pullback of given families, not a physical Schur-family
producer, Hessian continuation, or a global uniqueness assertion.
The proof agent owns this file after R3; the first 20-declaration election
audit remains a separate frozen group.

## H1/H2: direct matrix consumers of the original marked-Hessian producers

PhysicalHessian.lean is reserved for two thin semantic adapters, to be
implemented only after the original MarkedPhasePivots and
MarkedPhaseNeighborhood sources are publicly available on main. Their
existence and smooth-extension proofs remain entirely with the original
team. For the SAME X,F define the mark j as (X.col j,F.col j). Use the
original markedPhaseGram_eq_matrix to identify its Hermitian array with
phaseRowGram X F, and identify phaseSymplectic of two marks with the
corresponding entry of phaseCompatibilityMatrix X F.

H1 consumes exists_marked_phase_hessian from the two actual hypotheses
phaseRowGram(X,F).PosDef and phaseCompatibilityMatrix(X,F)=0. Its output
is one H with H.transpose=H, H*X=F, and phaseImaginaryWeight(H).PosDef;
the last conclusion directly uses the already verified
phaseImaginaryWeight_posDef_of_real_test. No H existence proof is copied.

H2 consumes exists_smooth_marked_phase_hessian for families X,F on an
arbitrary real normed parameter space: the same eventual C∞ assumptions
on X,F and eventual full compatibility, with Gram positivity at the base.
Return the same G from that producer, with nearby C∞, symmetry, G*X=F
and positive definite imaginary weight. Use its real quadratic positivity
and the same H1 weight conversion. The topology on finite matrix spaces
is the source's elementwise topology. Do not assume a smooth square root.
These adapters will feed the existing PhysicalPairSpectrum germ theorem
on a single elected frame, without rerunning the frame election.

Availability update: both original producers are now public in main
3093c29a5e1566ae0765e7ebe3d6a9e4a50fbee2 and have been synchronized by
their Git blob hashes: MarkedPhasePivots
13a3609d4d12bf4893f5e4368de034098a2b4fcc and MarkedPhaseNeighborhood
7a432327faeec1db1096be6dc5d3f1ab386a0cc5. The existing reuse_bridge
agent may implement these two owned adapters. Their local implementation
and verification are separate from the already checked third source group.

## H3: realize the spectrum on the same already elected interval

PhysicalSpectralRealization.lean consumes H2 and PhysicalPairSpectrum.
It does not rerun E1 or E2. Fix the same X,F,a,c₀,c₁ and an interior
point t of the same [l,r]. The input is the actual E1 interval conclusion:
for every s in [l,r], Ω(XP(s),FP(s))=0 and phaseRowGram(XP(s),FP(s)).PosDef,
where P(s)=realPairColumns a(c₀+s c₁). Derive nearby compatibility/positivity
from interior membership and prove actual C∞ of XP(s),FP(s) by their
finite affine entries. H2 then PRODUCES one smooth local H(s), with symmetry,
H(s)XP(s)=FP(s), and positive definite imaginary weight; H is not an input.
For the very same H, use PhysicalPairSpectrum to obtain the actual weighted
operator's positive and negative spectral values throughout a neighborhood,
and the equality of its ratio germ and derivative with the SAME plane ratio.
The pre-existing center equation, margins and derivative floor can therefore
be transported without any new frame or center choice. The output remains
a central left-plane realization; the physical Schur opening and spatial
Gaussian identities stay with the original producers. The root owns this
one-theorem consumer, to be checked after H2 actually compiles.

## H4: shrink the closed bracket around the same center and local realization

InnerSpectralBracket.lean consumes an actual derivative floor on [l,r]
and a neighborhood property at the already fixed t in (l,r). For any
f : ℝ → ℝ, μ>0, μ≤deriv f on [l,r], and ∀ᶠs in 𝓝 t, P(s), produce
l<L<t<R<r and η>0 with f(L)+η<f(t), f(t)+η<f(R), and P on ALL of [L,R].
Use Mathlib exists_Icc_mem_subset_of_mem_nhds and Icc_mem_nhds_iff for
the genuine inner closed interval, then the existing convex mean-value
bound. The margin may be μ*min(t-L,R-t)/2. This keeps the same function,
the same center and the same irrational f(t); only endpoints and margin
are replaced to fit the neighborhood where H3's actual H is valid.
It does not assume that H3's neighborhood covers the old endpoints and
does not redo the parameter-dependent geometric center or Diophantine
estimates owned by Installation. The proof agent owns this scalar leaf.

## H5: one actual Hessian and one closed physical spectral bracket

PhysicalSpectralWindow.lean composes H3 and H4 for the SAME supplied
X,F,a,c₀,c₁,l,r,t,q and positive derivative floor μ. Inputs are t in (l,r),
the fixed center equation planeRatio(t)=quadraticSurd(q), and on [l,r]
the actual Ω=0, T.PosDef and μ≤deriv planeRatio conditions. H3 produces H
near t. Transport its ratio germ to nearby derivative germs using Mathlib's
neighborhood filter API; combine that event with H3's actual smooth/phase/
positivity/spectral event. H4 selects L,R strictly inside l,r with t fixed,
puts this event on ALL of [L,R], and creates a NEW positive endpoint margin.
Transfer this bracket to the actual weighted ratio. Its derivative floor
holds on the new closed interval. Consume SpectralCenter's existing scalar
uniqueness/inverse-bound theorem, and identify its witness with the already
fixed t by the actual center equation, before returning the conclusions.
Return the SAME H, actual signed spectral values, ratio, center, uniform
floor, positive margins and inverse bound on this one common new interval.
H, a new frame or a new irrational value is not an input or a second choice.
No assertion is made about the old endpoints or about a Schur-opened family.
The reuse_bridge agent owns this consumer, after H3/H4 are actually checked;
it is outside the frozen fifth-group seven-declaration audit.

## H6: one elected physical right chart and the same realized spectral window

ElectedPhysicalSpectralChart.lean will consume the same real-linear X,F,
the supplied b1,b2, rank(Re T0)>=9, independent actual readings at one g,
and delta>0. These are exactly the upstream election inputs, not an assumed
Hessian, bracket, derivative estimate or right basis. R4 recovers independence
of the original right pair. E2 is called once, keeping its one d=b2 or -b2,
one a,c0,c1, one rational q and one center t. The selected right pair stays
independent by the same sign change. At every old interval point R3 identifies
the actual right-restricted columns with X'P,F'P. The same tests and derivative
floor then feed H5 once to PRODUCE H and an inner closed interval L,R.

The result keeps 0<l<L<t<R<r<delta, the same positive quadraticSurd q,
positive discriminant D and mu=1/sqrt D. It returns one H on the new closed
interval, actual positive/negative spectral values of its weighted operator,
the actual ratio with strict endpoint margins, the same center equation,
uniqueness and inverse bound, and the actual complex right chart's simple
finite root at every real parameter in that same interval. Neither the
frame nor the quadratic value nor the center is selected a second time.

The proof agent's read-only cross-check covered Issue #1 through 7443171380
and the original SignedPencils/Installation boundaries before this contract.
The original owners still produce the initial physical rank/readings,
Schur-opened family, moving-center geometry and Diophantine estimates.
This is a single consumer in the existing owned directory, after H5 succeeds;
it is outside the fourth and fifth frozen publication groups.

## Reuse correction: the opened real right pair is an original producer

The original OpenedCompatibility and OpenedRightFrame sources already define
openedRightCoordinates, rightCoordinateDet, rightCoordinateMatrix and
realImagRightPair. They prove the actual determinant 1-normSq(z), the explicit
real/imaginary coordinates, and preservation of independence and span.
No second definition, determinant proof or frame theorem is claimed here.
At observed public main 390285f369f4 these two sources are not yet published;
their original owner's checkout was inspected read-only and is not imported.
A later thin representation bridge, if needed after publication, can identify
physicalRightColumns M (realImagRightPair b (openedRightCoordinates z)) with
rightChartColumns (physicalRightColumns M b) z. The original frame theorem
must supply any independence/span conclusion.

## H7/H8: one continued physical root and its interpolating Hessian

PhysicalRootHessian.lean has two planned public consumer theorems. H7 takes
the same X,F : E -> W ->linear[real] Matrix iota (Fin 2) real, b : Fin 2 -> W,
base x0, and a GIVEN root function g. Only the four evaluations X(-)(b v)
and F(-)(b v) are assumed smooth on a neighborhood; W has no topology.
Assume g(x0)=0, eventual real C-infinity of g, the actual physical compatibility
curve vanishes at g(x), and the base physical phaseRowGram is positive definite.
Define U(x),V(x) by the existing rightChartColumns at this SAME g(x).
Entrywise real smoothness gives smooth U,V. For two columns, the vanishing
(0,1) compatibility entry and ordinary-transpose skew symmetry give the full
zero matrix. At x0, g=0 identifies the very same original positive Gram.
Call the published H2 once to PRODUCE a smooth symmetric H with H(x)U(x)=V(x)
and positive imaginary weight near x0. The root is never chosen again.

H8 takes the existing R5 hypotheses: the four evaluated families are smooth,
the base actual compatibility entry is zero, its Im T01 is nonzero, and the
base actual Gram is positive definite. Call R5 once for g, then H7 once for H.
Retain g(x0)=0, g's joint local graph uniqueness, actual smooth chart columns,
their full compatibility, and the same smooth positive interpolating H.
Continuity of g at its zero gives norm(g)<1 on a common neighborhood. This
does not claim that the chart root is globally unique after perturbation.

The original root and marked-Hessian producers remain the only existence
proofs used. At public main390285f these are already available; the unpublished
opened-right and Gaussian producers are not imported. The root coordinator
owns this two-theorem consumer after checking Issue #1 through7443250143.
The actual Schur family and its uniform physical speed floors remain with
their original producers. The fourth/fifth/sixth frozen checks exclude H7/H8.

## H9: persistence of the same actual position columns and positive Gram

PhysicalGramPersistence.lean will provide one general finite-column theorem.
Fix U,V : E -> Matrix iota kappa complex, H : E -> Matrix iota iota complex,
a point x0 and the same functions throughout. The domain needs only a topology.
Assume U is continuous at x0, its actual base phaseRowGram(U(x0),V(x0)) is
positive definite, and eventually H is symmetric, H*U=V and its actual
imaginary weight is positive definite. Then eventually U's actual columns
are complex linearly independent and phaseRowGram(U,V) is positive definite.
Neither V nor H needs an additional continuity premise.

Reuse the original published exists_marked_position_pivot at x0 once,
identifying markedPhaseGram with the actual matrix. Its B0*U0=1 implies
injectivity of U0.mulVec and hence independence of its columns. Transport
that property with Mathlib LinearIndependent.eventually along the continuous
column family. At each point use phaseRowGram_eq_weighted and
Matrix.PosDef.conjTranspose_mul_mul_same with the same H and U. No new
determinant-open or compact-unit-sphere positivity proof is introduced.
The reuse_bridge agent owns this leaf after the current main99ded0ab sync
and Issue review through7443319215. It is separate from H7/H8 and can be
applied to their already chosen g,H without selecting either again.

## H10: the same continued root, positive columns and actual signed spectrum

PhysicalRootSpectrum.lean will have one public theorem with exactly the H8
inputs: the four actual evaluated families are smooth near x0, the base
compatibility entry is zero, Im T01 is nonzero, and the base actual Gram is
positive definite. Call H8 once to obtain g,H. Apply H9 to these SAME chart
columns U,V and SAME H; its sole continuity assumption follows from the
returned U smoothness, and g(x0)=0 identifies its base Gram with the input.

On a common neighborhood return all H8 conclusions, including joint local
root uniqueness and norm(g)<1, plus actual U.col independence and actual
T=phaseRowGram(U,V) positive definiteness. Set
Z=sqrtWeightedColumns(phaseImaginaryWeight H,U). The exact existing Gram
identity gives twoColumnGram(Z)=T. Directly consume gramDet_pos_of_posDef,
signed_gram_eigenvalues and spectralRatio_pos to identify p>0>m as actual
spectral values of twoColumnOperator(Z), with positive determinant and
positive ratio p/abs(m)=spectralRatio(Im T01, Re det T).

The proof agent owns this consumer after Issue #1 review through7443454413
and public main44cbd33. Neither g nor H is selected again. Nearby Gram
positivity, a right basis, smoothness of the square root, physical speed
floors and an actual Schur family are not extra inputs. The last two are
still separate upstream obligations; no derivative estimate is claimed here.
H10 is outside the frozen fifth and sixth groups.

## H11: regularity of the actual signed spectral values without a regular square root

PhysicalSpectralSmooth.lean will prove one theorem for arbitrary n : NatInfOmega,
including zero, finite orders, infinity and analytic order. Let X,F be the
actual complex two-column families on a real normed parameter space and H
any matrix-valued function. Assume X,F are C^n at x0, and near x0 the same H
is symmetric, interpolates H*X=F and has positive semidefinite imaginary weight.
Assume Re det(phaseRowGram(X(x0),F(x0)))>0. For the SAME actual
Z(x)=sqrtWeightedColumns(phaseImaginaryWeight(H(x)),X(x)), the signed values
p(x)=spectralPlus(gramCross Z(x),gramDet Z(x)), m(x)=spectralMinus(...), and
p(x)/abs(m(x)) are C^n at x0.

G1c identifies the actual Gram with the physical phaseRowGram in a neighborhood.
Its entries and the real part of its two-by-two determinant are real polynomials
in X,F, including the real-linear conjugation. The strict determinant hypothesis
makes the scalar square-root arguments nonzero. The two existing branch formulas
and contDiffAt_spectralRatio therefore give regularity, transported through the
same Gram germ. H and its CFC square root have no regularity premise. Neither a
new operator nor alternative eigenvalue branch is substituted.

The root owns this leaf after public maincbe58c89 sync and Issue review through
7443504279; the independent audit found no same generic physical regularity
exit in the original published or live P04 sources. The determinant premise
is necessary: the actual diagonal family X(s)=diag(1,s), H=iI, F=iX has
signed values +/-2|s| and a discontinuous totalized ratio at s=0. This is a
boundary example for this auxiliary statement, not a flaw in Theorem 1.
H11 is outside the three-source/four-theorem H7-H10 verification group.

## H12/H13: the actual signed partial derivative and its stable margin

PartialDerivativeFloor.lean will have two public theorems for f : P x real -> real,
where P is any real normed space. Write D(p,t)=deriv(fun s => f(p,s))(t).
H12 assumes joint C^1 at (p0,t0) and D(p0,t0)>0; it returns, in a product
neighborhood of that point, the actual signed inequality D(p0,t0)/2<D(p,t).
H13 takes any compact K in real, joint C^1 at each (p0,t) for t in K, and
the strict bound mu<D(p0,t) throughout K. It returns one p0-neighborhood
on which mu<D(p,t) holds for EVERY t in the SAME K. Empty K is retained.
If the known central bound is only D>=mu>0, the theorem applies at mu/2;
f(p,t)=(mu-p)t shows that retaining the old nonstrict floor is not justified.

Use Mathlib ContDiffAt.fderiv_succ with the actual curried slice and evaluation
point to get continuity of its Frechet derivative, then evaluate at 1 to get
continuity of D. This avoids adding an inner-product or finite-dimensional
condition on P and does not reproduce Installation's angular derivative
formula. For the compact guard use the existing IsCompact.nhdsSet_prod_eq
and neighborhood filter APIs, without a second tube or finite-cover proof.
The original general reserve and B07 absolute-value floor producers remain
unchanged. These two consumers do not construct a physical Schur family or
its central derivative data. The reuse_bridge agent owns them after main
f4314ecd synchronization and Issue review through7443569602; all previous
frozen groups exclude H12/H13.

## H14: the same continued physical ratio on the central slice

PhysicalRootSlice.lean will contain exactly one public theorem,
continuedPhysicalRatio_baseSlice_germ. Its functions A,B : real -> complex
two-column matrices, g : real -> complex and H : real -> square complex
matrices are the ALREADY chosen central restrictions of a joint family.
No new root or Hessian is selected, and no continuity premise is imposed.
Fix X0,F0 : Matrix iota kappa complex and a,c0,c1 : kappa -> real. Near the
interior center t, assume A(s)=X0*C(s) and B(s)=F0*C(s), where
C(s)=realPairColumns a (c0+s*c1). Also assume near t the existing physical
compatibility curve of X0*C(s),F0*C(s) has no complex zero other than zero.
This is the already proved E2 conclusion restricted to a two-sided interior
neighborhood; an endpoint or a single-point equality does not suffice.
Finally assume near t that the SAME H is symmetric, interpolates the SAME
chart columns U=rightChartColumns A g, V=rightChartColumns B g, and has
positive semidefinite imaginary weight.

Actual graph isotropy makes g(s) a zero of the existing curve; E2's zero-only
conclusion therefore identifies g(s)=0 on the central germ. This is only an
internal substitution, not a second central-root or IFT producer. Rewrite
U,V with the actual two-column matches and directly use G1e
weightedPhysicalPair_ratio_germ. Return both the germ equality of the SAME
weighted actual ratio with planeSpectralRatio(X0,F0,a,c0,c1), and equality of
their ordinary derivatives at t. No Gram identity, ratio identity, smooth
square root, regular H, global root uniqueness after perturbation, or
preselected new root is an extra input.

The original reuse_bridge agent owns this one consumer. Before this freeze
main221eb7596850b2416b6cf672b6581335b1846b23 was synchronized: all1196
external source/document/config blobs verified. Issue review is through
7443772892 (304 comments). The original OpenedCompatibility and
OpenedRightFrame remain unpublished in that full tree and uniquely owned
by the original team; neither is copied or imported. H14 is outside the
seventh four-name and eighth three-name verification groups.

## H15: one actual continued ratio, common parameter window and the same target

PhysicalRootWindow.lean will have one public theorem,
exists_uniform_continued_physical_ratio_bracket. Let P be any real normed
parameter space, W a real module without a topology, and iota,kappa finite.
Inputs are the SAME X,F : P x real -> W ->linear[real] Matrix iota (Fin 2) real,
right pair b, base (p0,t), and eventual real C-infinity of their four b
evaluations. Fix X0,F0 : Matrix iota kappa complex, a,c0,c1, q : rational,
l<t<r, and mu>0. On a two-sided central germ, the actual raw right columns
A(p0,s),B(p0,s) must equal X0*C(s),F0*C(s). On that germ the existing curve
has zero set exactly {0}. The same central restricted physical Gram at t
is positive definite and has nonzero imaginary 01 entry. The old plane
ratio has mu<=its ordinary derivative on Icc l r and at t equals
quadraticSurd(q). These are the existing E2 data and the true joint physical
family inputs; neither a continued actual ratio nor its floor is assumed.

Derive the base root from the central zero-set equivalence, then call H10
once for g,H. Pull its event back to the central slice and call H14 for
the same actual ratio germ and derivative. H11 on the existing Gram germ
gives joint C-infinity of that actual ratio; H12 produces a signed partial
derivative bound strictly above mu/2 in a common product neighborhood.
Use Mathlib product-neighborhood APIs, then H4 on the ORIGINAL plane and
old Icc to select l<L<t<R<r and eta>0 inside the SAME good time neighborhood.
Central germ equality identifies its two actual endpoint values. Their
joint continuity preserves the same strict endpoint margins for one p0
neighborhood. There is no second generic compact-reserve producer.

Return the SAME g,H, g(p0,t)=0, their original joint local root uniqueness,
the central actual-ratio germ/target, L,R,eta and eventually in p: both
actual endpoint margins about the SAME quadraticSurd(q), and for EVERY
s in Icc L R, the true signed partial derivative is >mu/2, the actual ratio
is jointly C-infinity, and the H10 actual phase, Gram and signed-spectrum
conditions hold. Directly reuse SpectralCenter for each such p to obtain
one unique interior solution and residual-distance bound with denominator
mu/2. This only gives the mathematical slice center; no new geometric
Schur family or Installation moving-center producer is claimed.

The original proof direct agent owns this consumer after mainbab014fc
(full sha in the claim) synchronization:1215 external files all match their
Git blobs. All307 Issue comments through7443787126 were read. This new
source is excluded from the seventh four-name and eighth three-name checks.
No full preassigned time guard is inferred from the local H10 branch.

## H16: compact bounds for the same actual signed spectral values

PhysicalSpectralBounds.lean will contain one public theorem,
exists_uniform_physical_signed_spectral_bounds. P is any pseudometric
parameter space, K is any compact subset of real (including empty), and
p0 is fixed. Let U,V : P x real -> Matrix iota (Fin 2) complex and
H : P x real -> Matrix iota iota complex be the SAME already chosen maps.
The sole local input is: eventually in p near p0, for every s in K, U,V
are jointly continuous at (p,s), H is symmetric, H*U=V, ImH is positive
semidefinite, and the ACTUAL phaseRowGram(U,V) is positive definite.
No continuity of H or its square root, preassigned Gram equality, or
preassigned spectral bound is assumed. H15 supplies these data on its
returned inner interval without a new root/Hessian choice.

Produce real c,C,rho with 0<c<C and rho>0 such that for every p with
dist(p,p0)<=rho and every s in the SAME K, the actual weighted columns
Z=sqrtWeightedColumns(ImH,U) have c<pplus<C and c<abs(pminus)<C,
pminus<0, and both signed values belong to spectrum(twoColumnOperator Z).

Choose an open host inside the given parameter event. The pointwise G1c
Gram identity rewrites the actual signed values as continuous scalar
formulas in T=phaseRowGram(U,V) on host x K. Ordinary sqrt is continuous
even at zero; no ambient graph germ at the time endpoints is inferred.
Use K as a compact subtype and the existing
Installation.UniformMargins.finiteWindowReserve ONCE for four readings:
pplus, -pminus, 1/(1+abs(pplus)), 1/(1+abs(pminus)), with guard {p0}.
A common c>0 then bounds both reciprocals; C=1+c+1/c gives the common
upper bound and automatically c<C even when K is empty. Existing
signed_gram_eigenvalues supplies membership for the same Z.

The root owns this thin physical consumer after mainb74fc0943d1597a7ea45ca996b894b68a3b8a6b0
and all314 Issue comments through7443878690 were checked. Its external
baseline is the1215 already verified blobs, unchanged by the exact29-file
owned seventh commit. Independent review checked current original P04,
Correction and Installation interfaces: the compact reserve and shifted
divisor estimates already exist and are not reproduced here. This supplies
the actual negative eigenvalue floor for their callers, not arithmetic
nonresonance on a whole continuous interval or a uniform global Schur family.
H16 is excluded from the eighth three-name and ninth two-name scopes.

## H17: one closed parameter ball for the complete same physical window

PhysicalRootReserve.lean will contain one public theorem,
exists_uniform_continued_physical_spectral_reserve. Its type classes and
EVERY input are exactly H15's X,F,b,p0,X0,F0,a,c0,c1,q,l,t0,r,mu and
hlt,htr,hmu,hX,hF,hmatch,hzero,hbase,him,hfloor,hcenter. No new physical,
regularity, rank, compact-ball or arithmetic premise is introduced.

Call H15 once for g,H,L,R,eta and retain its root value, joint root-graph
uniqueness and central actual-ratio germ/target. H15's same returned event
projects to U,V continuity, symmetry/interpolation, ImH positive
semidefiniteness and actual Gram positivity on Icc L R. Apply H16 once to
these SAME U,V,H and K=Icc L R to obtain c,C,rho1. Use Mathlib's existing
Metric.nhds_basis_closedBall.mem_iff on H15's original event to get rho2>0.
Set rho=min(rho1,rho2), with no fresh root, Hessian, time interval, frame or
center election.

Return the original g,H and central/joint-uniqueness conclusions, then
L,R,eta,c,C,rho with l<L<t0<R<r, eta>0, 0<c<C and rho>0. For EVERY
p satisfying dist(p,p0)<=rho, retain H15's same two endpoint margins, all
its pointwise phase/Gram/actual-spectrum/joint-smoothness properties and
signed partial derivative >mu/2 on the WHOLE same Icc L R. Add only the
actual bounds c<lambdaPlus<C and c<abs(lambdaMinus)<C on that interval.
Retain the unique interior quadratic target time and the same residual
bound divided by mu/2. This does not claim the selected time is smooth,
that the closed parameter ball is compact, or that every time satisfies
arithmetic nonresonance.

The original reuse_bridge direct agent owns this thin consumer after
main078f11997b6a2493f372d446d44d1f9b1c704a0b,1249 external Git blobs,
and all321 public comments through7444047860 were checked. The upstream
same-frame physical-reading gap is separately recorded in
PHYSICAL_FAMILY_HANDOFF.md and Issue7444055973. H17 is excluded from all
earlier frozen verification groups, including H16's one-name group.

## H18/H19: preserve the original complete same-frame certificate

PhysicalCrossingCertificate.lean will contain exactly two new public
theorems. H18 exists_physical_crossing_certificate takes precisely E1's
X,F, real Gram rank>=9 and original good-reading hypothesis, without a
time-radius parameter. It calls existing exists_positive_physical_columns
once, transports the same good reading under the allowed common
conjugation, and calls the ORIGINAL exists_positive_crossing_frame once.
It returns the same Xprime,Fprime/common original-or-conjugate choice and
the SAME a,c0,c1, their reading independence, positive S(a,a), positive
S(c0,c0), S(a,c0)=0, and the WHOLE real-line identities
A(a,c0+s*c1)=B(a,c0+s*c1)=0, J(a,c0+s*c1)=s. No a-in-positive-plane
premise is added; original opening does not consume such a premise.

H19 exists_physical_right_crossing_certificate takes exactly E2's real
linear X,F and supplied b1,b2 with the same actual rank/good conditions,
without delta. It calls H18 once and realizes the common conjugation by
one d=b2 or -b2 for BOTH physical tables. It returns this common d,
LinearIndependent real ![b1,d] (from existing R4 and sign transport), and
the identical complete left certificate on columnsOfRealImag(X b1,X d)
and columnsOfRealImag(F b1,F d). It does not make a second frame election.

Minimal owned E1 refactor: retain the ENTIRE public statement byte for
byte; extract only its existing table/frame selection prefix into H18.
The remainder uses H18's same witnesses and existing given-frame spectral
center. E2 and H6 sources stay byte-for-byte unchanged. Archive original
E1 source bytes and hashes before edits, and retain all prior fixed-commit
build/readback evidence as historical records. The new full verification
will query both new names plus E1,E2,H6 (five exact names) and rebuild the
affected consumers from a fresh downloaded publication snapshot. It will
not reuse a previous source hash as evidence for the new proof body.

The original proof direct agent owns the new source and this isolated
proof-prefix refactor. Root reviewed main76c54a399448c57ae01f35382b5da9eb8a97722d,
1310 external baseline blobs, and all332 Issue comments through7444251877.
Root's existing H14/H15 and H16 full gates must finish before E1 is edited.
This repairs the gap in PHYSICAL_FAMILY_HANDOFF.md: callers can pass one
full certificate to the original opening and to given-frame spectral
lemmas, instead of equating independent existential choices. The actual
coordinate-to-Dual bridge and jointly smooth physical X/F construction
remain with the original geometric producer; no opening theorem is
duplicated or imported from unpublished live files. No new success is
claimed at this plan freeze.

## H20/H21: a smooth time for the same actual ratio

The full preimplementation signatures and proof boundaries are frozen in
SMOOTH_TIME_PLAN.md. H20 is one generic residual-to-smooth-time consumer
of the existing original implicit API; H21 calls H17 once and H20 once,
retaining all physical witnesses and returning half the old ball radius.
Only the existing original reuse_bridge and root own these two sources.

## H22/H23: arithmetic reserve at the fixed quadratic target

QUADRATIC_DIOPHANTINE_PLAN.md fixes two complete signatures in the sole
QuadraticDiophantine.lean file. The original proof direct agent consumes
Mathlib Liouville and the original shiftedCurlFloor theorem directly.
The same epsilon depends only on fixed q and precedes all parameters and
occupations; actual physical nonresonance is claimed only at hitting times.

## H24: the actual physical shifted divisors at one smooth time

PHYSICAL_DIVISOR_PLAN.md fixes the full signature for the sole
PhysicalRootDivisors.lean theorem, owned by root. H21 once and H23 once
retain all physical witnesses and add a uniform positive divisor reserve
only at the same smooth hitting time. No new input is added to H21.

## H25/H26/H27: actual four-table formulas and their central identification

PHYSICAL_READINGS_PLAN.md freezes the complete signatures for H25 fixed
material readings and H27 moving material readings. H25 belongs to the
original reuse_bridge agent; H27 belongs to root. CENTRAL_READINGS_PLAN.md
freezes H26, owned by the original proof agent. All three production paths
were absent at plan freeze and independent pre-review. No new agents or
producer ownership changes are involved.

H25 uses the same fixed physical kernel, its Riesz inverse, actual contraction
and canonical metric row coefficient. The supplied primitive angle, right
frame and left frame are jointly smooth; the actual four matrices are outputs.
H26 computes reference tables from the same prescribed Schur target basis
and reduction, then uses three source central germs (angle, right pair, left
rows) and real linearity/R3 to produce both true table matching identities.
It never assumes those desired table identities or independently elects frames.

H27 derives the true material derivative family from the joint raw shape
B(p,x), keeping p fixed in fderiv with respect to x. Existing smooth canonical
metricRowRightInverse plus the same actual primitive fields gives both
physical tables on an open host. It assumes no derivative-family, row-coefficient
or final-matrix smoothness. The geometric construction of the same ambient
stresses and right-null vectors remains upstream, as do the precise metric,
trivialization and reference-table identities needed by the global application.

## H28/H29: same left stress and direct spectral-input bridge

RIESZ_LEFT_READING_PLAN.md freezes H28: one pointwise public theorem
identifies the original left evaluation on the actual Riesz pencil with the
mixed physical stress reading, and identifies annihilation of the pencil
range with the actual contraction vector being zero. It uses the same
Riesz representative in the literal shape kernel. Original proof agent
owns MixedStressLeftReading.lean; B01's pencil and original P04 frame
producers are imported or consumed, not duplicated.

FIXED_MATERIAL_INPUT_PLAN.md freezes H29: one public theorem takes only
the primitive joint smoothness and three central source germs from the same
fixed-material frame. H25 once and H26 once produce H24's two actual
matrix-smoothness germs and simultaneous table match. Fin2 coefficient
vectors bundle the original moving right pair without another election.
Original reuse_bridge owns FixedMaterialSpectralInputs.lean. The original
central compatibility, positivity, nonzero cross entry, slope floor and
quadratic center remain separately identified upstream obligations.


## H30: one crossing certificate supplies the spectral-window inputs

2026-12-05: root owns only CrossingSpectralInputs.lean, one public theorem
exists_spectral_inputs_of_physical_crossing. The complete signature and
dependency chain were frozen in CROSSING_SPECTRAL_INPUT_PLAN.md, SHA256
242ae4cadd2773d794348697717c573a4ca4037906d55b73318008214f41140c,
while the production source did not exist; original audit independently
reviewed it. Fresh main e02599d0e33b32fe7399238ca1b99d7d8a25ff26 has
1536 external source/docs/control blobs verified, 41 changes since the
twelfth baseline. All 395 Issue comments were read through 7445273602.
No new root configuration or other-owner modifications are introduced.

The same H19 positive/orthogonal/full-line crossing certificate, plus
actual hX/hF/hmatch neighborhoods at zero, yields a positive quadratic
center within any positive time budget. Filter neighborhood idempotence
keeps joint C-infinity germs at that center. Existing SpectralCenter is
called once; PhysicalCompatibilityForms and the true physical simple-root
theorem supply the original Gram and all-complex-zero classification.
This returns exactly the remaining H24 inputs without another frame or
right-sign election. P is normed, not assumed complete here. The original
opening still supplies one identified physical frame and its raw germs.
This paragraph records a claim/plan only, not compilation or completion.


## H31: primitive fixed-material readings to the full same-witness reserve

The original proof direct agent owns FixedMaterialDivisorReserve.lean,
one theorem exists_fixedMaterial_physical_shifted_divisor_reserve.
FIXED_MATERIAL_DIVISOR_PLAN.md freezes the complete signature before source
creation; root and original audit checked its H29 calculation block and
its entire H24 conclusion. H29(at zero), H30 and H24 are each applied once.
The supplied H19 certificate is on the very reference matrices calculated
from the same j/Hmetric/Bhat/Dshape/material basis/reduction/right pair.
No second election and no separate q/time/spectral realization are allowed.
Original geometric identification, kernel/nullity and transversality
remain upstream. This records phase-one registration, not compilation.

Frozen H31 plan SHA256: `792edc9475cf3cd632a3af53e8eab78acf32463ac42a3b4d1c5674b69809bc16`.


## H32: actual moving-material first jets supply the same three spectral germs

Original reuse direct agent owns MovingMaterialSpectralInputs.lean, one
public movingMaterial_spectral_input_germs. The complete frozen contract
is MOVING_MATERIAL_INPUT_PLAN.md; root and original proof independently
checked it while the production source was absent. H27 supplies actual
joint regularity from the literal material partial derivative, H26 once
on the fixed reference time slice supplies the two actual central tables.
Six primitive jet/metric/angular/right/stress identities replace any
assumed hX/hF/hmatch output. The original geometric material kernel and
right-null identities remain upstream. No duplicate full reserve theorem.

Frozen H32 plan SHA256: `f5196cec61a74a190b3ad6cfad5fca2c568bf216945c886c371ad86dd16154fd`.
