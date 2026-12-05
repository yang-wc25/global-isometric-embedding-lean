# SM1–4: the actual chart smoothing produces the supported history price

Preimplementation graph: all four production paths listed here are absent
when this plan is written. The original three direct agents and coordinator
reviewed all four public heads before this graph. A fresh main/claims check
and Issue registration must precede production. Only
`CriticalEmbedding/NewBatch09/Normal/` is claimed. No original Convergence,
Correction or other window's producer is reassigned or edited.

## Exact new edge and reuse boundary

HC prices the full uncompensated change of the independently specified
original metric, but takes the actual history velocity table as an input.
This scope produces that table from the unchanged original
`chartSmoothing` and the physical current/comparison maps. It neither
constructs a new smoothing operator nor assumes a bound on its error.

The fixed manuscript is `60a95780c6dbbfca98a43b67b6837965cf17ff1d`,
TeX blob `c823daa54a9eac94ac2c2fc5926082c84ab415ab`. Its displacement
moments and historical cross appear around lines 3530–3559; the iteration
width relation is around 3483–3491. The existing native and manifold
scalar history consumers remain reusable original-owner interfaces. Their
fixed-slot estimates are not substituted for a full operator bound.

| Leaf | Actual existing producer | Use here |
|---|---|---|
| Moment | `Smoothing.chartSmoothing_weighted_mom2` | The same manifold Wold, canonical kernel, width, partition, atlas and cutoffs produce the real (j+1)-st coordinate error derivative. |
| Common price | `Smoothing.displacement_moment_cost_le_uniform` and `uniformMomentCost_pos` | One explicit finite grade price with the displacement source bound and tensor price zero. |
| Width | `Convergence.widthRatio_moment_le` | The actual ratio delta/u controls every order j≤J≤m with the same power h^(epsilon*(m+2)). |
| Real derivative | `norm_iteratedFDeriv_fderiv` | The original operator norm of each history-velocity jet equals the next actual position-derivative norm. |
| Physical identity | `Correction.Phase1.smoothed_iterate_displacement_difference` | The same reference and signed mu identify the actual history error from the two physical endpoint germs. |
| Germ transport | Mathlib `Filter.EventuallyEq.fderiv` and `.iteratedFDeriv` | All actual jets agree at each observed support point, without declaring the chart inverse globally smooth. |
| Output | HC3 `inImage_frame_originalResidual_change_jetBudget` | Pay both full ordered history terms for the same actual canonical normal update, with H produced internally. |

The original Mathlib/globalEmbedding pins and lakefile remain unchanged.
No new definition, axiom, placeholder, external estimate typeclass or
replacement norm is introduced. The scope adds four public theorems in
three producer files and one independent check file.

## Small dependency graph and ownership

| Node | File / owner | Exact output and remaining input |
|---|---|---|
| SM1 | `Normal/SmoothingHistoryBudget.lean` / original reuse_bridge | The actual smoothing discrepancy's velocity WeightedJetBound on arbitrary Q inside one genuine observing chart. Geometry and the Wold source table are still real inputs. |
| SM2a | `Normal/ChartHistoryGerms.lean` / original proof | From the same Fstar and mu, two true physical endpoint germs and F-Fbar=mu*Werr, obtain the germ of that same Werr. |
| SM2b | same file / original proof | Transfer the actual velocity table through those germs using original Mathlib derivative locality. |
| SM3 | `Normal/SmoothedMetricChangeBudget.lean` / root | SM1+SM2 remove HC3's furnished H/table while retaining its actual frame, row, forcing, floor, normality and image inputs. |
| SM4 | `Normal/SmoothingHistoryChecks.lean` / original audit | Complete four public types and native axiom queries, with independent scale, reference and observation-boundary review. |

Each proof is a bounded composition of the listed existing interfaces.
The coordinator remains the sole compiler and uploader; no extra agent,
second compiler flow, scheduler or automatic wake-up is created.

## SM1: actual smoothing, one observing chart, arbitrary support observations

M and the atlas index type need not be finite or compact. The smooth
partition is locally finite. Only the active charts at points of Q pay the
overlap, partition and transition tables or require the double-radius
buffer and plateau. Q need not be open, closed, compact or nonempty.
The exact price is
`uniformMomentCost m L P D 0 B * u^2 * h^(epsilon*(m+2))`.
The cost formula contains only the supplied order, geometry/source prices
and overlap count; this theorem does not produce uniform geometry prices
across a future family. No sign on epsilon, h≤1 or u≤1 is added.

```lean
import CriticalEmbedding.Convergence.Smoothing.UniformMomentCosts
import CriticalEmbedding.Convergence.ErrorTransferJets
import CriticalEmbedding.Installation.Bridges

noncomputable section
open Set MeasureTheory Manifold IsManifold GlobalEmbedding.Offline
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.Installation
open scoped ContDiff

namespace CriticalEmbedding.NewBatch09

theorem chartSmoothing_history_weightedJetBound
    {M V ι : Type*} [TopologicalSpace M] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (d m J : ℕ) (hJm : J ≤ m) [ChartedSpace (E d) M]
    (π : SmoothPartitionOfUnity ι 𝓘(ℝ,E d) M univ)
    (e : ι → OpenPartialHomeomorph M (E d))
    (he : ∀ i, e i ∈ maximalAtlas 𝓘(ℝ,E d) ∞ M)
    (hπ : π.IsSubordinate (fun i => (e i).source))
    (θ : ι → E d → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hc : ∀ i, HasCompactSupport (θ i)) (hs : ∀ i, tsupport (θ i) ⊆ (e i).target)
    (Wold : M → V) (hW : ContMDiff 𝓘(ℝ,E d) 𝓘(ℝ,V) ∞ Wold)
    (a : OpenPartialHomeomorph M (E d)) (ha : a ∈ maximalAtlas 𝓘(ℝ,E d) ∞ M)
    {Q : Set (E d)} (hQ : Q ⊆ a.target)
    (δ : {r : ℝ // 0 < r}) {b u h ε : ℝ} (hb : 0 < b) (hb1 : b ≤ 1)
    (hu : 0 < u) (hh : 0 < h) (hbwidth : b = u * h^ε) (hratio : (δ : ℝ)/u ≤ h^ε)
    (L : ℕ) {P D B : ℝ} (hP0 : 0 ≤ P) (hD0 : 0 ≤ D) (hB0 : 0 ≤ B)
    (hL : ∀ z ∈ Q, (π.fintsupport (a.symm z)).card ≤ L)
    (hP : ∀ z ∈ Q, ∀ i ∈ π.fintsupport (a.symm z), ∀ k ≤ J+1,
      ‖iteratedFDeriv ℝ k ((π i) ∘ a.symm) z‖ ≤ P)
    (hD : ∀ z ∈ Q, ∀ i ∈ π.fintsupport (a.symm z), ∀ k, 1 ≤ k → k ≤ J+1 →
      ‖iteratedFDeriv ℝ k ((e i) ∘ a.symm) z‖ ≤ D^k)
    (hbuffer : ∀ z ∈ Q, ∀ i ∈ π.fintsupport (a.symm z),
      Metric.ball (e i (a.symm z)) (2*b) ⊆ (e i).target)
    (hplateau : ∀ z ∈ Q, ∀ i ∈ π.fintsupport (a.symm z),
      EqOn (θ i) (fun _ => 1) (Metric.ball (e i (a.symm z)) (2*b)))
    (hsource : ∀ z ∈ Q, ∀ i ∈ π.fintsupport (a.symm z),
      ∀ w ∈ Metric.ball (e i (a.symm z)) (2*b),
        u^m * ‖iteratedFDeriv ℝ (m+3) (Wold ∘ (e i).symm) w‖ ≤ B) :
    let S := chartSmoothing volume (scaledMomentKernel b (smoothingKernel d m)) π e θ Wold
    WeightedJetBound J δ Q (fderiv ℝ (fun z => Wold (a.symm z) - S (a.symm z)))
      (uniformMomentCost m L P D 0 B * u^2 * h^(ε * ((m+2 : ℕ) : ℝ)))

```

## SM2: the same physical history through genuine chart germs

The algebraic layer does not require a maximal chart, compactness or global
coordinate regularity; those are supplied exactly where SM1 uses them.
Its two physical endpoint identifications have the same Fstar, mu and a.
A full neighborhood equality at each observation is used before taking
any derivative. The second theorem transfers a genuine velocity table,
not an assumed bound on a different coordinate representative.

```lean
import CriticalEmbedding.Correction.Phase1.PhysicalDefectBounds
import CriticalEmbedding.Installation.Bridges

noncomputable section
open Set Filter
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1
open scoped Topology

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false

variable {n p : ℕ} {M : Type*} [TopologicalSpace M]
local notation "D" => E n
local notation "V" => E p

theorem chartHistoryError_eventuallyEq
    (a : OpenPartialHomeomorph M D) (Fstar Wman SW : M → V) (F Fbar Werr : D → V)
    (μ : ℝ) (hμ : μ ≠ 0) (hdiff : F - Fbar = μ • Werr) {Q : Set D}
    (hcur : ∀ x ∈ Q, F =ᶠ[𝓝 x] (Fstar + μ • Wman) ∘ (a.symm : D → M))
    (hbar : ∀ x ∈ Q, Fbar =ᶠ[𝓝 x] (Fstar + μ • SW) ∘ (a.symm : D → M)) :
    ∀ x ∈ Q, Werr =ᶠ[𝓝 x] (Wman - SW) ∘ (a.symm : D → M)

theorem chartHistoryVelocity_weightedJetBound_of_germs
    (a : OpenPartialHomeomorph M D) (Wman SW : M → V) (Werr : D → V) {Q : Set D}
    (hg : ∀ x ∈ Q, Werr =ᶠ[𝓝 x] (Wman - SW) ∘ (a.symm : D → M))
    (J : ℕ) (δ : {r : ℝ // 0 < r}) {H : ℝ}
    (hsrc : WeightedJetBound J δ Q
      (fderiv ℝ ((Wman - SW) ∘ (a.symm : D → M))) H) :
    WeightedJetBound J δ Q (fderiv ℝ Werr) H

end CriticalEmbedding.NewBatch09
```

## SM3: original residual of the same native update, with H produced

Here W is the tensor forcing and Wold is the manifold displacement. They
are different data. Q is exactly tsupport W. The comparison germ contains
the literal original chartSmoothing used by SM1, including the same kernel
order m, width b, partition, atlas, cutoffs and Wold. The independently
prescribed g remains on the native Euclidean material domain, with ambient
dimension exactly criticalDim n. No global metric pullback or gluing is
inferred from these local identifications. The frame coefficient and
position prices are still produced by HC3, not supplied as output tables.

```lean
import CriticalEmbedding.NewBatch09.Normal.FrameMetricChangeBudget
import CriticalEmbedding.NewBatch09.Normal.SmoothingHistoryBudget
import CriticalEmbedding.NewBatch09.Normal.ChartHistoryGerms

noncomputable section
open Set Filter Manifold Bundle MeasureTheory GlobalEmbedding.Offline
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.NewBatch09
open Installation Installation.NativeAccelerationJets Convergence Convergence.Smoothing
set_option autoImplicit false
variable {n q : ℕ}
local notation "D" => E n
local notation "V" => E (criticalDim n)
local notation "Form" => D →L[ℝ] D →L[ℝ] ℝ
local notation "IM" => 𝓘(ℝ, D)

theorem inImage_frame_smoothed_originalResidual_change_jetBudget
    (g : ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : D → Type _))
    (μ : ℝ) (hμ : μ ≠ 0) (F Fbar Werr : D → V)
    (hF : ContDiff ℝ ∞ F) (hFbar : ContDiff ℝ ∞ Fbar)
    (hWerr : ContDiff ℝ ∞ Werr) (hdiff : F - Fbar = μ • Werr)
    (frame : D → E q →L[ℝ] V) (strength : D → E q →L[ℝ] E q)
    (W : D → Form) {O : Set D} (hO : IsOpen O) (hbuf : tsupport W ⊆ O)
    (J : ℕ) (δ : {r : ℝ // 0 < r}) (a T KE KA : ℝ) (R : Fin q → ℝ)
    (ha : 0 < a)
    (hframe : ContDiffOn ℝ ∞ frame O)
    (hstrength : ContDiffOn ℝ ∞ strength O)
    (hW : ContDiffOn ℝ ∞ W O)
    (hrow : ∀ i, ContDiffOn ℝ ∞
      (normalizedNormalShapeRow μ Fbar
        (fun x => frame x (strength x (EuclideanSpace.single i 1)))) O)
    (hn : ∀ i, ∀ x ∈ O, frame x (strength x (EuclideanSpace.single i 1)) ∈
      (LinearMap.range (fderiv ℝ Fbar x).toLinearMap)ᗮ)
    (hfloor : ∀ x ∈ O, ∀ v : E q, a * ‖v‖ ≤
      ‖normalRowSynthesis μ Fbar
        (fun i y => frame y (strength y (EuclideanSpace.single i 1))) x v‖)
    (himage : ∀ x ∈ O, bilinearEntries n (W x) ∈
      (normalRowEntryMap μ Fbar
        (fun i y => frame y (strength y (EuclideanSpace.single i 1))) x).range)
    (hR : ∀ i, WeightedJetBound (J+1) δ O
      (normalizedNormalShapeRow μ Fbar
        (fun x => frame x (strength x (EuclideanSpace.single i 1)))) (R i))
    (hT : WeightedJetBound (J+1) δ O W T)
    (hE : WeightedJetBound (J+1) δ O frame KE)
    (hA : WeightedJetBound (J+1) δ O strength KA)
    {M ι : Type*} [TopologicalSpace M] [ChartedSpace D M]
    (m : ℕ) (hJm : J ≤ m)
    (π : SmoothPartitionOfUnity ι IM M univ)
    (atlas : ι → OpenPartialHomeomorph M D)
    (hatlas : ∀ i, atlas i ∈ IsManifold.maximalAtlas IM ∞ M)
    (hπ : π.IsSubordinate (fun i => (atlas i).source))
    (θ : ι → D → ℝ) (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (hc : ∀ i, HasCompactSupport (θ i))
    (hs : ∀ i, tsupport (θ i) ⊆ (atlas i).target)
    (Fstar Wold : M → V) (hWold : ContMDiff IM 𝓘(ℝ,V) ∞ Wold)
    (aobs : OpenPartialHomeomorph M D)
    (haobs : aobs ∈ IsManifold.maximalAtlas IM ∞ M)
    (hQ : tsupport W ⊆ aobs.target)
    {b u h ε : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hu : 0 < u) (hh : 0 < h)
    (hbwidth : b = u * h^ε) (hratio : (δ : ℝ)/u ≤ h^ε)
    (L : ℕ) {CP CT BW : ℝ} (hCP0 : 0 ≤ CP) (hCT0 : 0 ≤ CT) (hBW0 : 0 ≤ BW)
    (hL : ∀ z ∈ tsupport W, (π.fintsupport (aobs.symm z)).card ≤ L)
    (hCP : ∀ z ∈ tsupport W, ∀ i ∈ π.fintsupport (aobs.symm z), ∀ k ≤ J+1,
      ‖iteratedFDeriv ℝ k ((π i) ∘ aobs.symm) z‖ ≤ CP)
    (hCT : ∀ z ∈ tsupport W, ∀ i ∈ π.fintsupport (aobs.symm z),
      ∀ k, 1 ≤ k → k ≤ J+1 →
        ‖iteratedFDeriv ℝ k ((atlas i) ∘ aobs.symm) z‖ ≤ CT^k)
    (hbuffer : ∀ z ∈ tsupport W, ∀ i ∈ π.fintsupport (aobs.symm z),
      Metric.ball (atlas i (aobs.symm z)) (2*b) ⊆ (atlas i).target)
    (hplateau : ∀ z ∈ tsupport W, ∀ i ∈ π.fintsupport (aobs.symm z),
      EqOn (θ i) (fun _ => 1) (Metric.ball (atlas i (aobs.symm z)) (2*b)))
    (hsource : ∀ z ∈ tsupport W, ∀ i ∈ π.fintsupport (aobs.symm z),
      ∀ w ∈ Metric.ball (atlas i (aobs.symm z)) (2*b),
        u^m * ‖iteratedFDeriv ℝ (m+3) (Wold ∘ (atlas i).symm) w‖ ≤ BW)
    (hcur : ∀ x ∈ tsupport W,
      F =ᶠ[𝓝 x] (Fstar + μ • Wold) ∘ (aobs.symm : D → M))
    (hbar : ∀ x ∈ tsupport W,
      Fbar =ᶠ[𝓝 x]
        (Fstar + μ • chartSmoothing volume
          (scaledMomentKernel b (smoothingKernel n m)) π atlas θ Wold) ∘
            (aobs.symm : D → M)) :
    let H := uniformMomentCost m L CP CT 0 BW * u^2 * h^(ε * ((m+2 : ℕ) : ℝ))
    let N := inImageNormalDisplacement μ Fbar
      (fun i x => frame x (strength x (EuclideanSpace.single i 1))) W
    let P := 2^(J+1) * (2^(J+1) * KE * KA) *
      halfCoefficientJetBudget (J+1) a (Real.sqrt (n : ℝ) * ∑ i, R i)
        (Real.sqrt (n : ℝ) * T)
    let e := OpenPartialHomeomorph.refl D
    JetBudget J δ Set.univ Set.univ
      (fun x => chartHistoryTensor g μ (F + μ • N) e x -
        chartHistoryTensor g μ F e x - W x)
      (2^J * ((P / (δ : ℝ))^2 + 2 * H * (P / (δ : ℝ))))

end CriticalEmbedding.NewBatch09
```

## Independent review and necessary boundaries

For n>0 a finite family of compactly supported chart cutoffs cannot have
plateaux covering all of Euclidean space. A compact-manifold finite atlas
existence theorem must not be instantiated on that entire noncompact
space. SM1 uses the original locally finite partition and only the active
support observations. On a compact manifold one may instead supply one
actual observing chart and its true target buffer. Neither option requires
a globally smooth inverse chart on all of E n.

The same reference matters. In one real dimension with identity chart and
Wold=0, the actual smoothing of Wold is zero. If different endpoint
references were allowed, choose Fstar1=0 and Fstar2=-mu*t. Then F=0,
Fbar=-mu*t and Werr=t obey F-Fbar=mu*Werr, while the true history derivative
is one and the smoothing discrepancy is zero. Likewise mu=0 permits
F=Fbar=Fstar=Wold=0 with arbitrary Werr=t, so cancellation requires mu nonzero.
These examples reject invalid shortcuts, not the manuscript's main theorem.

For a general observation set such as Q={0}, equality of endpoint values
alone does not identify derivatives: F=mu*t, Fbar=0 and Werr=t give zero
endpoint values but nonzero history velocity. The germ interface avoids an
extra regularity/closure argument. In the special case Q is the support of
a smooth forcing and both compared fields have sufficiently continuous
jets, equality on the nonzero open set may extend jets to its closure;
we do not claim that germs are the unique logically possible interface in
that special situation.

The independent check file prints four complete public types, their actual
kernel closures and the four principal reused moment/width/physical
exports. Regressions must address a concrete scale, reference, sign or
observation risk, with no new public regression names. Actual shared-lock
Lake and fresh warnings-as-errors source processes must finish before any
verified count is increased. Failed runs retain their original source and
runner snapshots, output and exit status. The historical HC scope is kept
separate from this producer scope.

Still upstream: genuine common geometric floors and image membership,
uniform frame/shape/source/transition tables from the construction, the
physical chart germs or their actual cutoff extensions, global manifold
assembly, the Q04 iteration exponents for all stages, residual-to-zero and
embedding separation. Theorem 1 is not proved by this conditional local
composition. No fatal mathematical counterexample has been established.
