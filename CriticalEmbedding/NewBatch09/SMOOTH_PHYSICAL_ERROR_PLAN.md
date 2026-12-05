# SE1–4: smooth and symmetric actual physical error sections

Preimplementation graph. The four production sources are absent at this freeze.
Only CriticalEmbedding/NewBatch09 is owned. The root and original three direct
agents review the three complete public heads before registration and production.
The original Theorem 1, full original metric, tangent fibers and both tensor slots
remain unchanged. Paper commit 60a95780c6dbbfca98a43b67b6837965cf17ff1d,
TeX blob c823daa54a9eac94ac2c2fc5926082c84ab415ab remain the fixed source.

## Nodes and nonoverlapping ownership

| Node | File under Normal/ | Owner | Exact output |
|---|---|---|---|
| SE1 | SmoothPhysicalErrors.lean | reuse_bridge | Both actual normalized and raw error sections are smooth genuine Hom-bundle sections when the two endpoint maps and the same forcing section are smooth. |
| SE2 | PhysicalErrorSymmetry.lean | proof | True-target symmetry of W gives symmetry of its literal chart-source extension and of both actual physical errors. |
| SE3 | NormalForcingSymmetry.lean | root | The already proved canonical normal strain identity forces the same W to be symmetric everywhere, with exactly that producer's hypotheses. |
| SE4 | SmoothPhysicalErrorChecks.lean | audit | Three complete heads and their native axioms, reused producers and actual smooth/symmetric interface consumers and boundary regressions. |

Three public theorems, four sources and no new public definitions. SE1 and SE2
are independent; SE3 discharges SE2's actual W symmetry in the previously proved
canonical normal-displacement setting. The errors use the same Tlin, Rchange,
Err and Raw throughout. SE4 consumes them as the existing
Phase1.IsSmoothSymmetricTensor, avoiding another public wrapper theorem.
PC and SP are verified predecessors. No unpublished foreign source is used.

## Reuse before implementation

SE1 uses Reference.exists_smooth_height_gram twice for the actual old and new
map, Mathlib ContMDiff.sub_section and ContMDiff.const_smul_section, and the
existing globalEmbedding contMDiff_const_rescale. The complete project closure
of the chosen height-Gram route has eighteen modules. The other public route,
Convergence.incoming_tensor_total_contMDiff, can specialize to an original
residual but carries twenty-nine modules and a symmetric single-incoming-field
interface. Neither route requires redoing coordinate reconstruction or inventing
a section algebra. continuousTensorSection and its exact two-slot evaluation are
already present. No separate public smooth-Gram or sub/smul conversion is added.

SE2 uses the literal maximalTensorReconstruct in both real tangent slots. Target
symmetry composes with those same forward frames on the source; the fiber is zero
elsewhere. No frame invertibility, maximalAtlas, endpoint smoothness or nonzero
scale is required for this symmetry-only statement. The original metric is
symmetric, and the pinned inducedMetric_isPosSemidef.isSymm works for any map.
Existing BilinForm.IsSymm.sub/smul prove the actual algebra in each fiber.
The original smoothing symmetry producer concerns a different convolution output.

SE3 directly reuses inImage_normal_strain_eq_of_tsupport and
symmetricGram_swap_slots. normalMixedTensor is twice the symmetric pairing of
the actual derivatives. Evaluate the existing full identity in both slot orders;
its common scalar mu inverse is never cancelled. Only negation of the two W
values is cancelled. Hence mu=0 is included. The original SP hypotheses are
sufficient inherited hypotheses, not claimed necessary for W symmetry. A weaker
Hessian/range-only route would be mathematically possible but is not reproved or
registered here. The existing private twice_symmetricGram is not exported.

A nonzero constant alternating form in dimension two is smooth and not symmetric;
smoothness alone therefore cannot supply the symmetric correction interface.
At mu=0, the actual endpoints coincide: Raw=0 and Err=-Tlin. This preserves the
need for forcing symmetry for Err. Zero-dimensional slots and empty manifolds
are not excluded. No positivity, new norm, connection, global frame, orientation,
connectedness or nonemptiness hypothesis is introduced.

## Verification and remaining edges

Root alone runs one finite shared-lock batch: lake build the complete SE checks
and existing root, then fresh strict Lean processes for all four sources. The
precommand helper archives sources and runner, and the runner hashes all actual
recursive project imports and controls before and after every command. All actual
failures are retained. Full types and native #print axioms must be verified;
no sorry/admit/custom axioms or linter disabling. The other three agents do not
compile and do not create any further agents. Publication uses latest main,
expected_sha and force=false; complete immutable payload readback is mandatory.

This layer adds regularity and symmetry of the already constructed errors. It
does not create the incoming material estimate, global geometric floors, Q04
joint choices, cross-chart interior transition prices, the complete stage
iteration, residual convergence or preservation of embedding. All remain with
their existing owners. Neither these local boundaries nor any earlier shortcut
counterexample is asserted to be an irreparable flaw in the paper.

## SE1 complete head

Reviewed scratch SHA-256 `47a1386207550b568f5c930a2e6c19521be1bd6d488f4010b05b5277a1864cd8`.

```lean
import CriticalEmbedding.Reference.MetricReserve
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates

noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology
namespace CriticalEmbedding.NewBatch09
open Installation Convergence.Smoothing Correction.Phase1
set_option autoImplicit false
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => ChartForm D
local notation "SectionM" => TensorSection (I := IM) (M := M)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

theorem physicalResidualErrors_contMDiff_sections
    (g : MetricM) (μ : ℝ) (F N : M → Y)
    (hF : ContMDiff IM 𝓘(ℝ,Y) ∞ F) (hN : ContMDiff IM 𝓘(ℝ,Y) ∞ N)
    (T : (x : M) → TangentForm D x)
    (hT : ContMDiff IM (𝓘(ℝ,D).prod 𝓘(ℝ,Form)) ∞
      (fun x => TotalSpace.mk' Form x (T x))) :
    let Tlin : SectionM := fun x => (T x).toLinearMap₁₂
    let Rchange := originalResidual g (F + μ • N) - originalResidual g F
    let Err := (μ ^ 2)⁻¹ • Rchange - Tlin
    let Raw := Rchange - μ ^ 2 • Tlin
    ContMDiff IM (𝓘(ℝ,D).prod 𝓘(ℝ,Form)) ∞
        (fun x => TotalSpace.mk' Form x (continuousTensorSection Err x)) ∧
      ContMDiff IM (𝓘(ℝ,D).prod 𝓘(ℝ,Form)) ∞
        (fun x => TotalSpace.mk' Form x (continuousTensorSection Raw x))

end CriticalEmbedding.NewBatch09
```

## SE2 complete head

Reviewed scratch SHA-256 `ecf81d9fc8bf539a077a5abc700493020b59efa372440b99fa391a2d6cff5f2d`.

```lean
import CriticalEmbedding.Convergence.Smoothing.TensorSectionCoordinates

noncomputable section
open Set Bundle Manifold
open scoped Classical ContDiff
namespace CriticalEmbedding.NewBatch09
open Convergence.Smoothing Installation Correction.Phase1
set_option autoImplicit false
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "D" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,D)
local notation "Form" => ChartForm D
local notation "SectionM" => TensorSection (I := IM) (M := M)
local notation "MetricM" => ContMDiffRiemannianMetric IM ∞ D (TangentSpace IM : M → Type _)

theorem chartSourceTensor_physicalErrors_isSymmetric
    (a : OpenPartialHomeomorph M D) (W : D → Form)
    (hW : ∀ z ∈ a.target, (W z).toLinearMap₁₂.IsSymm)
    (g : MetricM) (μ : ℝ) (F Nphys : M → Y) :
    let T : (x : M) → TangentForm D x := fun x =>
      if x ∈ a.source then maximalTensorReconstruct a W x else 0
    let Tlin : SectionM := fun x => (T x).toLinearMap₁₂
    let Rchange := originalResidual g (F + μ • Nphys) - originalResidual g F
    let Err := (μ ^ 2)⁻¹ • Rchange - Tlin
    let Raw := Rchange - μ ^ 2 • Tlin
    IsSymmetricSection Tlin ∧ IsSymmetricSection Err ∧ IsSymmetricSection Raw

end CriticalEmbedding.NewBatch09
```

## SE3 complete head

Reviewed scratch SHA-256 `f06ef6cdd648c9917d67ca87a94bce3bcf585e936a229c2f0db8fd529e8a0207`.

```lean
import CriticalEmbedding.NewBatch09.Normal.SupportedNormalStrain
import CriticalEmbedding.NewBatch09.SymmetricGramSeries

/-! Global normality and the complete normalized strain of the same
canonical displacement when the forcing has a true closed-support buffer. -/

noncomputable section
open Set
open scoped BigOperators ContDiff

namespace CriticalEmbedding.NewBatch09

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {n p q : ℕ}
local notation "Form" => E n →L[ℝ] E n →L[ℝ] ℝ

private local instance dualNorm : NormedAddCommGroup (E n →L[ℝ] ℝ) := inferInstance
private local instance dualSpace : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance formNorm : NormedAddCommGroup Form := ContinuousLinearMap.toNormedAddCommGroup
private local instance formSpace : NormedSpace ℝ Form := inferInstance

theorem inImage_forcing_isSymmetric_of_tsupport (μ : ℝ) (F : E n → E p)
    (U : Fin q → E n → E p) (W : E n → Form) {O : Set (E n)} (hO : IsOpen O)
    (hbuf : tsupport W ⊆ O)
    (hF : ContDiffOn ℝ 2 F O) (hU : ∀ i, DifferentiableOn ℝ (U i) O)
    (hn : ∀ i, ∀ x ∈ O, U i x ∈ (LinearMap.range (fderiv ℝ F x).toLinearMap)ᗮ)
    (hrow : ∀ i, ContDiffOn ℝ 1 (normalizedNormalShapeRow μ F (U i)) O)
    (hW : ContDiffOn ℝ 1 W O)
    (hinj : ∀ x ∈ O, Function.Injective (normalRowEntryMap μ F U x))
    (himage : ∀ x ∈ O, bilinearEntries n (W x) ∈ (normalRowEntryMap μ F U x).range) :
    ∀ x, (W x).toLinearMap₁₂.IsSymm

end CriticalEmbedding.NewBatch09
```
