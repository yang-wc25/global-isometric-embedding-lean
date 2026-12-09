import CriticalEmbedding.Convergence.PhysicalShapeRowInverse
import CriticalEmbedding.Convergence.PhysicalFeedbackReferenceJets

/-! The terminal and analytic estimates are read on a single native chart of
the comparison. In particular the stress field for a feedback solve is computed
from the transported whole frame and its held strength. The analytic domain is
open. Finite-order prices are inspected only at the prescribed samples. -/
noncomputable section
open Function Set Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open scoped ContDiff BigOperators Topology
namespace CriticalEmbedding.Convergence
open Installation Installation.FirstJetClass Installation.PolarGap Installation.NativeAccelerationJets
open Installation.TerminalMetricBudget Installation.TerminalShapeBudget
open Installation.DonorGramJets (nativeScale)
open Smoothing NewBatch09 CriticalEmbedding.Phase1 Correction.Phase1
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Q" => E q

private local instance psrgDualXNorm : NormedAddCommGroup (X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance psrgDualXSpace : NormedSpace ℝ (X →L[ℝ] ℝ) := inferInstance
private local instance psrgChartFormNorm : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance psrgChartFormSpace : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] ℝ) := inferInstance
private local instance psrgBilinEntryNorm :
    NormedAddCommGroup ((X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance psrgBilinEntrySpace :
    NormedSpace ℝ ((X →L[ℝ] X →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n × Fin n)) := inferInstance
private local instance psrgValMapNorm : NormedAddCommGroup (X →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance psrgValMapSpace : NormedSpace ℝ (X →L[ℝ] Y) := inferInstance
private local instance psrgValHessNorm : NormedAddCommGroup (X →L[ℝ] X →L[ℝ] Y) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance psrgValHessSpace : NormedSpace ℝ (X →L[ℝ] X →L[ℝ] Y) := inferInstance
private local instance psrgHessReadNorm :
    NormedAddCommGroup ((X →L[ℝ] X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance psrgHessReadSpace :
    NormedSpace ℝ ((X →L[ℝ] X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ)) := inferInstance
private local instance psrgHessPairNorm :
    NormedAddCommGroup (Y →L[ℝ] (X →L[ℝ] X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance psrgHessPairSpace :
    NormedSpace ℝ (Y →L[ℝ] (X →L[ℝ] X →L[ℝ] Y) →L[ℝ] (X →L[ℝ] X →L[ℝ] ℝ)) := inferInstance

/-- Geometry of one physical carrier. The phases, kernel chart and sampled
determinant are chosen on the same stress field after the geometry is priced. -/
structure PhysicalSourceRowGeometry {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare X) (μ : ℝ) (G : X → Y)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q) (Ω Z : Set X)
    (ell Δ : ℝ) (N : ℕ) (cG G₀ R₀ R_B F₀ E₀ : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ G Ω
  immersion : ∀ x ∈ Ω, Function.Injective (fderiv ℝ G x)
  gram : ∀ x ∈ Z, ∀ v : X, cG*‖v‖^2 ≤ ‖fderiv ℝ G x v‖^2
  position : ∀ i ≤ N, ∀ x ∈ Z, ell^i*‖iteratedFDeriv ℝ (i+1) G x‖ ≤ G₀
  rowSmooth : ContDiffOn ℝ ∞ (physicalMaterialShapeRow j μ G frame strength) Ω
  onto : ∀ x ∈ Ω, Function.Surjective (physicalMaterialShapeRow j μ G frame strength x)
  reading : ∀ x ∈ Ω, PhysicalRowReading j μ G frame strength (physicalMaterialShapeRow j μ G frame strength) x
  normal : ∀ x ∈ Ω, ∀ v, frame x (strength x v) ∈ firstJetNormal (fderiv ℝ G x)
  components : ∀ i, ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i)) Ω
  rows : ∀ d, 1 ≤ d → d ≤ N → ∀ x ∈ Z, (∑ i : Fin q, ell^d*‖iteratedFDeriv ℝ d
    (normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i)) x‖) ≤ R₀*Δ
  frameSmooth : ContDiffOn ℝ ∞ frame Ω
  strengthSmooth : ContDiffOn ℝ ∞ strength Ω
  inverse : ∀ x ∈ Z, ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
    (physicalMaterialShapeRow j μ G frame strength x)‖ ≤ R_B
  frameJets : ∀ d ≤ N, ∀ x ∈ Z, ell^d*‖iteratedFDeriv ℝ d frame x‖ ≤ F₀ ∧
    ell^d*‖iteratedFDeriv ℝ d strength x‖ ≤ E₀

/-- The strengthened frame of this carrier inherits the product of its
two sampled jet prices at the same scale. -/
theorem PhysicalSourceRowGeometry.strengthenedFrame_jets {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G : X → Y}
    {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q} {Ω Z : Set X}
    {ell : {s : ℝ // 0 < s}} {Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geom : PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₀)
    (openDomain : IsOpen Ω) (samples : Z ⊆ Ω) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) :
    ContDiffOn ℝ ∞ (fun x ↦ (frame x).comp (strength x)) Ω ∧
      JetBudget N ell Ω Z (fun x ↦ (frame x).comp (strength x)) (2^N*F₀*E₀) := by
  have frameBudget : JetBudget N ell Ω Z frame F₀ :=
    ⟨geom.frameSmooth.of_le (by simp),hF,fun d hd x hx ↦ (geom.frameJets d hd x hx).1⟩
  have strengthBudget : JetBudget N ell Ω Z strength E₀ :=
    ⟨geom.strengthSmooth.of_le (by simp),hE,fun d hd x hx ↦ (geom.frameJets d hd x hx).2⟩
  exact ⟨geom.frameSmooth.clm_comp geom.strengthSmooth,
    JetBudget.bilinear (f := frame) (g := strength) openDomain samples (ContinuousLinearMap.compL ℝ Q Q Y)
      (ContinuousLinearMap.norm_compL_le ℝ Q Q Y) frameBudget strengthBudget⟩

/-- At order zero use the observed row norm. At every positive order each
row is bounded by the carrier's sum of nonnegative row costs. -/
theorem PhysicalSourceRowGeometry.shapeRow_jets {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G : X → Y}
    {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q} {Ω Z : Set X}
    {ell : {s : ℝ // 0 < s}} {Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {N : ℕ}
    (geom : PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₀)
    (rowZero : Fin q → ℝ) (nonneg : ∀ i, 0 ≤ rowZero i)
    (value : ∀ i, ∀ x ∈ Z, ‖normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i) x‖ ≤ rowZero i)
    (i : Fin q) : WeightedJetBound N ell Z
      (normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i)) (max (rowZero i) (R₀*Δ)) := by
  refine ⟨(nonneg i).trans (le_max_left ..),?_⟩
  intro d hd x hx
  cases d with
  | zero =>
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using (value i x hx).trans (le_max_left _ (R₀*Δ))
  | succ k =>
    let fee := fun l : Fin q ↦ (ell:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1)
      (normalizedNormalShapeRow μ G (physicalShapeColumns frame strength l)) x‖
    have single : fee i ≤ ∑ l, fee l := Finset.single_le_sum (f := fee)
      (fun l _ ↦ mul_nonneg (pow_nonneg ell.2.le _) (norm_nonneg _)) (Finset.mem_univ i)
    exact (single.trans (geom.rows (k+1) (Nat.succ_le_succ (Nat.zero_le k)) hd x hx)).trans (le_max_right ..)

section SelectedWidth
open scoped NNReal
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- The positive-order row budget at the mean width pays the unweighted
first derivative and the buffered budget at any narrower selected width. -/
theorem PhysicalSourceRowGeometry.at_selected_width
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G : X → Y}
    {frame : X → E q →L[ℝ] Y} {strength : X → E q →L[ℝ] E q} {Ω Z : Set X}
    {v ell Δ cG G₀ R_B F₀ E₀ : ℝ} {rowPrice budget : ℝ≥0} {N : ℕ}
    (geo : PhysicalSourceRowGeometry j μ G frame strength Ω Z v v N
      cG G₀ rowPrice R_B F₀ E₀)
    (order : 1 ≤ N) (pos : 0 < v) (nonneg : 0 ≤ ell) (leWidth : ell ≤ v)
    (fits : ell ≤ Δ) (rowCap : rowPrice ≤ budget) :
    (∀ x ∈ Z, (∑ i : Fin q, ‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i)) x‖) ≤ rowPrice) ∧
    PhysicalSourceRowGeometry j μ G frame strength Ω Z ell (Δ/2) N
      cG G₀ (2*(budget:ℝ)) R_B F₀ E₀ := by
  let total (d : ℕ) (x : X) := ∑ i : Fin q, ‖iteratedFDeriv ℝ d
    (normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i)) x‖
  have paid (d : ℕ) (hd : d+1 ≤ N) (x : X) (hx : x ∈ Z) :
      v^d*total (d+1) x ≤ rowPrice := by
    have original : v^(d+1)*total (d+1) x ≤ (rowPrice:ℝ)*v := by
      simpa only [total, Finset.mul_sum] using geo.rows (d+1) (by omega) hd x hx
    have scaled : v*(v^d*total (d+1) x) ≤ v*(rowPrice:ℝ) := calc
      _ = v^(d+1)*total (d+1) x := by rw [pow_succ]; ring
      _ ≤ (rowPrice:ℝ)*v := original
      _ = _ := mul_comm _ _
    by_contra! bad
    exact (not_lt_of_ge scaled) (mul_lt_mul_of_pos_left bad pos)
  have shrink (d : ℕ) {x : ℝ} (hx : 0 ≤ x) : ell^d*x ≤ v^d*x :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ nonneg leWidth d) hx
  constructor
  · intro x hx
    simpa only [pow_zero, one_mul, total] using paid 0 order x hx
  · refine { geo with
      position := fun d hd x hx ↦ (shrink d (norm_nonneg _)).trans (geo.position d hd x hx)
      rows := ?_
      frameJets := fun d hd x hx ↦
        ⟨(shrink d (norm_nonneg _)).trans (geo.frameJets d hd x hx).1,
         (shrink d (norm_nonneg _)).trans (geo.frameJets d hd x hx).2⟩ }
    intro d h₁ hd x hx
    cases d with
    | zero => omega
    | succ d =>
      have sum0 : 0 ≤ total (d+1) x := Finset.sum_nonneg (fun i _ ↦ norm_nonneg _)
      have part := (shrink d sum0).trans (paid d hd x hx)
      calc
        _ = ell*(ell^d*total (d+1) x) := by rw [← Finset.mul_sum, pow_succ]; dsimp only [total]; ring
        _ ≤ ell*(rowPrice:ℝ) := mul_le_mul_of_nonneg_left part nonneg
        _ ≤ Δ*(budget:ℝ) := mul_le_mul fits (show (rowPrice:ℝ) ≤ budget from rowCap) rowPrice.2
          (nonneg.trans fits)
        _ = (2*(budget:ℝ))*(Δ/2) := by ring


end SelectedWidth

/-- The measured rows bound the class of their entry map at this point. -/
theorem physicalSourceRow_entryClass {μ α : ℝ} {G : X → Y} (cols : Fin q → X → Y)
    (x : X) (rowZero : Fin q → ℝ)
    (value : ∀ i, ‖normalizedNormalShapeRow μ G (cols i) x‖ ≤ rowZero i)
    (floor : ∀ e : Q, α*‖e‖ ≤ ‖normalRowSynthesis μ G cols x e‖) :
    normalRowEntryMap μ G cols x ∈ FirstJetClass.firstJets (‖bilinearEntries n‖*∑ i,rowZero i) α := by
  let syn := normalRowSynthesis μ G cols x
  have pos (i : Fin q) : 0 ≤ rowZero i := (norm_nonneg _).trans (value i)
  have bound : ‖syn‖ ≤ ∑ i,rowZero i := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ ↦ pos i)
    intro e
    change ‖normalRowSynthesis μ G cols x e‖ ≤ _
    rw [normalRowSynthesis_apply]
    calc
      _ ≤ ∑ i, ‖e i • normalizedNormalShapeRow μ G (cols i) x‖ := norm_sum_le _ _
      _ ≤ ∑ i, rowZero i*‖e‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,mul_comm]
        exact mul_le_mul (value i) (PiLp.norm_apply_le e i) (norm_nonneg _) (pos i)
      _ = _ := by rw [Finset.sum_mul]
  exact ⟨(ContinuousLinearMap.opNorm_comp_le (bilinearEntries n) syn).trans
    (mul_le_mul_of_nonneg_left bound (norm_nonneg _)),
    fun e ↦ (floor e).trans (norm_le_bilinearEntries n (syn e))⟩

/-- The observed norms of the physical rows pay the upper entry bound.
The lower bound is the floor of the same full-tensor synthesis. -/
theorem PhysicalShapeRowSource.entryClass_of_row_values {μ α : ℝ} {G : X → Y}
    {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q} {Ω : Set X}
    (source : PhysicalShapeRowSource μ α G frame strength Ω) {x : X} (hx : x ∈ Ω)
    (rowZero : Fin q → ℝ)
    (value : ∀ i, ‖normalizedNormalShapeRow μ G (physicalShapeColumns frame strength i) x‖ ≤ rowZero i) :
    normalRowEntryMap μ G (physicalShapeColumns frame strength) x ∈
      FirstJetClass.firstJets (‖bilinearEntries n‖ * ∑ i,rowZero i) α := by
  exact physicalSourceRow_entryClass (physicalShapeColumns frame strength) x rowZero value (source.floor x hx)

/-- Discard high rows on this very same geometry when proceeding down a
finite return word. -/
theorem PhysicalSourceRowGeometry.lower {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] {j : S ≃ₗ[ℝ] SymmetricSquare X} {μ : ℝ} {G : X → Y}
    {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q} {Ω Z : Set X}
    {ell Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {d N : ℕ}
    (source : PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ N cG G₀ R₀ R_B F₀ E₀)
    (hd : d ≤ N) : PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ d cG G₀ R₀ R_B F₀ E₀ :=
  { source with
    position := fun k hk ↦ source.position k (hk.trans hd)
    rows := fun k h₁ hk ↦ source.rows k h₁ (hk.trans hd)
    frameJets := fun k hk ↦ source.frameJets k (hk.trans hd) }

/-- Use the actual geometry directly at the highest source order, with the
fixed Riesz metric. All lower orders of the same feedback are paid by the
unit-source construction. -/
theorem exists_physicalSourceRow_feedback {«ι» J S F : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (grade depth : ℕ)
    (P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ : ℝ) (hP₀ : 0 ≤ P₀) (hP₁ : 0 ≤ P₁) (hR₀ : 0 ≤ R₀)
    (hV : 0 ≤ V) (hR : 0 ≤ R_B) (hF : 0 ≤ F₀) (hE : 0 ≤ E₀) (hcG : 0 < cG) (hG : 0 ≤ G₀) :
    ∃ Ct : ℝ, 1 ≤ Ct ∧ ∀ (ell Δ : ℝ), 0 < ell → 0 < Δ → Δ ≤ 1 →
      ∀ (Ω Z : Set X), IsOpen Ω → Z ⊆ Ω → ∀ (m : «ι» →₀ ℤ) (φ : «ι» → X → ℝ) («λ₀» : «ι» → ℝ) (w : ℝ),
      0 < w → w ≤ ell → (∀ l ∈ m.support, w ≤ «λ₀» l) → (∑ l ∈ m.support, |(m l : ℝ)|) ≤ 4 →
      (∀ l ∈ m.support, ContDiffOn ℝ ∞ (φ l) Ω) → (∀ z ∈ Z, ∀ l ∈ m.support, ‖fderiv ℝ (φ l) z‖ ≤ P₀) →
      (∀ d, 1 ≤ d → d ≤ grade+3+depth → ∀ z ∈ Z, ∀ l ∈ m.support,
        ell^d*‖iteratedFDeriv ℝ (d+1) (φ l) z‖ ≤ P₁*Δ) →
      ∀ (G : X → Y) (μ : ℝ) (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q),
      PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ (grade+3+depth) cG G₀ R₀ R_B F₀ E₀ →
      let B := physicalMaterialShapeRow j μ G frame strength
      ∀ (o : X) (chart : KernelAtlasChart B F o), Ω ⊆ chart.domain →
      let ξ := fun y : X ↦ ∑ l ∈ m.support, ((m l : ℝ)*(w/«λ₀» l)) • fderiv ℝ (φ l) y
      let mixed := fun y : X ↦ normedMixedStressPencil j (B y) (ξ y)
      let pencil := fun y : X ↦ coordinatePencilOperator j (ξ y) (ContinuousLinearMap.id ℝ S)
      (∀ y ∈ Ω, Δ ≤ |Matrix.det (fun i l ↦ pencil y (β l) (chart.inclusion y (u i)))|) →
      (∀ y ∈ Z, ∀ i, ‖chart.inclusion y (u i)‖ ≤ V) →
      ∀ K : Set X, IsClosed K → ∀ (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S)) (t : ℝ), 0 < t →
      IntegerReturnInput Ω Z K ell (grade+3+depth) t T →
      ∀ a ≤ depth, IntegerReturnInput Ω Z K ell (grade+3+(depth-a))
        ((Ct*(w/(ell*Δ)))^a*t) (integerReturnRows j w G B mixed T a) := by
  obtain ⟨Ct,hCt,buy⟩ := exists_integerReturn_geometry_budget («ι» := «ι») (k := q) j β u grade depth
    P₀ P₁ R₀ V R_B F₀ E₀ cG G₀ hP₀ hP₁ hR₀ hV hR hF hE hcG hG
  refine ⟨Ct,hCt,?_⟩
  intro ell Δ he hd h1 Ω Z hopen body m φ «λ₀» w hw hwe speed wt reg first high G μ frame strength geom B o
    chart hchart ξ mixed pencil det incl K closed T t ht init
  let H := fun _ : X ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv
  exact buy ell Δ he hd h1 Ω Z hopen body m φ «λ₀» w hw hwe speed wt reg first high G μ H B frame strength
    geom.smooth geom.immersion geom.gram geom.position (fun _ _ v hv ↦ real_inner_self_pos.mpr hv)
    geom.onto geom.reading geom.components geom.rows geom.frameSmooth geom.strengthSmooth o chart hchart det incl
    geom.inverse geom.frameJets K closed T t ht init

variable {«ι» : Type*} [Fintype «ι»]
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "State" => PhysicalIterationState (n := n) (M := M)

/-- In the centered chart the divided displacement is exactly the smoothed
map minus its value at the chosen origin. This also fixes the derivative used
in the polar smallness bound. -/
private theorem divided_comparison_eq (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {u : ℝ // 0 < u}) {μ : ℝ} (hμ : 0 < μ) (F U : M → Y) (i : «ι») :
    let e := A.chart i
    let u := U ∘ ((A.nativeCharts c s i).symm : X → M)
    let old := nativePosition (F ∘ (e.symm : X → M)) (c i) s
    let new := nativePosition (installedPosition F U ((s : ℝ)*μ) ∘ (e.symm : X → M)) (c i) s
    μ⁻¹ • (new-old) = u-fun _ ↦ u 0 := by
  intro e u old new
  funext z
  change μ⁻¹ • ((s : ℝ)⁻¹ • ((F (e.symm (c i+(s : ℝ) • z))+((s : ℝ)*μ) • U (e.symm (c i+(s : ℝ) • z))) -
    (F (e.symm (c i))+((s : ℝ)*μ) • U (e.symm (c i)))) -
    (s : ℝ)⁻¹ • (F (e.symm (c i+(s : ℝ) • z))-F (e.symm (c i)))) =
      U (e.symm (c i+(s : ℝ) • z))-U (e.symm (c i+(s : ℝ) • (0 : X)))
  rw [smul_zero,add_zero,add_sub_add_comm,smul_add,add_sub_cancel_left,← smul_sub,smul_smul,
    smul_smul,show (μ⁻¹ * (s : ℝ)⁻¹) * ((s : ℝ)*μ) = 1 by field_simp [s.property.ne',hμ.ne'] <;> ring,
    one_smul]

/-- These are the old materials used to propagate the terminal chart. The
terminal residual plus its model pays the scalar rows; the reader pays
the columns. Separate full frame and strength fees are retained. -/
structure PhysicalReferenceRowMaterials (b μ : ℝ) (old : X → Y) (frame : X → Q →L[ℝ] Y)
    (strength : X → Q →L[ℝ] Q) (Ω : Set X) (N : ℕ) (Hf F₀ E₀ V Rold : ℝ) : Prop where
  frameSmooth : ContDiffOn ℝ ∞ frame Ω
  strengthSmooth : ContDiffOn ℝ ∞ strength Ω
  normal : ∀ x ∈ Ω, ∀ v, frame x v ∈ firstJetNormal (fderiv ℝ old x)
  reference : ∀ d ≤ N, ∀ x ∈ Ω, b^(d-1)*‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian old) x‖ ≤ Hf
  operators : ∀ d ≤ N, ∀ x ∈ Ω, b^(d-1)*‖iteratedFDeriv ℝ d frame x‖ ≤ F₀ ∧
    b^(d-1)*‖iteratedFDeriv ℝ d strength x‖ ≤ E₀
  columns : ∀ i : Fin q, ∀ d ≤ N, ∀ x ∈ Ω, b^(d-1)*‖iteratedFDeriv ℝ d
    (physicalShapeColumns frame strength i) x‖ ≤ V ∧ b^(d-1)*‖iteratedFDeriv ℝ d
    (normalizedNormalShapeRow μ old (physicalShapeColumns frame strength i)) x‖ ≤ Rold

/-- Current physical comparison. All the following fields use this original
metric demand, this block kernel and this one position component. -/
def physicalSourceComparison (A : BufferedScalarAtlas «ι» n M) (s : {u : ℝ // 0 < u})
    (B : TransferBlock) (g : Reference.Draft.Metric n M) (F : M → Y) (μ : ℝ) (p : State) : M → Y :=
  let b := p.width*p.amplitude^B.ε
  let σ := (s : ℝ)*μ
  let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  installedPosition F (smoothedCorrectionPair B.grade ((s : ℝ)*b) A.part A.chart A.cutoff p.position «D»).1 σ

/-- The divided displacement changes the normalized row by two contractions with
the true Hessians. Both use the original scale at the same base point. -/
private theorem transportedRow_value_le (μ : ℝ) (hμ : μ ≠ 0) (f u ν : X → Y)
    {Ω : Set X} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hn : ∀ x ∈ Ω, ν x ∈ firstJetNormal (fderiv ℝ f x)) (x : X) (hx : x ∈ Ω) :
    let newCol := ShapeResponse.transportedColumn f u μ ν
    let response := NormalColumns.actualColumnResponse f u μ ν
    ‖normalizedNormalShapeRow μ (f+μ • u) newCol x‖ ≤
      ‖normalizedNormalShapeRow μ f ν x‖ + ‖response x‖ * ‖ShapeResponse.rawHessian f x‖ +
        ‖newCol x‖ * ‖ShapeResponse.rawHessian u x‖ := by
  intro newCol response
  let pair := normalHessianPair («X» := X) (H := Y)
  have normPair (z : Y) (H : X →L[ℝ] X →L[ℝ] Y) : ‖pair z H‖ ≤ ‖z‖*‖H‖ :=
    ((pair z).le_opNorm H).trans (mul_le_mul_of_nonneg_right
      ((pair.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg z) (norm_normalHessianPair_le_one («X» := X) (H := Y))))
      (norm_nonneg H))
  have hn' (y : X) (_ : y ∈ Ω) : newCol y ∈ firstJetNormal (fderiv ℝ (f+μ • u) y) := by
    change actualPolarOperator (firstJetNormal (fderiv ℝ (f+μ • u) y)).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have formula : normalizedNormalShapeRow μ (f+μ • u) newCol x =
      normalizedNormalShapeRow μ f ν x + pair (response x) (ShapeResponse.rawHessian f x) +
        pair (newCol x) (ShapeResponse.rawHessian u x) := by
    rw [normalizedNormalShapeRow_eqOn_hessian μ (f+μ • u) newCol hn' hx,
      normalizedNormalShapeRow_eqOn_hessian μ f ν hn hx]
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change μ⁻¹*inner ℝ (newCol x) (ShapeResponse.rawHessian (f+μ • u) x v w) =
      μ⁻¹*inner ℝ (ν x) (ShapeResponse.rawHessian f x v w) +
        inner ℝ (response x) (ShapeResponse.rawHessian f x v w) +
        inner ℝ (newCol x) (ShapeResponse.rawHessian u x v w)
    have diff := (ShapeResponse.dividedEntry_eventuallyEq f u hμ ν v w Ω hΩ hf hu x hx).eq_of_nhds
    change μ⁻¹*(inner ℝ (newCol x) (ShapeResponse.rawHessian (f+μ • u) x v w) -
      inner ℝ (ν x) (ShapeResponse.rawHessian f x v w)) =
      inner ℝ (response x) (ShapeResponse.rawHessian f x v w) +
        inner ℝ (newCol x) (ShapeResponse.rawHessian u x v w) at diff
    rw [mul_sub] at diff
    exact (sub_eq_iff_eq_add.mp diff).trans (by abel)
  rw [formula]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl (normPair _ _))) (normPair _ _))

/-- The constants are selected before the state, the smoothing width, and
the sampled kernel chart. The full terminal frame and its original strength
are the only inputs for the transported operators. -/
theorem exists_physicalSourceRow_prices_with_values (A : BufferedScalarAtlas «ι» n M) (m N : ℕ)
    (L α Hf F₀ E₀ V Rold : ℝ) (ha : 0 < α) (hF₀ : 0 ≤ F₀) (hE₀ : 0 ≤ E₀) :
    ∃ radius R₀ framePrice Czero : ℝ, 0 < radius ∧ radius ≤ 1 ∧ 0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ Czero ∧
      ∀ (c : «ι» → X) (s : {u : ℝ // 0 < u}) (hs : (s : ℝ) ≤ 1) (blocks : ℕ → TransferBlock)
      (g : Reference.Draft.Metric n M) (F : M → Y), ContMDiff IM IY ∞ F →
      ∀ (μ ρ : ℝ), 0 < μ → μ ≤ 1 → ∀ (r : ℕ) (p : State), (blocks r).grade = m →
      PhysicalCorrectionOrderAt A c s blocks g F μ L α ρ r N p → ‖p.low A c s‖ ≤ radius →
      let b := p.width*p.amplitude^(blocks r).ε
      2*b ≤ A.radius → ∀ (ell : {v : ℝ // 0 < v}) (Δ : ℝ), (ell : ℝ) ≤ b → (ell : ℝ) ≤ Δ →
      ∀ (i : «ι») (Ω Z : Set X), IsOpen Ω → Ω ⊆ A.observationSet c s i → Z ⊆ Ω →
      ∀ (oldFrame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q),
      let old := nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s
      PhysicalReferenceRowMaterials b μ old oldFrame strength Ω N Hf F₀ E₀ V Rold →
      let Fbar := physicalSourceComparison A s (blocks r) g F μ p
      let G := nativeReferenceMap A c s Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c s F i) G oldFrame
      ∀ arow : ℝ, PhysicalShapeRowSource μ arow G frame strength Ω →
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X),
      PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ N
        (α^2) (max L 1) R₀ (physicalShapeRieszPrice j/arow) framePrice E₀ ∧
      (∀ l : Fin q, ∀ x ∈ Ω, ‖normalizedNormalShapeRow μ G (physicalShapeColumns frame strength l) x‖ ≤ Czero) ∧
      (∀ x ∈ Ω, ∀ z : Q, arow*‖z‖ ≤ ‖normalRowSynthesis μ G (physicalShapeColumns frame strength) x z‖) := by
  obtain ⟨radius,hr,hr1,smLow⟩ := A.exists_common_lowPosition_radius (F := Y)
    (show 0 < α/12 by positivity)
  obtain ⟨K,hK,displacement⟩ := exists_actual_carrier_displacement_hessian A m N
  obtain ⟨R₀,hR₀,rowFee⟩ := exists_carrier_transported_row_price (n := n) N L α Hf K ha
    (fun _ : Fin q ↦ V) (fun _ : Fin q ↦ Rold)
  obtain ⟨C,hC,frameFee⟩ := exists_carrier_transported_frame_price (n := n) (q := q) N L α Hf K ha
  obtain ⟨C₁,hC₁,_,_,columnResponse⟩ :=
    NormalColumns.exists_uniform_actual_column_bounds (E := X) (F := Y) L α ha
  let Czero := max 0 (Rold + (C₁*(α/12)*V)*Hf + V*K)
  refine ⟨radius,R₀,F₀+2^N*C*F₀,Czero,hr,hr1,hR₀,by positivity,le_max_left _ _,?_⟩
  intro c s hs blocks g F smoothF μ ρ hμ μ1 r p hm source low b buffer ell Δ eb ed i Ω Z
    hopen observed sample oldFrame strength old materials Fbar G frame arow shape S _ _ _ j
  let σ := (s : ℝ)*μ
  let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  let Qphys := smoothedCorrectionPair (blocks r).grade ((s : ℝ)*b) A.part A.chart A.cutoff p.position «D»
  let atlas := TransferAtlas.ofBufferedScalarAtlas A c s hs
  let Qnative := smoothedCorrectionPair (blocks r).grade b atlas.part atlas.chart atlas.cutoff p.position «D»
  have hb : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have hb1 : b ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
    (Real.rpow_le_one p.positive.le p.small.le (blocks r).ε_pos.le)
  have same : Qnative = Qphys := smoothedCorrectionPair_eq_physical A c s _ hb p.position «D»
  have mapPrice := source.carrier_map_prices hs ha i Ω Z sample observed ell ell.property.le eb
  let localN := fun (P : M → Y) ↦ nativeReferenceMap A c s P i
  change ContDiffOn ℝ ∞ (localN (installedPosition F Qnative.1 σ)) Ω ∧
    (∀ z ∈ Ω, Function.Injective (fderiv ℝ (localN (installedPosition F Qnative.1 σ)) z)) ∧
    (∀ z ∈ Z, ∀ v : X, α^2*‖v‖^2 ≤ ‖fderiv ℝ (localN (installedPosition F Qnative.1 σ)) z v‖^2) ∧
    (∀ k ≤ N, ∀ z ∈ Z, (ell : ℝ)^k*‖iteratedFDeriv ℝ (k+1) (localN (installedPosition F Qnative.1 σ)) z‖ ≤ max L 1)
    at mapPrice
  rw [same] at mapPrice
  have rg : ContDiffOn ℝ ∞ G Ω := mapPrice.1
  let centered := nativePosition (Fbar ∘ ((A.chart i).symm : X → M)) (c i) s
  let u := μ⁻¹ • (centered-old)
  let sw := A.smoothMap c s (blocks r).grade b p.position
  let swc := sw ∘ ((A.nativeCharts c s i).symm : X → M)
  have posEq : Qphys.1 = sw := (A.smoothMap_eq_physical c s _ hb p.position).symm
  have hsmooth := A.smoothMap_contMDiff c s (blocks r).grade b p.smooth
  have small := (smLow c s hs (blocks r).grade b hb buffer p.position p.smooth low).2
  have result : u = swc - fun _ ↦ swc 0 := by
    have id := divided_comparison_eq A c s hμ F Qphys.1 i
    change μ⁻¹ • (centered-old) = _ at id
    change u = (Qphys.1 ∘ ((A.nativeCharts c s i).symm : X → M)) -
      fun _ ↦ (Qphys.1 ∘ ((A.nativeCharts c s i).symm : X → M)) 0 at id
    simpa only [posEq] using id
  have uc (x : X) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ swc x := by
    have target := nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s (observed hx)
    exact ((hsmooth _).comp x (contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s) target)).contDiffAt
  have hu : ContDiffOn ℝ ∞ u Ω := by
    rw [result]
    exact (show ContDiffOn ℝ ∞ swc Ω from fun x hx ↦ (uc x hx).contDiffWithinAt).sub contDiffOn_const
  have du (x : X) (hx : x ∈ Ω) : ‖fderiv ℝ u x‖ ≤ α/12 := by
    rw [result]
    have h : ‖iteratedFDeriv ℝ 1 swc x‖ ≤ α/12 :=
      (A.lowPosition_norm_le_iff c s sw hsmooth (by positivity : 0 ≤ α/12)).mp small.le i 1 (by omega) x (observed hx)
    change ‖fderiv ℝ (fun z ↦ swc z-swc 0) x‖ ≤ α/12
    rw [fderiv_sub_const]
    simpa only [norm_iteratedFDeriv_one] using h
  have hf : ContDiffOn ℝ ∞ old Ω := by
    intro x hx
    change ContDiffWithinAt ℝ ∞ (fun z ↦ (s : ℝ)⁻¹ •
      (F ((A.nativeCharts c s i).symm z)-F ((A.chart i).symm (c i)))) Ω x
    have target := nativeOuterCutoff_support_in_chart (A.supportCutoff i) (c i) s (observed hx)
    have reg := ((smoothF _).comp x (contMDiffAt_symm_of_mem_maximalAtlas
      (nativeChart_mem_maximalAtlas (A.smoothChart i) (c i) s) target)).contDiffAt
    exact ((reg.sub contDiffAt_const).const_smul ((s : ℝ)⁻¹ : ℝ)).contDiffWithinAt
  have first (x : X) (hx : x ∈ Ω) : fderiv ℝ old x ∈ firstJets L α :=
    source.1.2.1.referenceFirst i x (observed hx)
  have hessDisp := displacement radius hr.le c s hs μ b hμ hb hb1 buffer F p.position p.smooth low «D» i Ω hopen observed
  have hess (d : ℕ) (hd : d ≤ N) (x : X) (hx : x ∈ Ω) :
      b^(d-1)*‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian old) x‖ ≤ Hf ∧
      b^(d-1)*‖iteratedFDeriv ℝ d (ShapeResponse.rawHessian u) x‖ ≤ K := by
    refine ⟨materials.reference d hd x hx,?_⟩
    have actual := hessDisp d hd x hx
    rw [← hm] at actual
    exact actual.trans (mul_le_of_le_one_right hK.le hr1)
  have column (l : Fin q) : ContDiffOn ℝ ∞ (physicalShapeColumns oldFrame strength l) Ω :=
    materials.frameSmooth.clm_apply (materials.strengthSmooth.clm_apply contDiffOn_const)
  let cf := carrierTransportedFrame old centered oldFrame
  have rows := rowFee b ell Δ μ hb hb1 ell.property.le eb ed hμ μ1 Ω Z hopen sample old centered hf hu first
    du oldFrame strength column (fun i x hx ↦ materials.normal x hx _) hess materials.columns
  have frames := frameFee F₀ E₀ hF₀ hE₀ b μ ell eb hb1 hμ μ1 Ω hopen old centered hf hu first du hess
    oldFrame strength materials.frameSmooth materials.strengthSmooth materials.normal materials.operators
  have relate := carrier_native_rows_eq_global A c s F Fbar i μ oldFrame strength
  have cfEqual : cf = frame := relate.1
  have rf : ContDiffOn ℝ ∞ frame Ω := cfEqual ▸ (show ContDiffOn ℝ ∞ cf Ω from frames.1)
  have normal (x : X) (_hx : x ∈ Ω) (v : Q) : frame x (strength x v) ∈ firstJetNormal (fderiv ℝ G x) := by
    change actualPolarOperator (firstJetNormal (fderiv ℝ G x)).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  have components (l : Fin q) : ContDiffOn ℝ ∞ (normalizedNormalShapeRow μ G (physicalShapeColumns frame strength l)) Ω := by
    apply contDiffOn_infty.mpr
    intro k
    exact contDiffOn_normalizedNormalShapeRow μ G _ hopen k (rg.of_le (by simp))
      ((rf.clm_apply (materials.strengthSmooth.clm_apply contDiffOn_const)).of_le (by simp)) (fun x hx ↦ normal x hx _)
  have upd : old+μ • u = centered := by
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
    abel
  have values (l : Fin q) (x : X) (hx : x ∈ Ω) :
      ‖normalizedNormalShapeRow μ G (physicalShapeColumns frame strength l) x‖ ≤ Czero := by
    let ν := physicalShapeColumns oldFrame strength l
    let newCol := ShapeResponse.transportedColumn old u μ ν
    let response := NormalColumns.actualColumnResponse old u μ ν
    have normalOld (y : X) (hy : y ∈ Ω) : ν y ∈ firstJetNormal (fderiv ℝ old y) :=
      materials.normal y hy _
    have colReg : DifferentiableAt ℝ ν x :=
      ((column l).contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
    have v₀ : ‖ν x‖ ≤ V ∧ ‖normalizedNormalShapeRow μ old ν x‖ ≤ Rold := by
      simpa only [Nat.zero_sub,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        materials.columns l 0 (Nat.zero_le _) x hx
    have h₀ : ‖ShapeResponse.rawHessian old x‖ ≤ Hf ∧ ‖ShapeResponse.rawHessian u x‖ ≤ K := by
      simpa only [Nat.zero_sub,pow_zero,one_mul,norm_iteratedFDeriv_zero] using hess 0 (Nat.zero_le _) x hx
    have df : DifferentiableAt ℝ old x := (hf.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
    have du' : DifferentiableAt ℝ u x := (hu.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)
    have small₆ : ‖fderiv ℝ u x‖ ≤ α/6 := (du x hx).trans (by linarith only [ha])
    have estimate := (columnResponse old u Ω hopen (hf.of_le (by simp)) (hu.of_le (by simp)) x hx
      (first x hx) μ hμ μ1 small₆ ν colReg (Filter.mem_of_superset (hopen.mem_nhds hx) (fun y hy ↦ normalOld y hy))).2.1
    have price : ‖response x‖ ≤ C₁*(α/12)*V := estimate.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (du x hx) hC₁.le) v₀.1 (norm_nonneg _) (by positivity))
    obtain ⟨iso,hiso⟩ := ShapeResponse.transportedColumn_eq_normal_isometry old u μ α L ν x
      df du' ha hμ μ1 (first x hx) small₆ (normalOld x hx)
    have moved : ‖newCol x‖ ≤ V := by
      change ‖ShapeResponse.transportedColumn old u μ ν x‖ ≤ V
      rw [hiso]
      change ‖iso ⟨ν x,normalOld x hx⟩‖ ≤ V
      rw [iso.norm_map]
      exact v₀.1
    have sameRow : normalizedNormalShapeRow μ centered (physicalShapeColumns cf strength l) =
        normalizedNormalShapeRow μ (old+μ • u) newCol := by
      change normalizedNormalShapeRow μ centered
        (physicalShapeColumns (carrierTransportedFrame old centered oldFrame) strength l) = _
      rw [← upd] <;> rfl
    have globalRow : normalizedNormalShapeRow μ centered (physicalShapeColumns cf strength l) =
        normalizedNormalShapeRow μ G (physicalShapeColumns frame strength l) := relate.2 l
    rw [← globalRow,sameRow]
    apply (transportedRow_value_le μ hμ.ne' old u ν hopen (hf.of_le (by simp)) (hu.of_le (by simp))
      normalOld x hx).trans
    refine le_trans ?_ (le_max_right 0 _)
    exact add_le_add (add_le_add v₀.2 (mul_le_mul price h₀.1 (norm_nonneg _)
      ((norm_nonneg _).trans price))) (mul_le_mul moved h₀.2 (norm_nonneg _) ((norm_nonneg _).trans moved))
  refine ⟨?_,values,shape.floor⟩
  refine ⟨rg,mapPrice.2.1,mapPrice.2.2.1,mapPrice.2.2.2,
    physicalMaterialShapeRow_smooth j μ G frame strength components,shape.material_onto j,
    fun x hx ↦ physicalMaterialShapeRow_read j μ G frame strength (shape.regular x hx),normal,components,?_,
    rf,materials.strengthSmooth,fun x hx ↦ (shape.riesz_inverse (sample hx)
      (physicalMaterialShapeRow_read j μ G frame strength (shape.regular x (sample hx)))).2.2,?_⟩
  · intro k hk hN x hx
    have eq (l : Fin q) : normalizedNormalShapeRow μ centered (physicalShapeColumns cf strength l) =
        normalizedNormalShapeRow μ G (physicalShapeColumns frame strength l) := relate.2 l
    have cost := rows k hk hN x hx
    change (∑ l : Fin q, (ell : ℝ)^k*‖iteratedFDeriv ℝ k
      (normalizedNormalShapeRow μ centered (physicalShapeColumns cf strength l)) x‖) ≤ R₀*Δ at cost
    simpa only [eq] using cost
  · intro k hk x hx
    have entry := frames.2.2 k hk x (sample hx)
    change (ell : ℝ)^k*‖iteratedFDeriv ℝ k cf x‖ ≤ _ ∧ _ at entry
    rwa [cfEqual] at entry

/-- Geometry alone from the same early choice, for the integer feedback consumers. -/
theorem exists_physicalSourceRow_prices (A : BufferedScalarAtlas «ι» n M) (m N : ℕ)
    (L α Hf F₀ E₀ V Rold : ℝ) (ha : 0 < α) (hF₀ : 0 ≤ F₀) (hE₀ : 0 ≤ E₀) :
    ∃ radius R₀ framePrice : ℝ, 0 < radius ∧ radius ≤ 1 ∧ 0 ≤ R₀ ∧ 0 ≤ framePrice ∧
      ∀ (c : «ι» → X) (s : {u : ℝ // 0 < u}) (hs : (s : ℝ) ≤ 1) (blocks : ℕ → TransferBlock)
      (g : Reference.Draft.Metric n M) (F : M → Y), ContMDiff IM IY ∞ F →
      ∀ (μ ρ : ℝ), 0 < μ → μ ≤ 1 → ∀ (r : ℕ) (p : State), (blocks r).grade = m →
      PhysicalCorrectionOrderAt A c s blocks g F μ L α ρ r N p → ‖p.low A c s‖ ≤ radius →
      let b := p.width*p.amplitude^(blocks r).ε
      2*b ≤ A.radius → ∀ (ell : {v : ℝ // 0 < v}) (Δ : ℝ), (ell : ℝ) ≤ b → (ell : ℝ) ≤ Δ →
      ∀ (i : «ι») (Ω Z : Set X), IsOpen Ω → Ω ⊆ A.observationSet c s i → Z ⊆ Ω →
      ∀ (oldFrame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q),
      let old := nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s
      PhysicalReferenceRowMaterials b μ old oldFrame strength Ω N Hf F₀ E₀ V Rold →
      let Fbar := physicalSourceComparison A s (blocks r) g F μ p
      let G := nativeReferenceMap A c s Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c s F i) G oldFrame
      ∀ arow : ℝ, PhysicalShapeRowSource μ arow G frame strength Ω →
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X),
      PhysicalSourceRowGeometry j μ G frame strength Ω Z ell Δ N
        (α^2) (max L 1) R₀ (physicalShapeRieszPrice j/arow) framePrice E₀ := by
  obtain ⟨radius,R₀,framePrice,_,hr,hr1,hR,hF,_,buy⟩ :=
    exists_physicalSourceRow_prices_with_values (q := q) A m N L α Hf F₀ E₀ V Rold ha hF₀ hE₀
  refine ⟨radius,R₀,framePrice,hr,hr1,hR,hF,?_⟩
  intro c s hs blocks g F smoothF μ ρ hμ μ1 r p hm source low b buf ell Δ eb ed i Ω Z
    hopen observed sample oldFrame strength old materials Fbar G frame arow shape S _ _ _ j
  exact (buy c s hs blocks g F smoothF μ ρ hμ μ1 r p hm source low buf ell Δ eb ed i Ω Z
    hopen observed sample oldFrame strength materials arow shape j).1

/-- The first allowance is exactly the already installed amplitude, and all
later allowances use that installation at the original material scale. The
waveform tables and the later compact-reference purchase pay the extra two
derivatives that are not in the ordinary analytic source. -/
theorem exists_physicalSourceRow_reference_caps (A : BufferedScalarAtlas «ι» n M) (c : «ι» → X)
    (s : {u : ℝ // 0 < u}) (blocks : ℕ → TransferBlock) (orders : ℕ → ℕ) (F : M → Y)
    (smooth : ContMDiff IM IY ∞ F) (R : ℝ) (low : NativeReferenceSecondThird A c s R F)
    (h₀ : ℝ) (hh₀ : 0 < h₀) (first : FeedbackReferenceTables A c s F h₀ (blocks 0).ε (orders 0)) :
    ∃ cap : ℕ → ℝ, cap 0 = h₀ ∧ (∀ r, 0 < cap r) ∧
      ∀ r (p : State), p.amplitude ≤ cap r → ∀ i (Ω : Set X), Ω ⊆ A.observationSet c s i →
      ∀ k ≤ orders r, ∀ x ∈ Ω,
      (p.width*p.amplitude^(blocks r).ε)^(k-1)*‖iteratedFDeriv ℝ k
        (ShapeResponse.rawHessian (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) s)) x‖ ≤ max R 1 := by
  choose tail positive buy using fun r : ℕ ↦ exists_later_carrier_reference_hessian A c s F smooth R low
    (orders (r+1)) (blocks (r+1)).ε_pos
  let cap : ℕ → ℝ
    | 0 => h₀
    | r+1 => tail r
  refine ⟨cap,rfl,?_,?_⟩
  · intro r
    cases r with
    | zero => exact hh₀
    | succ r => exact positive r
  · intro r p entry i Ω body k hk x hx
    cases r with
    | zero =>
      have raw := (first p.amplitude p.width p.positive entry p.width_pos p.width_le_one i x (body hx) k hk).2
      exact raw.trans ((by norm_num : (1/2 : ℝ) ≤ 1).trans (le_max_right _ _))
    | succ r =>
      exact buy r p.amplitude p.width p.positive entry p.width_pos p.width_le_one i x (body hx) k hk

section Terminal
variable {Reg Label Donor Copy : Type*} [Fintype Label] [Fintype Donor] [Fintype Copy] {d₀ : ℕ}
local notation "Win" => Window Reg Label Donor Copy n d₀ (criticalDim n)
local notation "Model" => X →L[ℝ] X →L[ℝ] Q

/-- The transported reader absorbs the projection onto the normal space of
the updated graph because the polar operator takes its values there. -/
theorem terminalCarrierReader_absorbs (w : Win) (f : OldFrame n (criticalDim n) q)
    (hμ : 0 < w.μ) (y : X) : (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y :=
  terminalCarrierReader_comp_normalProjection w f hμ y

/-- Read the old shape table from the actual residual, model and terminal
reader. The reference Hessian is the separate N+2 purchase, while the old
column and normalized row are both at order N. -/
theorem terminalReferenceRowMaterials (w : Win) (f : OldFrame n (criticalDim n) q)
    (J N : ℕ) (order : N ≤ J) {Ω : Set X} (hΩ : IsOpen Ω) (inside : Ω ⊆ w.observations)
    (domain : IsOpen w.domain) (observed : w.observations ⊆ w.domain) (hμ : 0 < w.μ)
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (oldChart newChart : X → Y)
    (old : EqOn w.old (nativePosition oldChart w.center w.scale) Ω)
    (installed : ∀ y ∈ Ω, newChart =ᶠ[𝓝 (w.point y)]
      NativeShapePhysicalization.physicalUpdate oldChart (w.μ⁻¹ • w.Z) w.center w.scale w.μ)
    (K₀ KC Smodel V F₀ E₀ Hf : ℝ)
    (residual : JetBudget J nativeScale w.domain w.observations (shapeResidual w f)
      (K₀/w.C ^ 2+KC*(w.eOld+w.t+w.μ)))
    (model : JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel)
    (reader : JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) V)
    (absorbs : ∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
      (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y :=
      fun y _ ↦ terminalCarrierReader_absorbs w f hμ y)
    (frameReg : ContDiffOn ℝ ∞ (terminalCarrierFrame w f) Ω)
    (strengthReg : ContDiffOn ℝ ∞ (terminalHeldStrength f w.C) Ω)
    (frameTable : JetBudget J nativeScale w.domain w.observations (terminalCarrierFrame w f) F₀)
    (strengthTable : JetBudget J nativeScale w.domain w.observations (terminalHeldStrength f w.C) E₀)
    (hessian : ∀ j ≤ N, ∀ x ∈ Ω, b^(j-1)*‖iteratedFDeriv ℝ j
      (ShapeResponse.rawHessian (nativePosition newChart w.center w.scale)) x‖ ≤ Hf) :
    PhysicalReferenceRowMaterials b w.μ (nativePosition newChart w.center w.scale)
      (terminalCarrierFrame w f) (terminalHeldStrength f w.C) Ω N Hf F₀ E₀ V
      ((K₀/w.C ^ 2+KC*(w.eOld+w.t+w.μ))+Smodel) := by
  have bridge := terminal_native_shape_identity w f oldChart newChart hΩ hμ old installed
  have cols := terminal_carrier_column_budget w f J hμ domain observed reader
  have row := terminal_old_row_jets w f J hμ domain observed K₀ KC Smodel residual model absorbs
  have weighted {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {u : X → T} {C : ℝ}
      (jet : JetBudget J nativeScale w.domain w.observations u C)
      {k : ℕ} (hk : k ≤ N) {x : X} (hx : x ∈ Ω) : b^(k-1)*‖iteratedFDeriv ℝ k u x‖ ≤ C := by
    have raw : ‖iteratedFDeriv ℝ k u x‖ ≤ C := by
      simpa only [nativeScale,one_pow,one_mul] using jet.2.2 k (hk.trans order) x (inside hx)
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hb hb1)).trans raw
  refine ⟨frameReg,strengthReg,?_,hessian,
    fun k hk x hx ↦ ⟨weighted frameTable hk hx,weighted strengthTable hk hx⟩,?_⟩
  · intro x hx v
    rw [bridge.1 x hx]
    change actualPolarOperator (firstJetNormal (fderiv ℝ (w.old+w.Z) x)).starProjection _ _ ∈ _
    rw [actualPolarOperator_eq_compression_formula]
    exact SetLike.coe_mem _
  · intro i k hk x hx
    refine ⟨weighted (cols i) hk hx,?_⟩
    have eq := (((bridge.2.1 i).eventuallyEq_of_mem (hΩ.mem_nhds hx)).iteratedFDeriv ℝ k).eq_of_nhds
    change b^(k-1)*‖iteratedFDeriv ℝ k
      (normalizedNormalShapeRow w.μ (nativePosition newChart w.center w.scale) (terminalCarrierColumn w f i)) x‖ ≤ _
    rw [eq]
    exact weighted (row i) hk hx

/-- The common zero-order row price is fixed before the terminal window,
state and sampling scale. The same transported frame realizes the synthesis floor. -/
theorem exists_terminal_sourceRowGeometry_with_values (A : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N : ℕ) (L a R Hf F₀ E₀ Smodel Emax : ℝ) (ha : 0 < a) (hF₀ : 0 ≤ F₀) (hE₀ : 0 ≤ E₀)
    (models : Set Model) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun ab : X×X ↦ T ab.1 ab.2)) = ⊤) :
    ∃ α radius R₀ framePrice Czero : ℝ, 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧ 0 ≤ R₀ ∧ 0 ≤ framePrice ∧ 0 ≤ Czero ∧
    ∀ (w : Win) (f : OldFrame n (criticalDim n) q) (J : ℕ), 1 ≤ J → N ≤ J →
      IsOpen w.domain → w.observations ⊆ w.domain → ∀ hs : (w.scale : ℝ) ≤ 1,
      ∀ hμ : 0 < w.μ, w.μ ≤ 1 → ∀ (K₀ KC : ℝ),
      let fee := K₀/w.C ^ 2+KC*(w.eOld+w.t+w.μ)
      fee ≤ α/2 → fee ≤ Emax →
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) fee →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) R →
      ∀ (absorbs : ∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
        (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y :=
        fun y _ ↦ terminalCarrierReader_absorbs w f hμ y),
      (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ (Ω Z : Set X), IsOpen Ω → Z ⊆ Ω →
      Ω ⊆ w.observations → Ω ⊆ A.observationSet c w.scale i → ∀ oldChart : X → Y,
      EqOn w.old (nativePosition oldChart w.center w.scale) Ω →
      ∀ (F : M → Y), ContMDiff IM IY ∞ F →
      (∀ y ∈ Ω, F ∘ ((A.chart i).symm : X → M) =ᶠ[𝓝 (w.point y)]
        NativeShapePhysicalization.physicalUpdate oldChart (w.μ⁻¹ • w.Z) w.center w.scale w.μ) →
      (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
      NativeReferenceSecondThird A c w.scale R F →
      ContDiffOn ℝ ∞ (terminalCarrierFrame w f) Ω → ContDiffOn ℝ ∞ (terminalHeldStrength f w.C) Ω →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierFrame w f) F₀ →
      JetBudget J nativeScale w.domain w.observations (terminalHeldStrength f w.C) E₀ →
      ∀ (blocks : ℕ → TransferBlock) (r : ℕ) (p : State) (ρ : ℝ), (blocks r).grade = m →
      PhysicalCorrectionOrderAt A c w.scale blocks g F w.μ L a ρ r N p → ‖p.low A c w.scale‖ ≤ radius →
      let b := p.width*p.amplitude^(blocks r).ε
      2*b ≤ A.radius → ∀ (ell : {t : ℝ // 0 < t}) (Δ : ℝ), (ell : ℝ) ≤ b → (ell : ℝ) ≤ Δ →
      (∀ k ≤ N, ∀ x ∈ Ω, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
        (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) w.scale)) x‖ ≤ Hf) →
      let Fbar := physicalSourceComparison A w.scale (blocks r) g F w.μ p
      let G := nativeReferenceMap A c w.scale Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c w.scale F i) G (terminalCarrierFrame w f)
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X),
      PhysicalSourceRowGeometry j w.μ G frame (terminalHeldStrength f w.C) Ω Z ell Δ N (a^2) (max L 1)
        R₀ (physicalShapeRieszPrice j/(α/4)) framePrice E₀ ∧
      (∀ l : Fin q, ∀ x ∈ Ω, ‖normalizedNormalShapeRow w.μ G
        (physicalShapeColumns frame (terminalHeldStrength f w.C) l) x‖ ≤ Czero) ∧
      (∀ x ∈ Ω, ∀ z : Q, (α/4)*‖z‖ ≤ ‖normalRowSynthesis w.μ G
        (physicalShapeColumns frame (terminalHeldStrength f w.C)) x z‖) := by
  obtain ⟨α,ρshape,hα,hρs,_,install⟩ := exists_terminal_material_row_source
    (Reg := Reg) (Label := Label) (Donor := Donor) (Copy := Copy) (d := d₀) A g R models compact span
  obtain ⟨ρmap,R₀,Fprice,Czero,hρm,hρm1,hR₀,hFp,hC,build⟩ :=
    exists_physicalSourceRow_prices_with_values (q := q) A m N L a Hf F₀ E₀ R (Emax+Smodel) ha hF₀ hE₀
  refine ⟨α,min ρmap ρshape,R₀,Fprice,Czero,hα,lt_min hρm hρs,(min_le_left ..).trans hρm1,hR₀,hFp,hC,?_⟩
  intro w f J hJ order domain obs hs hμ hμ1 K₀ KC fee small budget residual model reader _ contains
    i c center Ω Z hopen sampled inside observed oldChart old F hF installed relative lowRef frameReg strengthReg
    frameTab strengthTab blocks r p ρ hm source low b hbuf ell Δ eb ed hess Fbar G frame S _ _ _ j
  have hb : 0 < b := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have hb1 : b ≤ 1 := (mul_le_of_le_one_left (Real.rpow_nonneg p.positive.le _) p.width_le_one).trans
    (Real.rpow_le_one p.positive.le p.small.le (blocks r).ε_pos.le)
  let σ := (w.scale : ℝ)*w.μ
  let «D» := originalTransferDemand g (installedPosition F p.position σ) σ p.amplitude
  have sh := install w f J hJ domain obs hs hμ hμ1 K₀ KC small residual reader
    (fun y _ ↦ terminalCarrierReader_absorbs w f hμ y) contains i c center Ω
    hopen inside observed oldChart old F p.position hF p.smooth installed relative (low.trans (min_le_right ..))
    (fun y hy ↦ lowRef i y (observed hy)) (blocks r).grade b hb hbuf «D»
  have hess' : ∀ k ≤ N, ∀ x ∈ Ω, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
      (nativePosition (F ∘ ((A.chart i).symm : X → M)) w.center w.scale)) x‖ ≤ Hf := by
    simpa only [center] using hess
  have base := terminalReferenceRowMaterials w f J N order hopen inside domain obs hμ hb.le hb1 oldChart
    (F ∘ ((A.chart i).symm : X → M)) old installed K₀ KC Smodel R F₀ E₀ Hf residual model reader
    (frameReg := frameReg) (strengthReg := strengthReg) (frameTable := frameTab)
    (strengthTable := strengthTab) (hessian := hess')
  let oldG := nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) w.scale
  have inputs : PhysicalReferenceRowMaterials b w.μ oldG (terminalCarrierFrame w f) (terminalHeldStrength f w.C)
      Ω N Hf F₀ E₀ R (Emax+Smodel) := by
    dsimp only [oldG]
    rw [center]
    exact {base with columns := fun l k hk x hx ↦
      ⟨(base.columns l k hk x hx).1,((base.columns l k hk x hx).2).trans (add_le_add budget (le_refl Smodel))⟩}
  exact build c w.scale hs blocks g F hF w.μ ρ hμ hμ1 r p hm source (low.trans (min_le_left ..)) hbuf
    ell Δ eb ed i Ω Z hopen observed sampled (terminalCarrierFrame w f) (terminalHeldStrength f w.C) inputs
    (α/4) sh.2.2 j

/-- The sole source and its domain are fixed by the terminal observer. The
four-part model, residual and reader bind the previous row to the same
installation that occurs in the analytic correction state. -/
theorem exists_terminal_sourceRowGeometry (A : BufferedScalarAtlas «ι» n M) (g : Reference.Draft.Metric n M)
    (m N : ℕ) (L a R Hf F₀ E₀ Smodel Emax : ℝ) (ha : 0 < a) (hF₀ : 0 ≤ F₀) (hE₀ : 0 ≤ E₀)
    (models : Set Model) (compact : IsCompact models)
    (span : ∀ T ∈ models, Submodule.span ℝ (Set.range (fun ab : X×X ↦ T ab.1 ab.2)) = ⊤) :
    ∃ α radius R₀ framePrice : ℝ, 0 < α ∧ 0 < radius ∧ radius ≤ 1 ∧ 0 ≤ R₀ ∧ 0 ≤ framePrice ∧
    ∀ (w : Win) (f : OldFrame n (criticalDim n) q) (J : ℕ), 1 ≤ J → N ≤ J →
      IsOpen w.domain → w.observations ⊆ w.domain → ∀ hs : (w.scale : ℝ) ≤ 1,
      ∀ hμ : 0 < w.μ, w.μ ≤ 1 → ∀ (K₀ KC : ℝ),
      let fee := K₀/w.C ^ 2+KC*(w.eOld+w.t+w.μ)
      fee ≤ α/2 → fee ≤ Emax →
      JetBudget J nativeScale w.domain w.observations (shapeResidual w f) fee →
      JetBudget J nativeScale w.domain w.observations (terminalShapeModel w f) Smodel →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierReader w f) R →
      ∀ (absorbs : ∀ y ∈ w.domain, (terminalCarrierReader w f y).comp
        (firstJetNormal (fderiv ℝ (w.old+w.Z) y)).starProjection = terminalCarrierReader w f y :=
        fun y _ ↦ terminalCarrierReader_absorbs w f hμ y),
      (∀ y ∈ w.observations, terminalShapeModel w f y ∈ models) →
      ∀ (i : «ι») (c : «ι» → X), c i = w.center → ∀ (Ω Z : Set X), IsOpen Ω → Z ⊆ Ω →
      Ω ⊆ w.observations → Ω ⊆ A.observationSet c w.scale i → ∀ oldChart : X → Y,
      EqOn w.old (nativePosition oldChart w.center w.scale) Ω →
      ∀ (F : M → Y), ContMDiff IM IY ∞ F →
      (∀ y ∈ Ω, F ∘ ((A.chart i).symm : X → M) =ᶠ[𝓝 (w.point y)]
        NativeShapePhysicalization.physicalUpdate oldChart (w.μ⁻¹ • w.Z) w.center w.scale w.μ) →
      (∀ x v, |originalResidual g F x v v| ≤ (1/2 : ℝ)*g.inner x v v) →
      NativeReferenceSecondThird A c w.scale R F →
      ContDiffOn ℝ ∞ (terminalCarrierFrame w f) Ω → ContDiffOn ℝ ∞ (terminalHeldStrength f w.C) Ω →
      JetBudget J nativeScale w.domain w.observations (terminalCarrierFrame w f) F₀ →
      JetBudget J nativeScale w.domain w.observations (terminalHeldStrength f w.C) E₀ →
      ∀ (blocks : ℕ → TransferBlock) (r : ℕ) (p : State) (ρ : ℝ), (blocks r).grade = m →
      PhysicalCorrectionOrderAt A c w.scale blocks g F w.μ L a ρ r N p → ‖p.low A c w.scale‖ ≤ radius →
      let b := p.width*p.amplitude^(blocks r).ε
      2*b ≤ A.radius → ∀ (ell : {t : ℝ // 0 < t}) (Δ : ℝ), (ell : ℝ) ≤ b → (ell : ℝ) ≤ Δ →
      (∀ k ≤ N, ∀ x ∈ Ω, b^(k-1)*‖iteratedFDeriv ℝ k (ShapeResponse.rawHessian
        (nativePosition (F ∘ ((A.chart i).symm : X → M)) (c i) w.scale)) x‖ ≤ Hf) →
      let Fbar := physicalSourceComparison A w.scale (blocks r) g F w.μ p
      let G := nativeReferenceMap A c w.scale Fbar i
      let frame := carrierTransportedFrame (nativeReferenceMap A c w.scale F i) G (terminalCarrierFrame w f)
      ∀ {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
        (j : S ≃ₗ[ℝ] SymmetricSquare X),
      PhysicalSourceRowGeometry j w.μ G frame (terminalHeldStrength f w.C) Ω Z ell Δ N (a^2) (max L 1)
        R₀ (physicalShapeRieszPrice j/(α/4)) framePrice E₀ := by
  obtain ⟨α,radius,R₀,framePrice,_,hα,hr,hr1,hR,hF,_,buy⟩ :=
    exists_terminal_sourceRowGeometry_with_values (Reg := Reg) (Label := Label) (Donor := Donor)
      (Copy := Copy) (d₀ := d₀) A g m N L a R Hf F₀ E₀ Smodel Emax ha hF₀ hE₀ models compact span
  refine ⟨α,radius,R₀,framePrice,hα,hr,hr1,hR,hF,?_⟩
  intro w f J hJ order domain obs hs hμ hμ1 K₀ KC fee small budget residual model reader _ contains
    i c center Ω Z hopen sampled inside observed oldChart old F hF installed relative lowRef frameReg strengthReg
    frameTab strengthTab blocks r p ρ hm source low b hbuf ell Δ eb ed hess Fbar G frame S _ _ _ j
  exact (buy w f J hJ order domain obs hs hμ hμ1 K₀ KC small budget residual model reader
    (fun y _ ↦ terminalCarrierReader_absorbs w f hμ y) contains i c center Ω Z hopen sampled inside observed
    oldChart old F hF installed relative lowRef frameReg strengthReg frameTab strengthTab
    blocks r p ρ hm source low hbuf ell Δ eb ed hess j).1

end Terminal
end CriticalEmbedding.Convergence
