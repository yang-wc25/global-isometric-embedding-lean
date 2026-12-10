import CriticalEmbedding.Convergence.PhysicalKernelAnchorBudget

/-!
# The purchased kernel ball of an actual material grid cell

The center is the original lattice center of the cardinal cube. Every
point in the topological support has normalized coordinates bounded by
three quarters. A selected signed label has a nonempty physical mask
body, which places its center and the complete purchased ball in the
original atlas observation collar.
-/

noncomputable section
open Set Filter Function Metric Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Smoothing Installation Correction.IntegerCarriers Correction.Phase1 NewBatch09 CriticalEmbedding.Phase1
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

variable {κ «ι» J S F M : Type*} {n q : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [Fintype «ι»] [DecidableEq «ι»] [CompactSpace M] [T2Space M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Q" => E q
local notation "Pos" => {a : ℝ // 0 < a}
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Word" => MixedIntegerWord κ «ι» S F n q
local notation "Row" => κ →₀ ℤ
set_option quotPrecheck false

def materialGridRadius (n : ℕ) (b : Pos) : ℝ := (Real.sqrt (n:ℝ)+1)*(b:ℝ)

theorem materialGridRadius_pos (n : ℕ) (b : Pos) : 0 < materialGridRadius n b :=
  mul_pos (by positivity) b.2

/-- The three-quarter support bound holds on the *closed* physical
support. Equality at a boundary point is permitted. -/
theorem physicalGridSourceBody_coordinate (L : Site) (o : «ι» → X) (b : Pos)
    (i : «ι») (m : Fin n → ℤ) {z : X}
    (hz : z ∈ physicalGridSourceBody L.atlas L.center L.scale o b i m) (k : Fin n) :
    |(z-nativeGridCenter (o i) b m) k| ≤ (3/4:ℝ)*(b:ℝ) := by
  obtain ⟨x,hx,rfl⟩ := hz
  let e := L.chart i
  let raw := nativeChart e (nativeGridCenter (o i) b m) b
  have source := L.atlas.subordinate i (physicalGridMask_tsupport L.atlas L.center L.scale o b i m hx)
  have normed : |raw x k| ≤ 3/4 := by
    by_contra! high
    have cont : ContinuousAt (fun y ↦ |raw y k|) x :=
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).continuousAt.comp (raw.continuousAt source)).abs
    have vanish : physicalGridMask L.atlas L.center L.scale o b i m =ᶠ[𝓝 x] fun _ ↦ (0:ℝ) := by
      filter_upwards [cont (Ioi_mem_nhds high)] with y hy
      have cube : gridCardinalCube (raw y) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (gridCardinalLine_off hy.le)
      change L.atlas.part i y*gridCardinalCube (raw y) = 0
      rw [cube,mul_zero]
    exact (notMem_tsupport_iff_eventuallyEq.mpr vanish) hx
  have identity : e x-nativeGridCenter (o i) b m = (b:ℝ) • raw x := by
    change _ = (b:ℝ) • ((b:ℝ)⁻¹ • (e x-nativeGridCenter (o i) b m))
    rw [smul_smul,mul_inv_cancel₀ b.2.ne',one_smul]
  change |(e x-nativeGridCenter (o i) b m) k| ≤ _
  rw [identity,PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos b.2]
  exact (mul_le_mul_of_nonneg_left normed b.2.le).trans_eq (mul_comm _ _)

/-- The same nominal center works for every selected frequency in this
cell. The strict slack also covers the zero-dimensional chart. -/
theorem physicalGridSourceBody_ball (L : Site) (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ) :
    physicalGridSourceBody L.atlas L.center L.scale o b i m ⊆
      ball (nativeGridCenter (o i) b m) (materialGridRadius n b) := by
  intro z hz
  let v := z-nativeGridCenter (o i) b m
  have each (k : Fin n) : (v k)^2 ≤ ((b:ℝ))^2 := by
    have bound := physicalGridSourceBody_coordinate L o b i m hz k
    exact sq_le_sq.mpr (by rw [abs_of_pos b.2]; exact bound.trans (by linarith only [b.2.le]))
  have sum : ‖v‖^2 ≤ (n:ℝ)*(b:ℝ)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) ↦ each k)
  have radical : ‖v‖ ≤ Real.sqrt (n:ℝ)*(b:ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) b.2.le)).mp
    simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] using sum
  apply Metric.mem_ball.mpr
  rw [dist_eq_norm]
  change ‖v‖ < (Real.sqrt (n:ℝ)+1)*(b:ℝ)
  exact radical.trans_lt (by linarith only [b.2])

/-- From any genuine point of the cell, every point of its closed
purchased ball is still in the fixed source observation collar. No
frame or smoothness condition is inferred outside that collar. -/
theorem physicalGrid_closedBall_observed (L : Site) (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ)
    (active : (physicalGridSourceBody L.atlas L.center L.scale o b i m).Nonempty)
    (fit : 2*materialGridRadius n b ≤ L.atlas.radius) :
    closedBall (nativeGridCenter (o i) b m) (materialGridRadius n b) ⊆ L.obs i := by
  classical
  let center := nativeGridCenter (o i) b m
  let r := materialGridRadius n b
  obtain ⟨a,ha⟩ := active
  have hnear := Metric.mem_ball.mp (physicalGridSourceBody_ball L o b i m ha)
  intro y hy
  apply physicalGridSourceBody_observation_collar L o b i m
  apply mem_thickening_iff.mpr
  refine ⟨a,ha,?_⟩
  have distA := dist_triangle y center a
  rw [dist_comm center a] at distA
  have distY := Metric.mem_closedBall.mp hy
  change dist y center ≤ r at distY
  change dist a center < r at hnear
  change 2*r ≤ _ at fit
  linarith only [distA,distY,hnear,fit]

section Mesh
/-- The conversion between a coordinate cube and a Euclidean ball is
already paid by this mesh fraction. It also preserves the original
atlas collar and the determinant-dependent spectral radius. -/
def materialGridFraction (n : ℕ) (radius spectral C : Pos) : Pos :=
  ⟨min 1 (min ((radius:ℝ)/(2*(Real.sqrt (n:ℝ)+1))) ((spectral:ℝ)/((Real.sqrt (n:ℝ)+1)*(C:ℝ)))),
   lt_min zero_lt_one (lt_min (div_pos radius.2 (by positivity))
     (div_pos spectral.2 (mul_pos (by positivity) C.2)))⟩

theorem materialGridFraction_le_one (n : ℕ) (radius spectral C : Pos) :
    ((materialGridFraction n radius spectral C):ℝ) ≤ 1 := min_le_left _ _

theorem materialGridFraction_spec (n : ℕ) (radius spectral C : Pos)
    {base d Δ : ℝ} (hbase : 0 < base) (base₁ : base ≤ 1) (hd : 0 < d) (d₁ : d ≤ 1)
    (det : d ≤ (C:ℝ)*Δ) :
    let κ := materialGridFraction n radius spectral C
    let b : Pos := ⟨(κ:ℝ)*base*d,mul_pos (mul_pos κ.2 hbase) hd⟩
    2*materialGridRadius n b ≤ radius ∧ materialGridRadius n b ≤ (spectral:ℝ)*Δ := by
  intro κ b
  let f := Real.sqrt (n:ℝ)+1
  have hf : 0 < f := by dsimp [f]; positivity
  have nonneg : 0 ≤ Δ := by
    by_contra! negative
    exact (not_lt_of_ge det) ((mul_neg_of_pos_of_neg C.2 negative).trans hd)
  have shrink : (κ:ℝ)*base ≤ κ := (mul_le_mul_of_nonneg_left base₁ κ.2.le).trans_eq (mul_one _)
  have small : (b:ℝ) ≤ κ := ((mul_le_mul_of_nonneg_left d₁ (mul_nonneg κ.2.le hbase.le)).trans_eq (mul_one _)).trans shrink
  have original : (κ:ℝ) ≤ (radius:ℝ)/(2*f) := (min_le_right _ _).trans (min_le_left _ _)
  have angular : (κ:ℝ) ≤ (spectral:ℝ)/(f*(C:ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  have native : (κ:ℝ)*(2*f) ≤ radius := (le_div_iff₀ (mul_pos (by norm_num) hf)).mp original
  have res : (κ:ℝ)*(f*(C:ℝ)) ≤ spectral := (le_div_iff₀ (mul_pos hf C.2)).mp angular
  have floor : (b:ℝ) ≤ (κ:ℝ)*((C:ℝ)*Δ) := (mul_le_mul_of_nonneg_right shrink hd.le).trans
    (mul_le_mul_of_nonneg_left det κ.2.le)
  constructor
  · change 2*(f*(b:ℝ)) ≤ _
    calc
      _ = (b:ℝ)*(2*f) := by ring
      _ ≤ (κ:ℝ)*(2*f) := mul_le_mul_of_nonneg_right small (mul_nonneg (by norm_num) hf.le)
      _ ≤ _ := native
  · change f*(b:ℝ) ≤ _
    calc
      _ ≤ f*((κ:ℝ)*((C:ℝ)*Δ)) := mul_le_mul_of_nonneg_left floor hf.le
      _ = ((κ:ℝ)*(f*(C:ℝ)))*Δ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right res nonneg
end Mesh

section Costs
variable [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The geometric expenditures are fixed before selecting either the
mesh or a signed label. The radial Lipschitz fee is the TB10 determinant
fee for movement of the actual kernel columns. -/
structure MaterialGridKernelCosts where
  angles : ℝ≥0
  rowSlope : ℝ≥0
  hessian : ℝ≥0

namespace MaterialGridKernelCosts
variable (C : MaterialGridKernelCosts) (j : S ≃ₗ[ℝ] SymmetricSquare (E n))
  (β : Module.Basis J ℝ (StrongDual ℝ (E n))) (u : Module.Basis J ℝ F) (R : MixedInverseRates)

def joint (R : MixedInverseRates) : Pos :=
  ⟨1/max 1 (R.rightInverse:ℝ),one_div_pos.mpr (zero_lt_one.trans_le (le_max_left _ _))⟩

def rates : MixedInverseRates := {R with kernel := kernelColumnPrice u (joint R)}

def driftRate : ℝ≥0 :=
  ⟨materialKernelDriftFactor j*((C.rowSlope:ℝ)+1),mul_nonneg (materialKernelDriftFactor_pos j).le (by positivity)⟩

def columnRate : ℝ≥0 := ⟨materialPencilColumnCost j β, by
  unfold materialPencilColumnCost
  exact mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)⟩

def frameRate : ℝ≥0 :=
  let γ := joint R
  materialPencilDetPrice j β u γ C.angles*columnRate j β*C.angles*
    (C.driftRate j*kernelColumnPrice u γ/Real.toNNReal (γ:ℝ))

def angleRate : ℝ≥0 :=
  let γ := joint R
  materialPencilDetPrice j β u γ C.angles*Real.toNNReal (materialPencilColumnCost j β*(kernelColumnPrice u γ:ℝ))

def spectralFraction : Pos :=
  (exists_material_kernel_radius_fraction (joint R) (C.driftRate j) (C.frameRate j β u R)
    (C.angleRate j β u R) (C.hessian+1)).choose

theorem spectralFraction_spec {Δ r err : ℝ} (hd : 0 < Δ) (h1 : Δ ≤ 1) (hr : 0 ≤ r)
    (scale : r ≤ (C.spectralFraction j β u R:ℝ)*Δ)
    (center : err ≤ (C.spectralFraction j β u R:ℝ)*Δ) :
    let γ := joint R
    let V := kernelColumnPrice u γ
    let K := materialPencilDetPrice j β u γ C.angles
    let rB := materialKernelDriftFactor j*((C.rowSlope:ℝ)+1)*r
    let moved := (K:ℝ)*materialPencilColumnCost j β*(C.angles:ℝ)*(rB*(V:ℝ)/(γ:ℝ))
    let radius := err+4*((C.hessian:ℝ)+1)*r
    rB ≤ (γ:ℝ)/2 ∧ radius ≤ 1 ∧ moved+(C.angleRate j β u R:ℝ)*radius ≤ Δ := by
  intro γ V K rB moved radius
  have paid := (exists_material_kernel_radius_fraction (joint R) (C.driftRate j) (C.frameRate j β u R)
    (C.angleRate j β u R) (C.hessian+1)).choose_spec.2 Δ r err hd h1 hr scale center
  have frame : (C.frameRate j β u R:ℝ)*r = moved := by
    change (((K * columnRate j β * C.angles * (C.driftRate j * V / Real.toNNReal (γ : ℝ)) : ℝ≥0) : ℝ)) * r = moved
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_mul,
      Real.coe_toNNReal _ γ.2.le]
    change ((K : ℝ) * materialPencilColumnCost j β * (C.angles : ℝ) *
      ((materialKernelDriftFactor j * ((C.rowSlope : ℝ) + 1)) * (V : ℝ) / (γ : ℝ))) * r = moved
    dsimp only [moved, rB]
    ring
  exact ⟨paid.1,by simpa only [NNReal.coe_add,NNReal.coe_one] using paid.2.1,
    by simpa only [frame,NNReal.coe_add,NNReal.coe_one] using paid.2.2⟩
end MaterialGridKernelCosts

/-- The center test uses the ambient columns of the specified
isometric reading of the actual center kernel. This matrix is already
fixed before the TB10 graph extending those columns is chosen. -/
def materialGridCenterMatrix (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (B : S →L[ℝ] Q) (e : B.ker ≃ₗᵢ[ℝ] F) (ξ : StrongDual ℝ X) : Matrix J J ℝ :=
  let inc := B.ker.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  fun k l ↦ coordinatePencilOperator j (Complex.reCLM.comp (Complex.ofRealCLM.comp ξ)) inc (β l) (u k)

def materialGridCenterCarrier (L : Site) (i : «ι») (l : Row) (x : ℝ) (z : X) : X →L[ℝ] ℂ :=
  let a := fun y : X ↦ Complex.exp (Complex.I*((∑ v ∈ l.support, (l v:ℝ)*L.phase i v y/L.wavelength i v : ℝ):ℂ))
  (-Complex.I*(L.amplitude^x:ℝ)*(a z)⁻¹) • fderiv ℝ a z

end Costs

section Material
variable [DecidableEq κ] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Raw carrier data on the closed receiver ball. Numerical entries
concern the actual phases, normal rows, and transported frame. No mixed
word, moving kernel chart, or measured determinant is supplied. -/
structure MaterialGridCarrierSource (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (C : MaterialGridKernelCosts) (N : ℕ)
    (i : «ι») (label : Row) (center : X) (r exponent Δ : ℝ) where
  domain : Set X
  openDomain : IsOpen domain
  readingDomain : closedBall center r ⊆ domain
  frame : X → Q →L[ℝ] Y
  strength : X → Q →L[ℝ] Q
  referenceBasis : (physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength center).ker ≃ₗᵢ[ℝ] F
  nominal : StrongDual ℝ X
  angleBound : ‖Complex.ofRealCLM.comp nominal‖+1 ≤ C.angles
  centerCost : dist (materialGridCenterCarrier L i label exponent center) (Complex.ofRealCLM.comp nominal) ≤
    (C.spectralFraction j β u R:ℝ)*Δ
  spectrum : 2*Δ ≤ |(materialGridCenterMatrix j β u
    (physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength center) referenceBasis nominal).det|
  fastest : ∀ l ∈ label.support, L.amplitude^exponent ≤ L.wavelength i l
  phaseSmooth : ∀ l ∈ label.support, ContDiffOn ℝ ∞ (L.phase i l) domain
  phaseFirst : ∀ z ∈ closedBall center r, ∀ l ∈ label.support, ‖fderiv ℝ (L.phase i l) z‖ ≤ R.phase
  hessian : ∀ z ∈ closedBall center r, ∀ l ∈ label.support, ‖iteratedFDeriv ℝ 2 (L.phase i l) z‖ ≤ C.hessian
  phaseJets : ∀ k, 1 ≤ k → k ≤ N → ∀ z ∈ closedBall center r, ∀ l ∈ label.support,
    (Real.sqrt (L.amplitude^exponent))^k*‖iteratedFDeriv ℝ (k+1) (L.phase i l) z‖ ≤ (R.phaseJet:ℝ)*Δ
  rowSlope : ∀ z ∈ closedBall center r, (∑ l : Fin q, ‖iteratedFDeriv ℝ 1 (normalizedNormalShapeRow
    L.slope (L.G ∘ ((L.chart i).symm : X → M)) (physicalShapeColumns frame strength l)) z‖) ≤ C.rowSlope
  material : PhysicalSourceRowGeometry j L.slope (L.G ∘ ((L.chart i).symm : X → M)) frame strength
    domain (closedBall center r) (Real.sqrt (L.amplitude^exponent)) (Δ/2) N R.immersion R.position
    (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength

/-- Translate A's center matrix directly from its intrinsic pencil on
the chosen kernel basis. The projected real covector is the very same
nominal reading that is supplied to the integer phase comparison. -/
theorem materialGridCenterMatrix_eq_intrinsic (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (B : S →L[ℝ] Q)
    (e : B.ker ≃ₗᵢ[ℝ] F) (ξ : StrongDual ℝ X) :
    materialGridCenterMatrix j β u B e ξ = (fun k l ↦ normedMixedStressPencil j B ξ (β l) (e.symm (u k))) := by
  ext k l
  rfl

/-- The true logarithmic derivative of the signed exponent reads the
original real phase sum, including its physical wavelengths. -/
theorem materialGridCenterCarrier_eq (L : Site) (i : «ι») (l : Row) (x : ℝ) (z : X)
    (fast : ∀ a ∈ l.support, L.amplitude^x ≤ L.wavelength i a)
    (reg : ∀ a ∈ l.support, ContDiffAt ℝ 2 (L.phase i a) z) :
    materialGridCenterCarrier L i l x z = Complex.ofRealCLM.comp
      (∑ a ∈ l.support, ((l a:ℝ)*(L.amplitude^x/L.wavelength i a)) • fderiv ℝ (L.phase i a) z) := by
  exact (normalized_carrier_fderiv_and_jet_bound l (L.phase i) (L.wavelength i)
    (Real.rpow_pos_of_pos L.positive x) fast 1 z reg).1

private theorem complexified_covector_dist (a b : StrongDual ℝ X) :
    dist (Complex.ofRealCLM.comp a) (Complex.ofRealCLM.comp b) ≤ dist a b := by
  simp only [dist_eq_norm]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,Complex.ofRealCLM_apply,
    ← Complex.ofReal_sub,Complex.norm_real] using (a-b).le_opNorm x

/-- Build the source record from real center readings, the true
affine phase germs, the preregistered atlas price, and the physical
source row. None of the three phase-jet tables is a new hypothesis. -/
def MaterialGridCarrierSource.of_material_center (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (C : MaterialGridKernelCosts) (N : ℕ) (N₁ : 1 ≤ N)
    (i : «ι») (label : Row) (o : X) (r exponent Δ : ℝ) (hr : 0 ≤ r)
    (domain : Set X) (op : IsOpen domain) (inside : closedBall o r ⊆ domain) (seen : closedBall o r ⊆ L.obs i)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q)
    (B : TransferBlock) (book : CorrectionSourceObservation L.atlas B N)
    (src : κ → «ι») (letter : κ → StrongDual ℝ X) (offset : κ → ℝ) (price : ℝ≥0)
    (letterPaid : ∀ l ∈ label.support, ‖letter l‖ ≤ price)
    (active : ∀ z ∈ closedBall o r, ∀ l ∈ label.support, src l ∈ L.atlas.part.fintsupport ((L.chart i).symm z))
    (germs : ∀ z ∈ closedBall o r, ∀ l ∈ label.support, L.phase i l =ᶠ[𝓝 z]
      materialAffinePhase L.atlas L.center L.scale (src l) (letter l) (offset l) ∘ ((L.chart i).symm : X → M))
    (smooth : ∀ l ∈ label.support, ContDiffOn ℝ ∞ (L.phase i l) domain) :
    let t := max 1 (B.transitionPrice:ℝ)
    let w := L.amplitude^exponent
    let ell := Real.sqrt w
    let map := L.G ∘ ((L.chart i).symm : X → M)
    let row := physicalMaterialShapeRow j L.slope map frame strength o
    let ξ := ∑ a ∈ label.support, ((label a:ℝ)*(w/L.wavelength i a)) • fderiv ℝ (L.phase i a) o
    (price:ℝ)*t ≤ R.phase → (price:ℝ)*t^(N+1) ≤ R.phaseJet → (price:ℝ)*(B.transitionPrice:ℝ)^2 ≤ C.hessian →
    ell ≤ 1 → ell ≤ Δ → (∀ a ∈ label.support, w ≤ L.wavelength i a) →
    ∀ (e : row.ker ≃ₗᵢ[ℝ] F) (ξ₀ : StrongDual ℝ X), ‖Complex.ofRealCLM.comp ξ₀‖+1 ≤ C.angles →
    dist ξ ξ₀ ≤ (C.spectralFraction j β u R:ℝ)*Δ →
    2*Δ ≤ |(Matrix.det (fun k l ↦ normedMixedStressPencil j row ξ₀ (β l) (e.symm (u k))))| →
    (∀ z ∈ closedBall o r, (∑ l : Fin q, ‖iteratedFDeriv ℝ 1
      (normalizedNormalShapeRow L.slope map (physicalShapeColumns frame strength l)) z‖) ≤ C.rowSlope) →
    PhysicalSourceRowGeometry j L.slope map frame strength domain (closedBall o r) ell (Δ/2) N
      R.immersion R.position (2*(R.shapeJet:ℝ)) R.rightInverse R.frame R.strength →
    MaterialGridCarrierSource (q := q) L j β u R C N i label o r exponent Δ := by
  intro t w ell map row ξ p₀ p₁ p₂ small fits fast e ξ₀ cap center gap rowFee source
  have hp := materialWord_affine_phase_prices L B N book i label (closedBall o r) seen src letter offset
    price price.2 letterPaid active germs (Real.sqrt_nonneg w) small fits
  have firstBlock : CorrectionSourceObservation L.atlas B 1 :=
    fun c s hs i z hz ↦ (book c s hs i z hz).lower_grade N₁
  have second := actual_material_anchor_phase_hessians L B firstBlock i label (closedBall o r) seen src letter offset
    price letterPaid active germs
  have coord := materialGridCenterCarrier_eq L i label exponent o fast
    (fun l hl ↦ ((smooth l hl).contDiffAt (op.mem_nhds (inside (mem_closedBall_self hr)))).of_le (by simp))
  refine ⟨domain,op,inside,frame,strength,e,ξ₀,cap,?_,?_,fast,smooth,
    fun z hz l hl ↦ (hp.1 z hz l hl).trans p₀,fun z hz l hl ↦ (second z hz l hl).trans p₂,
    fun k hk kN z hz l hl ↦ (hp.2 k hk kN z hz l hl).trans
      (mul_le_mul_of_nonneg_right p₁ ((Real.sqrt_nonneg w).trans fits)),rowFee,source⟩
  · rw [coord]
    exact (complexified_covector_dist ξ ξ₀).trans center
  · rw [materialGridCenterMatrix_eq_intrinsic]
    exact gap

/-- Build the selected material carrier on its original ball from the single
coarse terminal geometry. The center spectrum is tested on the same rows
and the same nominal covector as in the material purchase. -/
def MaterialGridCarrierSource.of_terminal_mean_geometry
    (L : MixedPhysicalSite κ «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (C : MaterialGridKernelCosts) (N : ℕ) (order : 1 ≤ N)
    (rowPrice : ℝ≥0) (rowCap : rowPrice ≤ R.shapeJet) (slopeCap : rowPrice ≤ C.rowSlope)
    (r : ℕ) (i : «ι») (label : κ →₀ ℤ) (o : X) (radius exponent Δ : ℝ) (hr : 0 ≤ radius)
    (band : blockExponent r ≤ exponent) (domain : Set X) (op : IsOpen domain)
    (inside : closedBall o radius ⊆ domain) (seen : closedBall o radius ⊆ L.obs i)
    (frame : X → E q →L[ℝ] Y) (strength : X → E q →L[ℝ] E q)
    (block : TransferBlock) (book : CorrectionSourceObservation L.atlas block N)
    (src : κ → «ι») (letter : κ → StrongDual ℝ X) (offset : κ → ℝ) (price : ℝ≥0)
    (letterPaid : ∀ l ∈ label.support, ‖letter l‖ ≤ price)
    (active : ∀ z ∈ closedBall o radius, ∀ l ∈ label.support,
      src l ∈ L.atlas.part.fintsupport ((L.chart i).symm z))
    (germs : ∀ z ∈ closedBall o radius, ∀ l ∈ label.support, L.phase i l =ᶠ[𝓝 z]
      materialAffinePhase L.atlas L.center L.scale (src l) (letter l) (offset l) ∘ ((L.chart i).symm : X → M))
    (smooth : ∀ l ∈ label.support, ContDiffOn ℝ ∞ (L.phase i l) domain) :
    let tr := max 1 (block.transitionPrice:ℝ)
    let w := L.amplitude^exponent
    let ell := Real.sqrt w
    let v := Real.sqrt (L.amplitude^blockExponent r)
    let G := L.G ∘ ((L.chart i).symm : X → M)
    let row := physicalMaterialShapeRow j L.slope G frame strength o
    let ξ := ∑ l ∈ label.support, ((label l:ℝ)*(w/L.wavelength i l)) • fderiv ℝ (L.phase i l) o
    (price:ℝ)*tr ≤ R.phase → (price:ℝ)*tr^(N+1) ≤ R.phaseJet →
    (price:ℝ)*(block.transitionPrice:ℝ)^2 ≤ C.hessian → ell ≤ Δ →
    (∀ l ∈ label.support, w ≤ L.wavelength i l) →
    ∀ (e : row.ker ≃ₗᵢ[ℝ] F) (ξ₀ : StrongDual ℝ X), ‖Complex.ofRealCLM.comp ξ₀‖+1 ≤ C.angles →
    dist ξ ξ₀ ≤ (C.spectralFraction j β u R:ℝ)*Δ →
    2*Δ ≤ |(Matrix.det (fun k l ↦ normedMixedStressPencil j row ξ₀ (β l) (e.symm (u k))))| →
    PhysicalSourceRowGeometry j L.slope G frame strength domain (closedBall o radius) v v N
      R.immersion R.position rowPrice R.rightInverse R.frame R.strength →
    MaterialGridCarrierSource (q := q) L j β u R C N i label o radius exponent Δ := by
  intro tr w ell v G row ξ phaseCap phaseJetCap hessianCap fits fast e ξ₀ angle center spectrum coarse
  have pos : 0 < v := Real.sqrt_pos.2 (Real.rpow_pos_of_pos L.positive _)
  have leWidth : ell ≤ v := Real.sqrt_le_sqrt (Real.rpow_le_rpow_of_exponent_ge L.positive L.small band)
  have small : ell ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (Real.rpow_le_one L.positive.le L.small ((blockExponent_pos r).le.trans band))
  obtain ⟨slope, geometry⟩ := coarse.at_selected_width order pos (Real.sqrt_nonneg _) leWidth fits rowCap
  exact MaterialGridCarrierSource.of_material_center L j β u R C N order i label o radius exponent Δ hr
    domain op inside seen frame strength block book src letter offset price letterPaid active germs smooth
    phaseCap phaseJetCap hessianCap small fits fast e ξ₀ angle center spectrum
    (fun z hz ↦ (slope z hz).trans (show (rowPrice:ℝ) ≤ C.rowSlope from slopeCap)) geometry


/-- Purchase the two uses of the coarse terminal row at the same early price. -/
def terminalMaterialRowBooks (R : MixedInverseRates) (C : MaterialGridKernelCosts) (price : ℝ≥0) :
    MixedInverseRates × MaterialGridKernelCosts :=
  ({R with shapeJet := max R.shapeJet price}, {C with rowSlope := max C.rowSlope price})

/-- Use the early books in the actual center solver. The remaining arguments are
the original chart, terminal frame, signed phase data, center spectrum and coarse geometry. -/
def MaterialGridCarrierSource.of_prepaid_terminal_mean_geometry
    (L : MixedPhysicalSite κ «ι» n M) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (C : MaterialGridKernelCosts) (rowPrice : ℝ≥0) (N : ℕ) (order : 1 ≤ N) :=
  MaterialGridCarrierSource.of_terminal_mean_geometry (q := q) L j β u
    (terminalMaterialRowBooks R C rowPrice).1 (terminalMaterialRowBooks R C rowPrice).2 N order rowPrice
    (le_max_right R.shapeJet rowPrice) (le_max_right C.rowSlope rowPrice)


/-- A selected material cell is solved on its true lattice-centered
ball. The inclusion of K in the ball and the ball in the analytic jet
buffer are conclusions. The factor two in the nominal spectrum pays
both losses already included in the spectral fraction. -/
theorem materialGridCarrier_measured (L : Site) (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (R : MixedInverseRates) (C : MaterialGridKernelCosts) (N : ℕ)
    (label : Row) (x Δ : ℝ) (hd : 0 < Δ) (h1 : Δ ≤ 1)
    (mass : (∑ l ∈ label.support, |(label l:ℝ)|) ≤ 4)
    (scale : materialGridRadius n b ≤ (C.spectralFraction j β u R:ℝ)*Δ) :
    let center := nativeGridCenter (o i) b m
    let r := materialGridRadius n b
    let K := physicalGridSourceBody L.atlas L.center L.scale o b i m
    let rates := MaterialGridKernelCosts.rates u R
    ∀ source : MaterialGridCarrierSource (q := q) L j β u R C N i label center r x Δ,
    let B := physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M)) source.frame source.strength
    ∃ c : KernelAtlasChart B F center, c.domain = ball center r ∧
      c.inclusion center = (B center).ker.subtypeL.comp source.referenceBasis.symm.toContinuousLinearEquiv.toContinuousLinearMap ∧
      (materialKernelPatch L j i center x Δ source.domain K source.frame source.strength c).Measured β u rates N label := by
  intro center r K rates source B
  have bp := materialGridRadius_pos n b
  have localK := physicalGridSourceBody_ball L o b i m
  let err := dist (materialGridCenterCarrier L i label x center) (Complex.ofRealCLM.comp source.nominal)
  have fit := C.spectralFraction_spec j β u R hd h1 bp.le scale source.centerCost
  obtain ⟨U,_,_,observed,_,_,_,cell⟩ := exists_kernel_measured_window L j i source.frame source.strength source.domain
    o b m x Δ β u R C.angles C.rowSlope C.hessian N label (closedBall center r)
    source.openDomain source.readingDomain (localK.trans ball_subset_closedBall) hd h1
    source.phaseSmooth source.phaseFirst source.hessian mass source.rowSlope source.fastest source.phaseJets source.material
  obtain ⟨c,window,cols,finish⟩ := cell center r (mem_closedBall_self bp.le) bp localK
    (ball_subset_closedBall.trans observed) fit.1 source.referenceBasis
  refine ⟨c,window,cols,finish source.nominal err ?_⟩
  let γ := MaterialGridKernelCosts.joint R
  let total := err+4*((C.hessian:ℝ)+1)*r
  have arg : max 0 total ≤ 1 := max_le zero_le_one fit.2.1
  refine ⟨(add_le_add le_rfl arg).trans source.angleBound,le_rfl,?_⟩
  have reserve := add_le_add (le_refl Δ) fit.2.2
  have spectral := source.spectrum
  unfold materialGridCenterMatrix at spectral
  change 2*Δ ≤ |(Matrix.det (fun k l ↦ coordinatePencilOperator j
    (Complex.reCLM.comp (Complex.ofRealCLM.comp source.nominal))
    ((B center).ker.subtypeL.comp source.referenceBasis.symm.toContinuousLinearEquiv.toContinuousLinearMap) (β l) (u k)))| at spectral
  rw [← cols] at spectral
  apply le_trans _ spectral
  simpa only [← add_assoc, ← two_mul, MaterialGridKernelCosts.joint, MaterialGridKernelCosts.angleRate, MaterialGridKernelCosts.rates] using reserve

end Material

section PhysicalSpacing
variable {A : BufferedScalarAtlas «ι» n M} {c : «ι» → E n} {s : {a : ℝ // 0 < a}} {hs : (s:ℝ) ≤ 1}
  {B : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
  {Fstar : M → E (criticalDim n)} {σ : ℝ} {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}

/-- The physical feedback and the radius conversion use a single mesh.
Its amplitude cap precedes the state, and both carrier bands fit it. -/
theorem PhysicalIterationStandard.material_grid_spacing (std : PhysicalIterationStandard A c s hs B metric Fstar σ r p)
    (exp : (B r).ε = blockExponent r/2048) (P : PhysicalFeedbackParameters n r) (spectral detPrice : Pos) :
    let κ := materialGridFraction n ⟨A.radius,A.radius_pos⟩ spectral detPrice
    p.amplitude ≤ physicalFeedbackEntryCap r (κ:ℝ)⁻¹ 1 →
    let b := physicalGridSpacing p.amplitude p.width (B r).ε P.detLoss κ
    ∃ hb : 0 < b, b ≤ 1 ∧ 2*materialGridRadius n ⟨b,hb⟩ ≤ A.radius ∧
      (∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r+2*P.β → Real.sqrt (p.amplitude^x) ≤ b) ∧
      ∀ Δ : ℝ, p.amplitude^P.detLoss ≤ (detPrice:ℝ)*Δ →
        materialGridRadius n ⟨b,hb⟩ ≤ (spectral:ℝ)*Δ := by
  intro κ cap b
  have κ1 : (κ:ℝ) ≤ 1 := materialGridFraction_le_one n ⟨A.radius,A.radius_pos⟩ spectral detPrice
  let base := p.width*p.amplitude^(B r).ε
  let d := p.amplitude^P.detLoss
  have hε : 0 ≤ (B r).ε := by rw [exp]; exact div_nonneg (blockExponent_pos r).le (by norm_num)
  have posBase : 0 < base := mul_pos p.width_pos (Real.rpow_pos_of_pos p.positive _)
  have baseSmall : base ≤ 1 := mul_le_one₀ p.width_le_one (Real.rpow_nonneg p.positive.le _)
    (Real.rpow_le_one p.positive.le p.small.le hε)
  have hD : 0 < d := Real.rpow_pos_of_pos p.positive _
  have dSmall : d ≤ 1 := Real.rpow_le_one p.positive.le p.small.le
    (add_nonneg P.eta_pos.le (mul_nonneg (by positivity) P.beta_pos.le))
  have all (Δ : ℝ) (paid : d ≤ (detPrice:ℝ)*Δ) :=
    materialGridFraction_spec n ⟨A.radius,A.radius_pos⟩ spectral detPrice posBase baseSmall hD dSmall paid
  have divFloor : d ≤ (detPrice:ℝ)*(d/(detPrice:ℝ)) := by
    apply le_of_eq
    field_simp [detPrice.2.ne']
  have orig := (all (d/(detPrice:ℝ)) divFloor).1
  have hb : 0 < b := mul_pos (mul_pos κ.2 posBase) hD
  have small : b ≤ 1 :=
    (mul_le_of_le_one_right (mul_nonneg κ.2.le posBase.le) dSmall).trans
      ((mul_le_of_le_one_right κ.2.le baseSmall).trans κ1)
  refine ⟨hb, small, orig, ?_, fun Δ paid ↦ (all Δ paid).2⟩
  intro x band
  -- Use this chart's own spectral fraction as part of the determinant reserve.
  have reserve : p.amplitude ^ P.detLoss ≤ (κ:ℝ)⁻¹ * ((κ:ℝ) * d) := by
    exact le_of_eq (by rw [← mul_assoc, inv_mul_cancel₀ κ.2.ne', one_mul])
  have windows := PhysicalIterationStandard.feedback_windows std exp P
    (C := (κ:ℝ)⁻¹) (Δ := (κ:ℝ) * d) (x := x) (inv_pos.mpr κ.2) reserve band
  have paid := ((physicalFeedbackEntryCap_spec (r := r) (inv_pos.mpr κ.2)
    (le_refl (1:ℝ))).2.2 _ p.positive cap).2
  have size : Real.sqrt (p.amplitude ^ x) ≤ base * ((κ:ℝ) * d) :=
    (div_le_one (mul_pos posBase (mul_pos κ.2 hD))).mp (windows.2.2.2.2.2.2.2.1.trans paid)
  exact size.trans_eq (by change base * ((κ:ℝ) * d) = (κ:ℝ) * base * d; ring)

end PhysicalSpacing

section Selected
variable [DecidableEq κ] [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The raw word and the registered word of the grid coincide in all
four material indices. Both finite sets are the actual mask body.
The receipt identifies the ambient center operator used for A's nominal
test, its selected kernel basis and the constant Riesz metric of the word. -/
structure MaterialGridWordReceipt (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F)
    (R : MixedInverseRates) (C : MaterialGridKernelCosts) (N : ℕ)
    (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ) (label : Row) (x Δ : ℝ)
    (source : MaterialGridCarrierSource L j β u R C N i label (nativeGridCenter (o i) b m) (materialGridRadius n b) x Δ)
    («D» : Word) : Prop where
  origin : «D».source = i
  frequency : «D».label = label
  phase : «D».phase = L.phase i
  wavelength : «D».wavelength = L.wavelength i
  registered : ({«D» with source := i,label := label,phase := L.phase i,wavelength := L.wavelength i} : Word) = «D»
  exponent : «D».exponent = x
  determinant : «D».determinant = Δ/2
  samples : «D».samples = physicalGridSourceBody L.atlas L.center L.scale o b i m
  outer : «D».outerBody = «D».samples
  observed : «D».samples ⊆ L.obs i
  maskSupport : «D».domain ∩ tsupport ((physicalGridMask L.atlas L.center L.scale o b i m) ∘
    ((L.chart i).symm : X → M)) ⊆ «D».outerBody
  physicalSupport : (L.chart i).symm '' «D».outerBody = tsupport (physicalGridMask L.atlas L.center L.scale o b i m)
  solving : «D».samples ⊆ «D».domain
  buffer : ∃ pad : ℝ, 0 < pad ∧ thickening pad «D».outerBody ⊆ «D».domain
  raw : (MaterialGridKernelCosts.rates u R).buffered.words j β u ({«D».blank with seed := 1} : Word)
    (L.chart i) L.G L.slope L.amplitude N
  row : «D».B = physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M)) source.frame source.strength
  centerColumns : «D».kernel.inclusion (nativeGridCenter (o i) b m) =
    (physicalMaterialShapeRow j L.slope (L.G ∘ ((L.chart i).symm : X → M)) source.frame source.strength
      (nativeGridCenter (o i) b m)).ker.subtypeL.comp source.referenceBasis.symm.toContinuousLinearEquiv.toContinuousLinearMap
  metric : «D».H = fun _ ↦ (InnerProductSpace.toDual ℝ S).toContinuousLinearEquiv

theorem exists_materialGridWordReceipt (L : Site) (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (R : MixedInverseRates) (C : MaterialGridKernelCosts) (N : ℕ)
    (o : «ι» → X) (b : Pos) (i : «ι») (m : Fin n → ℤ) (label : Row) (x Δ : ℝ)
    (hd : 0 < Δ) (h1 : Δ ≤ 1) (mass : (∑ l ∈ label.support, |(label l:ℝ)|) ≤ 4)
    (size : materialGridRadius n b ≤ (C.spectralFraction j β u R:ℝ)*Δ)
    (source : MaterialGridCarrierSource L j β u R C N i label (nativeGridCenter (o i) b m) (materialGridRadius n b) x Δ) :
    ∃ «D» : Word, MaterialGridWordReceipt L j β u R C N o b i m label x Δ source «D» := by
  obtain ⟨chart,_,cols,measured⟩ := materialGridCarrier_measured L o b i m j β u R C N label x Δ hd h1 mass size source
  let P := materialKernelPatch L j i (nativeGridCenter (o i) b m) x Δ source.domain
    (physicalGridSourceBody L.atlas L.center L.scale o b i m) source.frame source.strength chart
  obtain ⟨O,pad,_,sample,_,positive,buffer,raw⟩ := measured.unitBlank mass
  let «D» := P.cell label O
  have price : (MaterialGridKernelCosts.rates u R).buffered.words j β u ({«D».blank with seed := 1} : Word)
      (L.chart i) L.G L.slope L.amplitude N := raw
  have cutoff := physicalGrid_mask_samples L.atlas L.center L.scale o b i m L.smallScale
    (Ω := O) price.inChart
  exact ⟨«D»,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,cutoff.2.1,cutoff.1,
    physicalGridSourceBody_inverse_image L o b i m,sample,⟨pad,positive,buffer⟩,price,rfl,cols,rfl⟩

#print axioms MaterialGridWordReceipt
#print axioms MaterialGridWordReceipt.mk
#print axioms exists_materialGridWordReceipt

variable (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : {a : ℝ // 0 < a}) (box : Finset (Fin n → ℤ))
  (enough : ∀ i x, x ∈ tsupport (L.atlas.part i) → gridCardinalStencil (nativeChart (L.chart i) (o i) b x) ⊆ box)
local notation "I" => (Finset.univ ×ˢ box : Finset («ι» × (Fin n → ℤ)))
local notation "partΠ" => physicalGridPartition L.atlas L.center L.scale o b box enough
local notation "origin" => (fun c : I ↦ c.val.1)
local notation "K" => (fun c : I ↦ physicalGridSourceBody L.atlas L.center L.scale o b (origin c) c.val.2)
local notation "center" => (fun c : I ↦ nativeGridCenter (o (origin c)) b c.val.2)

/-- Install a family of geometric words only on the selected subtype.
When the spectrum is empty the family has no entries. Global phases,
the original grid partition, and the row selected by the lower physical
weights are preserved. The material supplier is only called on balls
already proved to lie in the actual atlas observation set. -/
theorem exists_selected_material_grid_geometry (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (R : MixedInverseRates)
    (C : MaterialGridKernelCosts) (N : ℕ) (U V W : Weight) (stage : Fin 3) (primary : MixedPrimaryCover L U)
    (x Δ : I → Row → ℝ) (collar : 2*materialGridRadius n b ≤ L.atlas.radius) :
    let palette := fun c : I ↦ fourierCellPrimaryPalette L U primary (origin c) (nativeGridPaletteWindow L o b (origin c) c.val.2)
    let labels := fun c : I ↦ selectedReturnWordSet (palette c) (stage.val+2) (K c) (L.forcing U V W stage (origin c))
    let r := materialGridRadius n b
    (∀ c (l : ↥(labels c)), 0 < Δ c l ∧ Δ c l ≤ 1 ∧ r ≤ (C.spectralFraction j β u R:ℝ)*Δ c l) →
    ∀ material : ∀ c (l : ↥(labels c)), closedBall (center c) r ⊆ L.obs (origin c) →
      MaterialGridCarrierSource L j β u R C N (origin c) l (center c) r (x c l) (Δ c l),
    (∀ z, ((partΠ).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (∀ c (l : ↥(labels c)), closedBall (center c) r ⊆ L.obs (origin c)) ∧
      ∃ words : (c : I) → ↥(labels c) → Word,
      ∀ c (l : ↥(labels c)) (seen : closedBall (center c) r ⊆ L.obs (origin c)),
        MaterialGridWordReceipt L j β u R C N o b (origin c) c.val.2 l (x c l) (Δ c l) (material c l seen) (words c l) := by
  classical
  intro palette labels r sizes material
  have body (c : I) (l : ↥(labels c)) : (K c).Nonempty := by
    obtain ⟨y,hy,_,_,_⟩ := (selectedReturnWordSet_spec l.property).2.2.2
    exact ⟨y,hy⟩
  have seen (c : I) (l : ↥(labels c)) : closedBall (center c) r ⊆ L.obs (origin c) :=
    physicalGrid_closedBall_observed L o b (origin c) c.val.2 (body c l) collar
  refine ⟨(physicalGridPartition_spec L.atlas L.center L.scale o b box enough).2.2.1,seen,?_⟩
  have get (c : I) (l : ↥(labels c)) :=
    exists_materialGridWordReceipt L j β u R C N o b (origin c) c.val.2 l (x c l) (Δ c l)
      (sizes c l).1 (sizes c l).2.1 (by
        apply (selectedReturnWordSet_spec l.property).2.2.1.trans
        exact_mod_cast (show stage.val+2 ≤ 4 by omega)) (sizes c l).2.2 (material c l (seen c l))
  exact ⟨fun c l ↦ (get c l).choose,fun c l _ ↦ (get c l).choose_spec⟩

/-- Direct interface to the three-stage selected-word solver. Only the
angular determinant reserve of a true selected label occurs before the
material supplier. The grid spacing theorem discharges the Euclidean
ball-size estimates for all these labels at once. -/
def PhysicalGridSelectedPurchase (j : S ≃ₗ[ℝ] SymmetricSquare X) (β : Module.Basis J ℝ (StrongDual ℝ X))
    (u : Module.Basis J ℝ F) (R : MixedInverseRates) (C : MaterialGridKernelCosts)
    (N : ℕ) (reserve coefficient : ℝ) (enough : ∀ i y, y ∈ tsupport (L.atlas.part i) →
      gridCardinalStencil (nativeChart (L.chart i) (o i) b y) ⊆ box) : Prop :=
  ∀ (U V W : Weight) (stage : Fin 3) (primary : MixedPrimaryCover L U) (x Δ : I → Row → ℝ),
    let palette := fun c : I ↦ fourierCellPrimaryPalette L U primary (origin c)
      (nativeGridPaletteWindow L o b (origin c) c.val.2)
    let labels := fun c : I ↦ selectedReturnWordSet (palette c) (stage.val+2) (K c) (L.forcing U V W stage (origin c))
    let r := materialGridRadius n b
    (∀ c (l : ↥(labels c)), Δ c l ≤ 1 ∧ reserve ≤ coefficient*Δ c l) →
    ∀ material : ∀ c (l : ↥(labels c)), closedBall (center c) r ⊆ L.obs (origin c) →
      MaterialGridCarrierSource L j β u R C N (origin c) l (center c) r (x c l) (Δ c l),
    (∀ z : M, ((physicalGridPartition L.atlas L.center L.scale o b box enough).fintsupport z).card ≤ Fintype.card «ι»*2^n) ∧
      (∀ c (l : ↥(labels c)), closedBall (center c) r ⊆ L.obs (origin c)) ∧
      ∃ words : (c : I) → ↥(labels c) → Word, ∀ c (l : ↥(labels c))
        (seen : closedBall (center c) r ⊆ L.obs (origin c)),
        MaterialGridWordReceipt L j β u R C N o b (origin c) c.val.2 l (x c l) (Δ c l) (material c l seen) (words c l)

end Selected

section Purchase
variable [DecidableEq κ] [Fintype J] [DecidableEq J] [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {B : ℕ → TransferBlock} {metric : ContMDiffRiemannianMetric 𝓘(ℝ,E n) ∞ (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _)}
  {Fstar : M → E (criticalDim n)} {σ : ℝ} {r : ℕ} {p : PhysicalIterationState (n := n) (M := M)}

/-- Select one positive native mesh from the preassigned coefficients
and the physical feedback operation. The cutoff fit for the two bands
and all the selected geometric words belong to this same partition.
The geometric caller never supplies a finished patch or a ball cover. -/
theorem PhysicalIterationStandard.exists_material_purchased_grid (L : Site)
    (std : PhysicalIterationStandard L.atlas L.center L.scale L.smallScale B metric Fstar σ r p)
    (same : L.amplitude = p.amplitude) (exp : (B r).ε = blockExponent r/2048)
    (P : PhysicalFeedbackParameters n r) (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (u : Module.Basis J ℝ F) (R : MixedInverseRates)
    (C : MaterialGridKernelCosts) (N : ℕ) (detPrice : Pos) :
    let frac := C.spectralFraction j β u R
    let κ := materialGridFraction n ⟨L.atlas.radius,L.atlas.radius_pos⟩ frac detPrice
    L.amplitude ≤ physicalFeedbackEntryCap r (κ:ℝ)⁻¹ 1 →
    ∃ b : Pos, (b:ℝ) = physicalGridSpacing L.amplitude p.width (B r).ε P.detLoss κ ∧ (b:ℝ) ≤ 1 ∧
      (∀ x : ℝ, x = blockExponent r ∨ x = blockExponent r+2*P.β → Real.sqrt (L.amplitude^x) ≤ b) ∧
      ∀ o : «ι» → X, ∃ box : Finset (Fin n → ℤ), ∃ enough : ∀ i y, y ∈ tsupport (L.atlas.part i) →
        gridCardinalStencil (nativeChart (L.chart i) (o i) b y) ⊆ box,
        PhysicalGridSelectedPurchase (q := q) L o b box j β u R C N (L.amplitude^P.detLoss) detPrice enough := by
  intro frac κ cap
  have enter : p.amplitude ≤ physicalFeedbackEntryCap r (κ:ℝ)⁻¹ 1 := same ▸ cap
  obtain ⟨pos,one,collar,bands,size⟩ := std.material_grid_spacing exp P frac detPrice enter
  let b : Pos := ⟨physicalGridSpacing p.amplitude p.width (B r).ε P.detLoss κ,pos⟩
  refine ⟨b,by rw [same],one,fun x band ↦ by rw [same]; exact bands x band,?_⟩
  intro o
  obtain ⟨box,enough⟩ := exists_gridStencil_truncation L.atlas L.center L.scale o b
  refine ⟨box,enough,?_⟩
  intro U V W stage primary x Δ palette labels radius floors materials
  exact exists_selected_material_grid_geometry L o b box enough j β u R C N U V W stage primary x Δ collar
    (fun c l ↦ by
      have hD := Real.rpow_pos_of_pos L.positive P.detLoss
      have pd : 0 < Δ c l := pos_of_mul_pos_right (hD.trans_le (floors c l).2) detPrice.2.le
      exact ⟨pd,(floors c l).1,size (Δ c l) (by rw [← same]; exact (floors c l).2)⟩) materials

end Purchase
end CriticalEmbedding.Convergence
end
