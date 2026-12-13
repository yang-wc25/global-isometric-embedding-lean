import CriticalEmbedding.Feedback.FineStress

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Module MeasureTheory Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.Upgrade CriticalEmbedding.Phase1
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint
  GlobalPolynomialEndpoint.UniformEndpoint AngularPolynomial HeldHomotopy KernelTransport
  FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline
  Incidence.DetectorElection Incidence.ActualCopies DenseFundedCharacters
  DenseRewrittenFunding FundedInertia Continuation DirectedMasterFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint Endpoint.InvoicePrimitives Endpoint.GaussianPrimary Reference Convergence Convergence.Smoothing Correction.Phase1
  Correction.IntegerCarriers NewBatch01 NewBatch06 NewBatch09 SignedPencils
  SignedPencils.P03 SignedPencils.P04 SliceCoordinates
open scoped AtlasParameterInstances Classical ContDiff Topology BigOperators NNReal MeasureTheory Manifold
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
attribute [local instance 2500] registeredRootRiemannianENorm
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
section ActualTableFailure
open Endpoint.PrimaryGaussianTransport IsManifold
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.FirstJetClass
section ActualKeptPalette
open CriticalEmbedding.NewBatch01 Correction.IntegerCarriers
local notation "X" => CriticalEmbedding.E n
local notation "Model" => CriticalEmbedding.E n
local notation "Pos" => {s:ℝ//0<s}
section RegisteredFineShell
local notation "Y" => CriticalEmbedding.E (criticalDim n)
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 80000000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 24000
open Function Filter IsManifold GaussianPrimary Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch06 CriticalEmbedding.NewBatch09 CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
open Module MeasureTheory GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.PulseStageMetricBudget Installation.TerminalShapeBudget Incidence.ActualCopies
open scoped AtlasParameterInstances
attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
variable {pos : 0<n} {inv : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos} {Nmin : Fin 2 → ℕ}
  {raw : inv.Inputs → M → ℝ} {z : NativeInteger n pos Nmin} {m : MasterChoices n}
  {ρ sf : OldLine n → M → ℝ} {θ : Fin 2 → M → ℝ}
  {d ds : RetainedSite n (inv.beforePulse+1) → M → ℝ} {ε δ : ℝ}
  {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ} {code : Fin ((inv.beforePulse+1)*colors n) → ℝ}
  {f : M → ReferenceAmbient n} {weight : Fin 4 → M → ℝ} {weak : Fin 4 → M → ReferenceAmbient n}
  {fields : ReferencePulseFields (f:=f) weight weak}
  {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
  {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {spray : NativePhysicalSprayAt inv raw z m ρ sf θ d ds ε δ C code (f:=f)
    (materialPulseInterval 4).2.1.le (fun (_:OldLine n) (_:M×ℝ) ↦ (1:ℝ)) B}
  {parameter : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ}
  {qFrame : ℕ} {names : Fin qFrame ≃ Fin inv.beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n))}
  {atlas : BufferedScalarAtlas L n M} {j₀ : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {met : S ≃L[ℝ] StrongDual ℝ S} {eb : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {chart : L → M} {r δ₁ : ℝ}
  {δpos : 0 < δ₁} {δsmall : δ₁ ≤ r}
local notation "momentCore" idx =>
  nominalUnitChartCore (f:=f) basis₀ inv raw z m ρ sf θ d ds ε δ C code weight (fun _ _ ↦ 1)
    B parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ g (originalCutoffBody atlas chart idx)
local notation "ordinaryLaw" idx => (fun (_ : momentCore idx) k ↦ (volume : Measure (NativeMarkSource 96 k)))
local notation "ordinaryBody" idx => (fun (_ : momentCore idx) k ↦ nativeSamplingUnitBall k)
local notation "packetAt" idx => (fun p ↦ nominalPacketShape basis₀ inv raw z m ρ sf θ d ds ε δ C code
  weight (fun _ _ ↦ 1) B spray parameter (fun a x ↦ (fields.2.1 a x).2) (chart idx) j₀ (Prod.fst p))
variable {cbk : OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray) (q:=parameter)
  (fields:=fields) j₀ basis₀ chart met eb (fun _ _ k ↦ (volume : Measure (NativeMarkSource 96 k)))
  (fun _ _ k ↦ nativeSamplingUnitBall k) r}

section RegisteredFineNearSum
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 60000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

def registeredFineNearUnit (j : W ≃ₗ[ℝ] SymmetricSquare X)
    (J m : ℕ) (Cχ Cproj B₀ cG G₀ D₀ Bβ : ℝ) : ℝ :=
  |(‖Complex.ofRealCLM‖+‖Complex.I • Complex.ofRealCLM‖)*
    registeredDisplacementCost j J Cχ 1 (registeredFineAxisPrice j J cG G₀)*
    registeredFineCovectorPrice J D₀ Bβ*registeredFineNearPrice J m Cproj B₀|

/-- Use the same truncation m for the entire lifted identity. The m+1
factors of the projection difference pay the full depth even for the
initial Gaussian. The cubic factor cancels the inverse carrier width. -/
theorem registered_fine_near_sum (j : W ≃ₗ[ℝ] SymmetricSquare X)
    (F G : X → CriticalEmbedding.E (criticalDim n)) (scale : ℝ) (nz : scale ≠ 0)
    (same : F = scale • G)
    {dim ord J m : ℕ} {frame : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E (criticalDim n)}
    {str : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim}
    {Ω Z : Set X} {w d δ mesh : Pos} {μ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    {Cχ Cproj B₀ D₀ Bβ r h₀ η gain : ℝ} {u c : X} {proj : X → W →L[ℝ] W}
    (geo : PhysicalSourceRowGeometry j μ G frame str Ω Z w Δ ord cG G₀ R₀ R_B F₀ E₀)
    (inside : ball u (2*r) ⊆ Ω) (sample : ball u (2*r) ⊆ Z) (order : J+1 ≤ ord)
    (hc : 0 < cG) (hg : 0 ≤ G₀)
    (paid : ForcingJet (J+1) w (ball u (2*r)) (ball u (2*r)) proj Cproj)
    (hit : c ∈ ball u (2*r)) (fits : (d:ℝ) ≤ mesh) (within : (mesh:ℝ) ≤ r)
    (narrow : (d:ℝ) ≤ w) (small : (w:ℝ) ≤ 1) (fine : r ≤ B₀*(w:ℝ)*h₀^gain)
    (sq : (δ:ℝ) = (d:ℝ)^2) (hp : 0 < h₀)
    (v : W) (β : Fin 2 → StrongDual ℝ X) (right : ‖β‖ ≤ Bβ)
    (carrier : X → ℂ) (phase : ForcingJet (J+1) δ (ball u (2*r)) (ball u (2*r)) carrier D₀)
    (χ : ℕ → X → ℝ) (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X))
    (grade : ℕ → ℕ) (solution : Fin (m+1) → ℝ) (vals : ℕ → ℝ)
    (rank : ∀ p : Fin (m+1), J ≤ grade p.val)
    (cut : ∀ p, ForcingJet (grade p+1) mesh (ball u (2*r)) (ball u (2*r)) (χ p) Cχ)
    (cost : ∀ p : Fin (m+1), ∀ k ≤ grade p.val, RegisteredProfileCosts (grade p.val) k
      (A p.val) (B p.val) (a p.val) (b p.val) (solution p*h₀^(-η)*((d:ℝ)^3*vals p.val))) :
    let U := ball u (2*r)
    let drift := fun x => -proj x ((⇑(proj x-proj c))^[m+1] v)
    let cov := fun i => ordinaryReturnCovectors c d β carrier (A i) (B i) (a i) (b i)
    let hom := fun x i t => (homogeneousStress j F (fun y => χ i y • (cov i y).1) x t : ℂ) +
      Complex.I * (homogeneousStress j F (fun y => χ i y • (cov i y).2) x t : ℂ)
    let K := registeredFineNearUnit j J m Cχ Cproj B₀ cG G₀ D₀ Bβ
    ForcingJet J δ U U (fun x => ∑ i ∈ Finset.range (m+1), hom x i (drift x))
      (K*‖v‖*(h₀^gain)^(m+1)*(d:ℝ)^2*∑ p : Fin (m+1), solution p*h₀^(-η)*vals p.val) := by
  intro U drift cov hom K
  let P := registeredFineNearPrice J m Cproj B₀
  let gainPower := (h₀^gain)^(m+1)
  let T := P*‖v‖*gainPower
  let H := registeredFineAxisPrice j J cG G₀
  have op : IsOpen U := isOpen_ball
  have smallD := narrow.trans small
  have fit : (δ:ℝ) ≤ d := by
    rw [sq,pow_two]
    exact mul_le_of_le_one_right d.property.le smallD
  have sub := fit.trans fits
  have test : ForcingJet J δ U U drift T :=
    (registered_fine_near_drift paid hit (sub.trans within) (fit.trans narrow)
      small fine v m).2.2
  have connection := registered_fine_drift_connection j F G scale nz same geo op inside sample order
    w.2 (fit.trans narrow) hc hg drift test
  let D₁ := registeredDisplacementCost j J Cχ 1 H
  let E := ‖Complex.ofRealCLM‖+‖Complex.I • Complex.ofRealCLM‖
  let base := K*‖v‖*gainPower*(d:ℝ)^2
  let price := fun p : Fin (m+1) => solution p*h₀^(-η)*vals p.val
  have each (p : Fin (m+1)) : ForcingJet J δ U U (fun x => hom x p.val (drift x))
      (base*price p) := by
    have cut₀ : ForcingJet (J+1) δ U U (χ p.val) Cχ := by
      simpa only [max_eq_left ((div_le_one mesh.2).mpr sub),one_pow,one_mul] using
        (cut p.val).change_width (v:=δ) (Nat.succ_le_succ (rank p)) Subset.rfl Subset.rfl
    have bill := cost p 0 (Nat.zero_le _)
    have out := registered_fine_homogeneous_jet j F drift (χ p.val) c d β carrier
      (A p.val) (B p.val) (a p.val) (b p.val) (H:=fun i => H i*T)
      op Subset.rfl (rank p) fit smallD right test connection cut₀ phase bill
      (show (0:ℝ) < 1 from one_pos) (Or.inl rfl)
    have nn : 0 ≤ solution p*h₀^(-η)*((d:ℝ)^3*vals p.val) :=
      (apply_nonneg _ _).trans ((bill.2 0 (Nat.zero_le _)).2.1)
    apply out.increase
    rw [registered_fine_displacement_scale j J Cχ T H]
    have estimate := registered_fine_drift_cubic sq E D₁ P ‖v‖ gainPower
      (registeredFineCovectorPrice J D₀ Bβ) (solution p*h₀^(-η)) (vals p.val) (1^0)
      nn (norm_nonneg _) (pow_nonneg (Real.rpow_nonneg hp.le _) _) (by norm_num)
    simpa only [one_pow,inv_one,mul_one] using estimate
  have combined := ForcingJet.sum op Subset.rfl Finset.univ
    (fun (p : Fin (m+1)) x => hom x p.val (drift x)) (fun p => base*price p) (fun p _ => each p)
  rw [← Finset.mul_sum] at combined
  apply ForcingJet.congr op Subset.rfl combined
  intro x _
  let term := fun i => hom x i (drift x)
  try simp only [Finset.sum_apply]
  change (∑ i ∈ Finset.range (m+1), term i) = ∑ i : Fin (m+1), term i.val
  rw [Fin.sum_univ_eq_sum_range]

#print axioms registeredFineNearUnit
#print axioms registered_fine_near_sum

end RegisteredFineNearSum

section RegisteredFineFarSum
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 90000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

def registeredFineFarPrice (J m : ℕ) (Cproj Ccenter : ℝ) : ℝ :=
  (2:ℝ)^J*Cproj*((2:ℝ)^J*(Cproj+Ccenter))^(m+1)

def registeredFineFarUnit (j : W ≃ₗ[ℝ] SymmetricSquare X)
    (J m : ℕ) (Cχ Cproj Ccenter cG G₀ D₀ Bβ : ℝ) : ℝ :=
  |(‖Complex.ofRealCLM‖+‖Complex.I • Complex.ofRealCLM‖)*
    registeredDisplacementCost j J Cχ 1 (registeredFineAxisPrice j J cG G₀)*
    registeredFineCovectorPrice J D₀ Bβ*registeredFineFarPrice J m Cproj Ccenter|

private theorem registered_fine_unweight {f : X → ℂ} {U : Set X} {δ d : Pos}
    {c : X} {J p : ℕ} {A bill R : ℝ}
    (rp : 0 < R) (far : ∀ y : X, c+(d:ℝ) • y ∈ tsupport f → R ≤ ‖y‖)
    (sm : ContDiffOn ℝ ∞ f U) (nn : 0 ≤ A*bill)
    (bounds : ∀ l ≤ J, ∀ x ∈ U,
      ‖(d:ℝ)⁻¹ • (x-c)‖^p * ((δ:ℝ)^l * ‖iteratedFDeriv ℝ l f x‖) ≤ A*bill) :
    ForcingJet J δ U U f (A*(bill/R^p)) := by
  have cap : 0 ≤ A*(bill/R^p) := by
    rw [← mul_div_assoc]
    exact div_nonneg nn (pow_nonneg rp.le _)
  refine ⟨sm,sm.of_le (by simp),cap,?_⟩
  intro l hl x hx
  by_cases live : x ∈ tsupport f
  · let y := (d:ℝ)⁻¹ • (x-c)
    have eq : c+(d:ℝ) • y = x := by
      unfold y
      rw [smul_inv_smul₀ d.property.ne',add_comm,sub_add_cancel]
    have away : R ≤ ‖y‖ := far y (by rwa [eq])
    rw [← mul_div_assoc,le_div_iff₀ (pow_pos rp p),mul_comm _ (R^p)]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ rp.le away p)
      (mul_nonneg (pow_nonneg δ.property.le _) (norm_nonneg _))).trans (bounds l hl x hx)
  have gone : f =ᶠ[𝓝 x] (fun _ => (0:ℂ)) := notMem_tsupport_iff_eventuallyEq.mp live
  rw [(gone.iteratedFDeriv ℝ l).eq_of_nhds]
  cases l with
  | zero => simpa only [norm_iteratedFDeriv_zero,norm_zero,mul_zero] using cap
  | succ l =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l) (0:ℂ),Pi.zero_apply,norm_zero,mul_zero]
    exact cap

#print axioms registered_fine_unweight

/-- On the exterior support, visit i has the (m+1-i)*N moments
needed to recover every remaining gain of the homogeneous sum. -/
theorem registered_fine_far_sum (j : W ≃ₗ[ℝ] SymmetricSquare X)
    (F G : X → CriticalEmbedding.E (criticalDim n)) (scale : ℝ) (nz : scale ≠ 0)
    (same : F = scale • G)
    {dim ord J m N : ℕ} {frame : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E (criticalDim n)}
    {str : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim}
    {Ω Z : Set X} {w d δ mesh : Pos} {μ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    {Cχ Cproj Ccenter D₀ Bβ r h₀ η gain ρ τ : ℝ} {u c : X} {proj : X → W →L[ℝ] W}
    (geo : PhysicalSourceRowGeometry j μ G frame str Ω Z w Δ ord cG G₀ R₀ R_B F₀ E₀)
    (inside : ball u (2*r) ⊆ Ω) (sample : ball u (2*r) ⊆ Z) (order : J+1 ≤ ord)
    (hc : 0 < cG) (hg : 0 ≤ G₀)
    (paid : ForcingJet (J+1) w (ball u (2*r)) (ball u (2*r)) proj Cproj)
    (frozen : ‖proj c‖ ≤ Ccenter) (fits : (d:ℝ) ≤ mesh) (within : (mesh:ℝ) ≤ r)
    (narrow : (d:ℝ) ≤ w) (small : (w:ℝ) ≤ 1)
    (sq : (δ:ℝ) = (d:ℝ)^2) (hp : 0 < h₀) (ha : h₀ ≤ 1) (rp : 0 < ρ)
    (buy : gain ≤ (N:ℝ)*τ)
    (v : W) (β : Fin 2 → StrongDual ℝ X) (right : ‖β‖ ≤ Bβ)
    (carrier : X → ℂ) (phase : ForcingJet (J+1) δ (ball u (2*r)) (ball u (2*r)) carrier D₀)
    (χ : ℕ → X → ℝ) (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X))
    (outside : ∀ i : ℕ, ∀ y : X, c+(d:ℝ) • y ∈ tsupport (χ i) → ρ*h₀^(-τ) ≤ ‖y‖)
    (grade : ℕ → ℕ) (solution : Fin (m+1) → ℝ) (vals : ℕ → ℝ)
    (rank : ∀ p : Fin (m+1), J+(m+1-p.val)*N ≤ grade p.val)
    (cut : ∀ p, ForcingJet (grade p+1) mesh (ball u (2*r)) (ball u (2*r)) (χ p) Cχ)
    (cost : ∀ p : Fin (m+1), ∀ k ≤ grade p.val, RegisteredProfileCosts (grade p.val) k
      (A p.val) (B p.val) (a p.val) (b p.val) (solution p*h₀^(-η)*((d:ℝ)^3*vals p.val))) :
    let U := ball u (2*r)
    let drift := fun x => -proj x ((⇑(proj x-proj c))^[m+1] v)
    let cov := fun i => ordinaryReturnCovectors c d β carrier (A i) (B i) (a i) (b i)
    let hom := fun x i t => (homogeneousStress j F (fun y => χ i y • (cov i y).1) x t : ℂ) +
      Complex.I * (homogeneousStress j F (fun y => χ i y • (cov i y).2) x t : ℂ)
    let K := registeredFineFarUnit j J m Cχ Cproj Ccenter cG G₀ D₀ Bβ
    ForcingJet J δ U U (fun x => ∑ i ∈ Finset.range (m+1), hom x i (drift x))
      (K*‖v‖*(d:ℝ)^2*∑ p : Fin (m+1),
        (solution p*(ρ^((m+1-p.val)*N))⁻¹)*h₀^(-η)*vals p.val*(h₀^gain)^(m+1-p.val)) := by
  intro U drift cov hom K
  let P := registeredFineFarPrice J m Cproj Ccenter
  let T := P*‖v‖*1
  let H := registeredFineAxisPrice j J cG G₀
  let R := ρ*h₀^(-τ)
  have pos : 0 < R := mul_pos rp (Real.rpow_pos_of_pos hp _)
  have op : IsOpen U := isOpen_ball
  have smallD := narrow.trans small
  have fit : (δ:ℝ) ≤ d := by
    rw [sq,pow_two]
    exact mul_le_of_le_one_right d.property.le smallD
  have sub := fit.trans fits
  have full : ForcingJet J δ U U proj Cproj :=
    registeredSlotNarrow (fit.trans narrow) (registered_lower_jet paid)
  have constant : ForcingJet J δ U U (fun _ => proj c) Ccenter :=
    (ForcingJet.const _).increase frozen
  have test : ForcingJet J δ U U drift T := by
    have raw := registered_fine_projection_truncation op Subset.rfl proj c full
      (ForcingJet.sub op Subset.rfl full constant) v m
    apply raw.2.increase
    unfold T P registeredFineFarPrice
    exact le_of_eq (by ring)
  have connection := registered_fine_drift_connection j F G scale nz same geo op inside sample order
    w.2 (fit.trans narrow) hc hg drift test
  let D₁ := registeredDisplacementCost j J Cχ 1 H
  let E := ‖Complex.ofRealCLM‖+‖Complex.I • Complex.ofRealCLM‖
  let base := K*‖v‖*(d:ℝ)^2
  let price := fun p : Fin (m+1) =>
    (solution p*(ρ^((m+1-p.val)*N))⁻¹)*h₀^(-η)*vals p.val*(h₀^gain)^(m+1-p.val)
  have bn : 0 ≤ base := mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (sq_nonneg _)
  have each (p : Fin (m+1)) : ForcingJet J δ U U (fun x => hom x p.val (drift x))
      (base*price p) := by
    let l := m+1-p.val
    let q := l*N
    have below : J+q ≤ grade p.val := rank p
    have low : J ≤ grade p.val := (Nat.le_add_right _ _).trans below
    have cut₀ : ForcingJet (J+1) δ U U (χ p.val) Cχ := by
      simpa only [max_eq_left ((div_le_one mesh.2).mpr sub),one_pow,one_mul] using
        (cut p.val).change_width (v:=δ) (Nat.succ_le_succ low) Subset.rfl Subset.rfl
    have bill := cost p q ((Nat.le_add_left q J).trans below)
    obtain ⟨support,regular,nonneg,bounds⟩ := registered_fine_homogeneous_weighted
      j F drift (χ p.val) c d β carrier (A p.val) (B p.val) (a p.val) (b p.val)
      (H:=fun i => H i*T) op Subset.rfl low fit smallD right test connection cut₀ phase bill
    have out := registered_fine_unweight (J:=J) (δ:=δ) (p:=q) (c:=c) (d:=d)
      (f:=fun x => hom x p.val (drift x))
      (A:=E*(δ:ℝ)⁻¹*registeredDisplacementCost j J Cχ T (fun i => H i*T)*(d:ℝ)*
        registeredFineCovectorPrice J D₀ Bβ)
      (bill:=solution p*h₀^(-η)*((d:ℝ)^3*vals p.val))
      pos (fun y hy => outside p.val y (support hy)) regular nonneg bounds
    have nn : 0 ≤ solution p*h₀^(-η)*((d:ℝ)^3*vals p.val) :=
      (apply_nonneg _ _).trans ((bill.2 0 (Nat.zero_le _)).2.1)
    have ns : 0 ≤ solution p*h₀^(-η)*vals p.val := by
      apply le_of_mul_le_mul_left _ (pow_pos d.property 3)
      rw [mul_zero]
      exact nn.trans_eq (by ring)
    have absorb : (R^q)⁻¹ ≤ (ρ^q)⁻¹*(h₀^gain)^l := by
      apply le_of_mul_le_mul_right _ (pow_pos pos q)
      rw [inv_mul_cancel₀ (pow_pos pos q).ne']
      simpa only [pow_zero,Nat.sub_zero] using
        registered_fine_far_compensation hp ha rp N l 0 (Nat.zero_le l) buy
    apply out.increase
    rw [registered_fine_displacement_scale j J Cχ T H]
    have estimate := registered_fine_drift_cubic sq E D₁ P ‖v‖ 1
      (registeredFineCovectorPrice J D₀ Bβ) (solution p*h₀^(-η)) (vals p.val) (R^q)
      nn (norm_nonneg _) zero_le_one (pow_nonneg pos.le q)
    apply estimate.trans
    change K*‖v‖*1*(d:ℝ)^2*(solution p*h₀^(-η)*vals p.val*(R^q)⁻¹) ≤ base*price p
    rw [mul_one]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left absorb ns) bn).trans_eq ?_
    unfold price q l
    ring
  have combined := ForcingJet.sum op Subset.rfl Finset.univ
    (fun (p : Fin (m+1)) x => hom x p.val (drift x)) (fun p => base*price p) (fun p _ => each p)
  rw [← Finset.mul_sum] at combined
  apply ForcingJet.congr op Subset.rfl combined
  intro x _
  let term := fun i => hom x i (drift x)
  try simp only [Finset.sum_apply]
  change (∑ i ∈ Finset.range (m+1), term i) = ∑ i : Fin (m+1), term i.val
  rw [Fin.sum_univ_eq_sum_range]

#print axioms registeredFineFarPrice
#print axioms registeredFineFarUnit
#print axioms registered_fine_far_sum

end RegisteredFineFarSum

section RegisteredFineDriftSum
open GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open Installation.PolarGap Installation.NativeAccelerationJets
open Endpoint.InvoicePrimitives SliceCoordinates DirectedMasterFunding
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open scoped TensorProduct InnerProductSpace Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate LineDeriv
open Matrix Metric Filter GlobalEmbedding.Paper.SymmetricSquareNorms
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 90000000
set_option maxRecDepth 36000
set_option synthInstance.maxSize 4096

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The complete charge is determined before choosing a site, a cell
or a test tensor. The two alternatives are never charged together. -/
def registeredFineDriftCharge (j : W ≃ₗ[ℝ] SymmetricSquare X)
    (J m N : ℕ) (Cχ Cproj Ccenter B₀ cG G₀ D₀ Bβ ρ : ℝ)
    (solution : Fin (m+1) → ℝ) (p : Fin (m+1)) : ℝ :=
  let localPrice := registeredFineNearUnit j J m Cχ Cproj B₀ cG G₀ D₀ Bβ
  let remotePrice := registeredFineFarUnit j J m Cχ Cproj Ccenter cG G₀ D₀ Bβ
  max localPrice (remotePrice*(ρ^((m+1-p.val)*N))⁻¹)*solution p

theorem registered_fine_drift_charge_nonneg (j : W ≃ₗ[ℝ] SymmetricSquare X)
    (J m N : ℕ) (Cχ Cproj Ccenter B₀ cG G₀ D₀ Bβ ρ : ℝ)
    (solution : Fin (m+1) → ℝ) (nn : ∀ p, 0 ≤ solution p) (p : Fin (m+1)) :
    0 ≤ registeredFineDriftCharge j J m N Cχ Cproj Ccenter B₀ cG G₀ D₀ Bβ ρ solution p :=
  mul_nonneg ((show 0 ≤ registeredFineNearUnit j J m Cχ Cproj B₀ cG G₀ D₀ Bβ from abs_nonneg _).trans
    (le_max_left _ _)) (nn p)

#print axioms registeredFineDriftCharge
#print axioms registered_fine_drift_charge_nonneg

/-- Both branches give the same remaining exponent at index p. The
first branch can discard p of its m+1 projection factors because the
previous p transitions already paid for them. -/
theorem registered_fine_drift_sum (j : W ≃ₗ[ℝ] SymmetricSquare X)
    (F G : X → CriticalEmbedding.E (criticalDim n)) (scale : ℝ) (nz : scale ≠ 0)
    (same : F = scale • G)
    {dim ord J m N : ℕ} {frame : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E (criticalDim n)}
    {str : X → CriticalEmbedding.E dim →L[ℝ] CriticalEmbedding.E dim}
    {Ω Z : Set X} {w d δ mesh : Pos} {μ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ}
    {Cχ Cproj Ccenter B₀ D₀ Bβ r h₀ η gain ρ τ : ℝ} {u c : X} {proj : X → W →L[ℝ] W}
    (geo : PhysicalSourceRowGeometry j μ G frame str Ω Z w Δ ord cG G₀ R₀ R_B F₀ E₀)
    (inside : ball u (2*r) ⊆ Ω) (sample : ball u (2*r) ⊆ Z) (order : J+1 ≤ ord)
    (hc : 0 < cG) (hg : 0 ≤ G₀)
    (paid : ForcingJet (J+1) w (ball u (2*r)) (ball u (2*r)) proj Cproj)
    (frozen : ‖proj c‖ ≤ Ccenter) (fits : (d:ℝ) ≤ mesh) (within : (mesh:ℝ) ≤ r)
    (narrow : (d:ℝ) ≤ w) (small : (w:ℝ) ≤ 1) (fine : r ≤ B₀*(w:ℝ)*h₀^gain)
    (sq : (δ:ℝ) = (d:ℝ)^2) (hp : 0 < h₀) (ha : h₀ ≤ 1) (rp : 0 < ρ)
    (ng : 0 ≤ gain) (buy : gain ≤ (N:ℝ)*τ)
    (v : W) (β : Fin 2 → StrongDual ℝ X) (right : ‖β‖ ≤ Bβ)
    (carrier : X → ℂ) (phase : ForcingJet (J+1) δ (ball u (2*r)) (ball u (2*r)) carrier D₀)
    (χ : ℕ → X → ℝ) (A B : ℕ → SchwartzMap X ℂ) (a b : ℕ → SchwartzMap X (StrongDual ℝ X))
    (outside : c ∉ ball u (2*r) → ∀ i : ℕ, ∀ y : X, c+(d:ℝ) • y ∈ tsupport (χ i) → ρ*h₀^(-τ) ≤ ‖y‖)
    (grade : ℕ → ℕ) (solution : Fin (m+1) → ℝ) (vals : ℕ → ℝ)
    (rank : ∀ p : Fin (m+1), J+(m+1-p.val)*N ≤ grade p.val)
    (cut : ∀ p, ForcingJet (grade p+1) mesh (ball u (2*r)) (ball u (2*r)) (χ p) Cχ)
    (cost : ∀ p : Fin (m+1), ∀ k ≤ grade p.val, RegisteredProfileCosts (grade p.val) k
      (A p.val) (B p.val) (a p.val) (b p.val) (solution p*h₀^(-η)*((d:ℝ)^3*vals p.val))) :
    let U := ball u (2*r)
    let drift := fun x => -proj x ((⇑(proj x-proj c))^[m+1] v)
    let cov := fun i => ordinaryReturnCovectors c d β carrier (A i) (B i) (a i) (b i)
    let hom := fun x i t => (homogeneousStress j F (fun y => χ i y • (cov i y).1) x t : ℂ) +
      Complex.I * (homogeneousStress j F (fun y => χ i y • (cov i y).2) x t : ℂ)
    let charge := registeredFineDriftCharge j J m N Cχ Cproj Ccenter B₀ cG G₀ D₀ Bβ ρ solution
    let far := ∑ p : Fin (m+1), charge p*h₀^(-η)*vals p.val*(h₀^gain)^(m+1-p.val)
    ForcingJet J δ U U (fun x => ∑ i ∈ Finset.range (m+1), hom x i (drift x))
      ((d:ℝ)^2*‖v‖*far) := by
  intro U drift cov hom charge far
  let K := registeredFineNearUnit j J m Cχ Cproj B₀ cG G₀ D₀ Bβ
  let H := registeredFineFarUnit j J m Cχ Cproj Ccenter cG G₀ D₀ Bβ
  let price := fun p : Fin (m+1) => (ρ^((m+1-p.val)*N))⁻¹
  let term := fun p : Fin (m+1) => solution p*h₀^(-η)*vals p.val
  have nt (p : Fin (m+1)) : 0 ≤ term p := by
    have nn : 0 ≤ solution p*h₀^(-η)*((d:ℝ)^3*vals p.val) :=
      (apply_nonneg _ _).trans (((cost p 0 (Nat.zero_le _)).2 0 (Nat.zero_le _)).2.1)
    apply le_of_mul_le_mul_left _ (pow_pos d.property 3)
    rw [mul_zero]
    exact nn.trans_eq (by unfold term; ring)
  have np : 0 ≤ h₀^gain := Real.rpow_nonneg hp.le _
  have base : 0 ≤ (d:ℝ)^2*‖v‖ := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  by_cases hit : c ∈ ball u (2*r)
  · have nearJet := registered_fine_near_sum j F G scale nz same geo inside sample order hc hg
      paid hit fits within narrow small fine sq hp v β right carrier phase χ A B a b grade
      solution vals (fun p => (Nat.le_add_right _ _).trans (rank p)) cut cost
    apply nearJet.increase
    unfold far
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    have big : 0 ≤ max K (H*price p) := (show 0 ≤ K from abs_nonneg _).trans (le_max_left _ _)
    have upper : (h₀^gain)^(m+1) ≤ (h₀^gain)^(m+1-p.val) :=
      pow_le_pow_of_le_one np (Real.rpow_le_one hp.le ha ng) (Nat.sub_le _ _)
    calc
      _ = (d:ℝ)^2*‖v‖*(K*term p*(h₀^gain)^(m+1)) := by unfold term K; ring
      _ ≤ (d:ℝ)^2*‖v‖*(max K (H*price p)*term p*(h₀^gain)^(m+1-p.val)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) (nt p))
          upper (pow_nonneg np _) (mul_nonneg big (nt p))) base
      _ = _ := by
        change _ = (d:ℝ)^2*‖v‖*(max K (H*price p)*solution p*h₀^(-η)*vals p.val*(h₀^gain)^(m+1-p.val))
        unfold term
        ring
  · have farJet := registered_fine_far_sum j F G scale nz same geo inside sample order hc hg
      paid frozen fits within narrow small sq hp ha rp buy v β right carrier phase χ A B a b
      (outside hit) grade solution vals rank cut cost
    apply farJet.increase
    unfold far
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    calc
      _ = (d:ℝ)^2*‖v‖*(H*price p*term p*(h₀^gain)^(m+1-p.val)) := by
        unfold term H price
        ring
      _ ≤ (d:ℝ)^2*‖v‖*(max K (H*price p)*term p*(h₀^gain)^(m+1-p.val)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (nt p)) (pow_nonneg np _)) base
      _ = _ := by
        change _ = (d:ℝ)^2*‖v‖*(max K (H*price p)*solution p*h₀^(-η)*vals p.val*(h₀^gain)^(m+1-p.val))
        unfold term
        ring

#print axioms registered_fine_drift_sum

end RegisteredFineDriftSum

end RegisteredFineShell
end ActualKeptPalette
end ActualTableFailure
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
