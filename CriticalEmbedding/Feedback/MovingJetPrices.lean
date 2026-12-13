import CriticalEmbedding.Feedback.MixedCenterPlacement

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Endpoint Reference Convergence Convergence.Smoothing Installation
open SignedPencils SignedPencils.P03 SignedPencils.P04
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open Correction.Phase1
universe u
variable {n q : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Key" => (ℕ ⊕ ℕ)
section RegisteredMixedCenterPlacement
open MeasureTheory Metric GaussianPrimary IsManifold CriticalEmbedding.NewBatch09
open scoped Classical MeasureTheory BigOperators
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {site : MixedPhysicalSite (ℕ⊕ℕ) L n M} {owner : M → L}
  {tensor : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S} {H : L → Type*} {r : ℝ}
  (Rᵣ : ∀ x : M, OriginalSpatialSiteRoom (h := h) (Hh := H (owner x)) site (owner x) tensor metric
    (nativeRadialLaws (fun _ k ↦ (volume : Measure (NativeMarkSource 96 k))))
    (nativeRadialBodies (fun _ k ↦ nativeSamplingUnitBall k)) r x)
  (Eᵣ : ReachedGaussianPartition Rᵣ)
section OriginalMixedMomentCost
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
section ChargedAngularMaterial
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1 Endpoint.PrimaryGaussianTransport
open PhysicalSiteSampling Matrix MvPolynomial
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
variable {Host : Type*} {law : Host → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : Host → ∀ k, Set (NativeMarkSource 96 k)}
  {F : M → CriticalEmbedding.E (criticalDim n)} {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  {N : NormalMeanChart S q F e σ} {y : CriticalEmbedding.E n}
  (P : MaterialHaarRoom law body N y)
local notation "stdX" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
section ChargedPositiveEstimate
open CriticalEmbedding.NewBatch09 GaussianPrimary IsManifold Filter
open scoped InnerProductSpace Classical BigOperators ENNReal
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {graph : KernelAtlasChart N.row (N.row y).ker y}
  (T : OrdinaryRecursionMaterial N graph Z) (basis : Basis (Fin n) ℝ (N.row y).ker)
  {rank : ℕ} {probe : Matrix (Fin rank) (Fin n) ℂ} {cols : Matrix (Fin n) (Fin rank) ℂ}
  (W : T.ImageWindow basis probe cols)
variable {τ : Type*} [Fintype τ] (tensorBasis : Basis τ ℝ S)
  (sub : graph.domain ⊆ N.domain)
  (balance : finrank ℝ S = finrank ℝ (CriticalEmbedding.E q) + n)
  (hG : ContDiffOn ℝ ∞ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) N.domain)
  (imm : ∀ x ∈ N.domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : (CriticalEmbedding.E n) → M)) x))

section ChargedMovingJets

open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths Endpoint.GaussianPrimary Metric Filter

private theorem charged_affine_jet {A V B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : V → B} (p : V) (L : A →L[ℝ] V)
    (x : A) (k : ℕ) (reg : ContDiffAt ℝ ∞ f (p+L x)) :
    iteratedFDeriv ℝ k (fun t => f (p+L t)) x =
      (iteratedFDeriv ℝ k f (p+L x)).compContinuousLinearMap (fun _ => L) := by
  let g := fun y => f (p+y)
  have sg : ContDiffAt ℝ ∞ g (L x) := reg.comp _ (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U,nearU,regU⟩ := sg.contDiffOn (m := (k : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O,sub,op,hit⟩ := _root_.mem_nhds_iff.mp nearU
  have eq := L.iteratedFDerivWithin_comp_right (regU.mono sub) op.uniqueDiffOn
    (op.preimage L.continuous).uniqueDiffOn hit (i:=k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen k (op.preimage L.continuous) hit,
    iteratedFDerivWithin_of_isOpen k op hit] at eq
  refine eq.trans ?_
  dsimp only [g]
  rw [iteratedFDeriv_comp_add_left]

theorem charged_affine_jet_le {A V B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {f : V → B} (p : V) (L : A →L[ℝ] V)
    (x : A) (k : ℕ) (reg : ContDiffAt ℝ ∞ f (p+L x)) :
    ‖iteratedFDeriv ℝ k (fun t => f (p+L t)) x‖ ≤ ‖iteratedFDeriv ℝ k f (p+L x)‖ * ‖L‖^k := by
  rw [charged_affine_jet p L x k reg]
  apply ((iteratedFDeriv ℝ k f (p+L x)).norm_compContinuousLinearMap_le (fun _ => L)).trans
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,le_refl]

private theorem charged_zero_taylor_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (base v : V) (h : ℝ) (J : ℕ) (reg : ContDiffAt ℝ ∞ f base) :
    frechetTaylor (fun t : ℝ => f (base+t • v)) J 0 h =
      frechetTaylor (iteratedFDeriv ℝ 0 f) J base (h • v) (0 : Fin 0 → V) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => V) ℝ 0
  have map : E (frechetTaylor (iteratedFDeriv ℝ 0 f) J base (h • v)) =
      frechetTaylor f J base (h • v) := by
    have reg₀ := reg.iteratedFDeriv_right (i:=0) (m:=∞) (by simp)
    change _ = frechetTaylor (E ∘ iteratedFDeriv ℝ 0 f) J base (h • v)
    unfold frechetTaylor
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul,E.iteratedFDeriv_comp_left reg₀ (by simp)]
    rfl
  refine Eq.trans ?_ map.symm
  unfold frechetTaylor
  apply Finset.sum_congr rfl
  intro k _
  have sf : ContDiffAt ℝ ∞ f (base+L 0) := by simpa using reg
  change ((k.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ k (fun t => f (base+L t)) 0 (fun _ => h) = _
  rw [charged_affine_jet base L 0 k sf,map_zero,add_zero] <;> rfl

section WidthExchange

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem charged_width_exchange (g : ℝ × V → ℝ) {O : Set (ℝ × V)}
    (op : IsOpen O) (sg : ContDiffOn ℝ ∞ g O) (j k : ℕ) (z : V) (h : ℝ) (hit : (0,z) ∈ O) :
    iteratedFDeriv ℝ j (fun a : ℝ => iteratedFDeriv ℝ k (fun x : V => g (a,x)) z) 0 (fun _ => h) =
      iteratedFDeriv ℝ k (fun x : V => iteratedFDeriv ℝ j (fun a : ℝ => g (a,x)) 0 (fun _ => h)) z := by
  let p₀ : ℝ × V := (0,z)
  let I := ContinuousLinearMap.inl ℝ ℝ V
  let J := ContinuousLinearMap.inr ℝ ℝ V
  let Q := fun (a : ℝ) (x : V) => g (a,x)
  let H := fun x : V => iteratedFDeriv ℝ j (fun a => Q a x) 0 (fun _ => h)
  have hMx := material_mixed_slices op g sg (p:=p₀) hit I J j k (fun _ => h)
  have inWX (a : ℝ) (b : V) : p₀ + I a + J b = (a,z+b) := by
    apply Prod.ext <;> simp [p₀,I,J]
  have inXW (b : V) (a : ℝ) : p₀ + J b + I a = (a,z+b) := by
    apply Prod.ext <;> simp [p₀,I,J]
  have lf : (fun a : ℝ => iteratedFDeriv ℝ k (fun b : V => g (p₀+I a+J b)) 0) =
      (fun a => iteratedFDeriv ℝ k (Q a) z) := by
    funext a
    simp only [inWX]
    exact (iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=Q a) k z 0).trans
      (congrArg (iteratedFDeriv ℝ k (Q a)) (add_zero z))
  have rf : (fun b : V => iteratedFDeriv ℝ j (fun a : ℝ => g (p₀+J b+I a)) 0 (fun _ => h)) =
      (fun b : V => H (z+b)) := by
    funext b
    simp only [inXW,H,Q]
  rw [lf,rf,iteratedFDeriv_comp_add_left (𝕜:=ℝ) (f:=H) k z 0,add_zero] at hMx
  exact hMx

private theorem charged_width_coefficient_regular (g : ℝ × V → ℝ) {O : Set (ℝ × V)}
    (op : IsOpen O) (sg : ContDiffOn ℝ ∞ g O) (j : ℕ) (z : V) (h : ℝ) (hit : (0,z) ∈ O) :
    ContDiffAt ℝ ∞ (fun x : V => iteratedFDeriv ℝ j (fun a : ℝ => g (a,x)) 0 (fun _ => h)) z := by
  let I := ContinuousLinearMap.inl ℝ ℝ V
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ × V) ℝ (fun _ => I h)
  have smooth := (sg.contDiffAt (op.mem_nhds hit)).iteratedFDeriv_right (i:=j) (m:=∞) (by simp)
  have reg : ContDiffAt ℝ ∞ (fun x => ev (iteratedFDeriv ℝ j g (0,x))) z :=
    ev.contDiff.contDiffAt.comp z (smooth.comp z (contDiffAt_const.prodMk contDiffAt_id))
  apply reg.congr_of_eventuallyEq
  have nearHit : ∀ᶠ x in 𝓝 z, ((0:ℝ),x) ∈ O :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (op.mem_nhds hit)
  filter_upwards [nearHit] with x hx
  have map (s : ℝ) : ((0:ℝ),x)+I s = (s,x) := by simp [I]
  have eq := charged_affine_jet (f:=g) (0,x) I 0 j
    (sg.contDiffAt (op.mem_nhds (by rw [map]; exact hx)))
  simp only [map] at eq
  exact DFunLike.congr_fun eq (fun _ => h)

private theorem charged_width_polynomial (g : ℝ × V → ℝ) {O : Set (ℝ × V)}
    (op : IsOpen O) (sg : ContDiffOn ℝ ∞ g O) (J k : ℕ) (z : V) (h : ℝ) (hit : (0,z) ∈ O) :
    let P := fun x : V => frechetTaylor (fun t : ℝ => g (t,x)) J 0 h
    ContDiffAt ℝ ∞ P z ∧ iteratedFDeriv ℝ k P z =
      frechetTaylor (fun t : ℝ => iteratedFDeriv ℝ k (fun x => g (t,x)) z) J 0 h := by
  intro P
  let term := fun (j : ℕ) (x : V) =>
    ((j.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ j (fun s : ℝ => g (s,x)) 0 (fun _ => h)
  have eq : P = ∑ j ∈ Finset.range (J+1),term j := by
    funext x
    simp only [P,frechetTaylor,term,Finset.sum_apply]
  let U := (fun x : V => ((0:ℝ),x)) ⁻¹' O
  have ou : IsOpen U := op.preimage (continuous_const.prodMk continuous_id)
  have reg (j : ℕ) : ContDiffOn ℝ ∞ (term j) U :=
    fun x hx => ((charged_width_coefficient_regular g op sg j x h hx).const_smul _).contDiffWithinAt
  constructor
  · have all : ContDiffOn ℝ ∞ (fun x => ∑ j ∈ Finset.range (J+1),term j x) U :=
      ContDiffOn.sum (s:=Finset.range (J+1)) fun j _ => reg j
    exact all.contDiffAt (ou.mem_nhds (show z ∈ U from hit))
  · rw [eq,iteratedFDeriv_sum_apply (fun j _ => ((reg j).contDiffAt
      (ou.mem_nhds (show z ∈ U from hit))).of_le (by simp))]
    unfold frechetTaylor
    apply Finset.sum_congr rfl
    intro j _
    unfold term
    rw [iteratedFDeriv_const_smul_apply'
      ((charged_width_coefficient_regular g op sg j z h hit).of_le (by simp)),
      ← charged_width_exchange g op sg j k z h hit]

private theorem charged_width_slice (g : ℝ × V → ℝ) {O : Set (ℝ × V)}
    (op : IsOpen O) (sg : ContDiffOn ℝ ∞ g O) (k j : ℕ) (z : V) (s : ℝ) (hit : (s,z) ∈ O) :
    let row := fun t : ℝ => iteratedFDeriv ℝ k (fun x => g (t,x)) z
    ContDiffAt ℝ ∞ row s ∧
      ‖iteratedFDeriv ℝ j row s‖ ≤ ‖iteratedFDeriv ℝ (k+j) g (s,z)‖ := by
  intro row
  let I := ContinuousLinearMap.inl ℝ ℝ V
  let L := ContinuousLinearMap.inr ℝ ℝ V
  let P : ((ℝ × V) [×k]→L[ℝ] ℝ) →L[ℝ] (V [×k]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L)
  let A := fun t : ℝ => iteratedFDeriv ℝ k g (t,z)
  have germ : row =ᶠ[𝓝 s] P ∘ A := by
    have localHit : ∀ᶠ t in 𝓝 s, (t,z) ∈ O :=
      (continuous_id.prodMk continuous_const).continuousAt.eventually (op.mem_nhds hit)
    filter_upwards [localHit] with t ht
    have trans (x : V) : (t,(0:V))+L x = (t,x) := by simp [L]
    have eq := charged_affine_jet (f:=g) (t,0) L z k
      (sg.contDiffAt (op.mem_nhds (by rw [trans]; exact ht)))
    simp only [trans] at eq
    exact eq
  have point := (sg.contDiffAt (op.mem_nhds hit)).iteratedFDeriv_right (m:=∞) (i:=k) (by simp)
  have reg : ContDiffAt ℝ ∞ A s := point.comp s (contDiffAt_id.prodMk contDiffAt_const)
  have nP : ‖P‖ ≤ 1 := by
    have nL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      simp [L,Prod.norm_def]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro jet
    apply (jet.norm_compContinuousLinearMap_le (fun _ : Fin k => L)).trans
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)
  have nI : ‖I‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro t
    simp [I,Prod.norm_def]
  refine ⟨(P.contDiff.contDiffAt.comp s reg).congr_of_eventuallyEq germ,?_⟩
  rw [(germ.iteratedFDeriv ℝ j).eq_of_nhds,P.iteratedFDeriv_comp_left reg (by simp)]
  apply (P.norm_compContinuousMultilinearMap_le _).trans
  apply (mul_le_of_le_one_left (norm_nonneg _) nP).trans
  have trans (t : ℝ) : ((0:ℝ),z)+I t = (t,z) := by simp [I]
  have bound := charged_affine_jet_le (f:=iteratedFDeriv ℝ k g) (0,z) I s j
    (by rw [trans]; exact point)
  simp only [trans,material_jet_tower_norm] at bound
  simpa only [Nat.add_comm j k] using
    bound.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nI))

private theorem charged_width_jet (g : ℝ × V → ℝ) {O : Set (ℝ × V)}
    (op : IsOpen O) (sg : ContDiffOn ℝ ∞ g O) (J k : ℕ) (z : V)
    (h C : ℝ) (hh : 0 ≤ h) (track : ∀ t ∈ Icc (0:ℝ) 1, (t*h,z) ∈ O)
    (top : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (k+(J+1)) g (t*h,z)‖ ≤ C) :
    let err := fun x : V => g (h,x) - frechetTaylor (fun t : ℝ => g (t,x)) J 0 h
    ContDiffAt ℝ ∞ err z ∧
      ‖iteratedFDeriv ℝ k err z‖ ≤ C*h^(J+1)/(J.factorial:ℝ) := by
  intro err
  have origin : (0,z) ∈ O := by simpa using track 0 (by simp)
  have finish : (h,z) ∈ O := by simpa using track 1 (by simp)
  have sh : ContDiffAt ℝ ∞ (fun x => g (h,x)) z :=
    (sg.contDiffAt (op.mem_nhds finish)).comp z (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨reg,eq⟩ := charged_width_polynomial g op sg J k z h origin
  refine ⟨sh.sub reg,?_⟩
  let row := fun t : ℝ => iteratedFDeriv ℝ k (fun x => g (t,x)) z
  have slice (t) (ht : t ∈ Icc (0:ℝ) 1) :=
    charged_width_slice g op sg k (J+1) z (t*h) (track t ht)
  have est := norm_sub_frechetTaylor_le_of_contDiffAt (n:=J) (u:=row) 0 h C
    (fun t ht => by rw [zero_add,smul_eq_mul]; exact (slice t ht).1.of_le (by simp))
    (fun t ht => by rw [zero_add,smul_eq_mul]; exact (slice t ht).2.trans (top t ht))
  unfold err
  rw [iteratedFDeriv_sub_apply (sh.of_le (by simp)) (reg.of_le (by simp)),eq]
  rw [zero_add,Real.norm_of_nonneg hh] at est
  exact est

end WidthExchange

private theorem charged_inner_chain {A V : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → ℝ) (g : A → V) (x : A) (k : ℕ) (C M₀ : ℝ)
    (sf : ContDiffAt ℝ ∞ f (g x)) (sg : ContDiff ℝ ∞ g)
    (outer : ∀ j ≤ k, ‖iteratedFDeriv ℝ j f (g x)‖ ≤ C)
    (inner : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j g x‖ ≤ M₀^j) :
    ‖iteratedFDeriv ℝ k (f ∘ g) x‖ ≤ (k.factorial:ℝ)*C*M₀^k := by
  obtain ⟨W,nh,reg⟩ := sf.contDiffOn (m:=(k:ℕ∞ω)) (by simp) (by simp)
  obtain ⟨O,inW,op,hit⟩ := mem_nhds_iff.mp nh
  let U := g ⁻¹' O
  have ou : IsOpen U := op.preimage sg.continuous
  have here : x ∈ U := hit
  have gu : ContDiffOn ℝ (k:ℕ∞ω) g U := sg.contDiffOn.of_le (by simp)
  have chain := norm_iteratedFDerivWithin_comp_le (reg.mono inW) gu (n:=k) le_rfl
    op.uniqueDiffOn ou.uniqueDiffOn (fun _ hy => hy) here (C:=C) («D»:=M₀)
    (fun i hi => by rw [iteratedFDerivWithin_of_isOpen i op hit]; exact outer i hi)
    (fun i hi hik => by rw [iteratedFDerivWithin_of_isOpen i ou here]; exact inner i hi hik)
  rw [iteratedFDerivWithin_of_isOpen k ou here] at chain
  exact chain

private def charged_unit_map {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (x : ℝ × V) :
    (ℝ × V) × V := ((x.1,x.1 • x.2),x.2)

private theorem charged_unit_price (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (N₀ : ℕ) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ (x : ℝ × V), ‖x‖ ≤ 1 → ∀ j, 1 ≤ j → j ≤ N₀ →
      ‖iteratedFDeriv ℝ j (charged_unit_map (V:=V)) x‖ ≤ M₀^j := by
  classical
  let g := charged_unit_map (V:=V)
  have sg : ContDiff ℝ ∞ g := by unfold g charged_unit_map; fun_prop
  choose C bound using fun j : Fin (N₀+1) =>
    (isCompact_closedBall (0:ℝ × V) 1).exists_bound_of_continuousOn
      (f:=iteratedFDeriv ℝ j.val g)
      ((sg.iteratedFDeriv_right (m:=∞) (i:=j.val) (by simp)).continuous.continuousOn)
  let M₀ := 1+∑ j, |C j|
  have hd : 1 ≤ M₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨M₀,hd,?_⟩
  intro x hx j pos high
  let i : Fin (N₀+1) := ⟨j,by omega⟩
  have inBall : x ∈ closedBall (0 : ℝ × V) 1 := by rwa [Metric.mem_closedBall,dist_zero_right]
  have one := Finset.single_le_sum (f:=fun v => |C v|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)
  have cost : C i ≤ M₀ := (le_abs_self _).trans (one.trans (le_add_of_nonneg_left zero_le_one))
  apply ((bound i x inBall).trans cost).trans
  simpa only [pow_one] using pow_le_pow_right₀ hd pos

private def charged_track {P : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : P) (z : V) (b : ℝ) (u : ℝ × V) : ((ℝ × P) × V) × V :=
  (((u.1,p),z+(u.1*b) • u.2),u.2)

private theorem charged_track_price {P : Type*} {V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : ((ℝ × P) × V) × V → ℝ) (p : P) (z w : V) (b t : ℝ)
    (hb : b ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (m k : ℕ) (hk : k ≤ m)
    (C M₀ : ℝ) (hC : 0 ≤ C)
    (unit : ∀ x : ℝ × V, ‖x‖ ≤ 1 → ∀ j, 1 ≤ j → j ≤ m →
      ‖iteratedFDeriv ℝ j charged_unit_map x‖ ≤ M₀^j)
    (reg : ContDiffAt ℝ ∞ f (charged_track p z b (t,w)))
    (paid : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f (charged_track p z b (t,w))‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (f ∘ charged_track p z b) (t,w)‖ ≤
      (k.factorial:ℝ) * (C * (1+‖w‖)^m) * M₀^k := by
  let R := 1+‖w‖
  have hr : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg _)
  have rp := zero_lt_one.trans_le hr
  let T := ContinuousLinearMap.fst ℝ ℝ V
  let sndMap := ContinuousLinearMap.snd ℝ ℝ V
  let A := T.prod (R⁻¹ • sndMap)
  let H := ContinuousLinearMap.fst ℝ (ℝ × V) V
  let K := ContinuousLinearMap.snd ℝ (ℝ × V) V
  let L := (((T.comp H).prod (0 : (ℝ × V) × V →L[ℝ] P)).prod ((R*b) • (sndMap.comp H))).prod (R • K)
  let a : ((ℝ × P) × V) × V := (((0,p),z),0)
  let g := charged_unit_map (V:=V) ∘ A
  let F₀ := fun u => f (a+L u)
  have nA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖(u.1,R⁻¹ • u.2)‖ ≤ 1*‖u‖
    rw [one_mul,Prod.norm_mk,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr rp.le)]
    have ip : R⁻¹ ≤ 1 := by rw [inv_eq_one_div]; exact (div_le_one rp).mpr hr
    exact max_le (le_max_left _ _) ((mul_le_of_le_one_left (norm_nonneg _) ip).trans (le_max_right _ _))
  have nL : ‖L‖ ≤ R := by
    apply ContinuousLinearMap.opNorm_le_bound _ rp.le
    rintro ⟨⟨s,y⟩,v⟩
    change ‖(((s,(0:P)),(R*b) • y),R • v)‖ ≤ R*‖((s,y),v)‖
    simp only [Prod.norm_mk,norm_zero,max_eq_left (norm_nonneg s),norm_smul,
      Real.norm_of_nonneg rp.le,Real.norm_of_nonneg (mul_nonneg rp.le hb.1)]
    apply max_le
    · apply max_le
      · exact ((le_max_left _ _).trans (le_max_left _ _)).trans
          (le_mul_of_one_le_left (by positivity) hr)
      · exact mul_le_mul (mul_le_of_le_one_right rp.le hb.2)
          ((le_max_right _ _).trans (le_max_left _ _)) (norm_nonneg _) rp.le
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) rp.le
  have move (u : ℝ × V) : a+L (g u) = charged_track p z b u := by
    change (((0+u.1,p+0),z+(R*b) • (u.1 • (R⁻¹ • u.2))),0+R • (R⁻¹ • u.2)) = _
    have scale : R*b*u.1*R⁻¹=u.1*b := by field_simp <;> ring
    rw [smul_smul,smul_smul,scale,smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
    simp only [charged_track,zero_add,add_zero]
  have inBall : ‖A (t,w)‖ ≤ 1 := by
    change ‖(t,R⁻¹ • w)‖ ≤ 1
    rw [Prod.norm_mk,Real.norm_of_nonneg ht.1,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr rp.le)]
    refine max_le ht.2 ?_
    exact (mul_le_mul_of_nonneg_left (show ‖w‖ ≤ R from le_add_of_nonneg_left zero_le_one)
      (inv_nonneg.mpr rp.le)).trans_eq (inv_mul_cancel₀ rp.ne')
  have mapReg : ContDiff ℝ ∞ (charged_unit_map (V:=V)) := by unfold charged_unit_map; fun_prop
  have sg := mapReg.comp A.contDiff
  have sa : ContDiffAt ℝ ∞ f (a+L (g (t,w))) := by rw [move]; exact reg
  have sf : ContDiffAt ℝ ∞ F₀ (g (t,w)) := sa.comp _ (contDiffAt_const.add L.contDiff.contDiffAt)
  have out (j) (hj : j ≤ k) : ‖iteratedFDeriv ℝ j F₀ (g (t,w))‖ ≤ C * R^m := by
    have estimate := charged_affine_jet_le a L (g (t,w)) j sa
    rw [move] at estimate
    exact estimate.trans (mul_le_mul (paid j (hj.trans hk))
      ((pow_le_pow_left₀ (norm_nonneg _) nL j).trans (pow_le_pow_right₀ hr (hj.trans hk)))
      (pow_nonneg (norm_nonneg _) j) hC)
  have inn (j) (hj : 1 ≤ j) (high : j ≤ k) : ‖iteratedFDeriv ℝ j g (t,w)‖ ≤ M₀^j := by
    unfold g
    rw [A.iteratedFDeriv_comp_right mapReg (t,w) (by simp)]
    apply ((iteratedFDeriv ℝ j charged_unit_map (A (t,w))).norm_compContinuousLinearMap_le _).trans
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nA)).trans
      (unit _ inBall j hj (high.trans hk))
  have same : f ∘ charged_track p z b = F₀ ∘ g := funext fun u => congrArg f (move u).symm
  rw [same]
  exact charged_inner_chain F₀ g (t,w) k (C*R^m) M₀ sf sg out inn

private theorem charged_track_taylor {P : Type*} {V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : ((ℝ × P) × V) × V → ℝ) (U K : Set ((ℝ × P) × V)) (op : IsOpen U) (inside : K ⊆ U)
    (smooth : ∀ u ∈ U, ∀ w, ContDiffAt ℝ ∞ f (u,w)) (N₀ J : ℕ)
    (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (price : ∀ u ∈ K, ∀ w, ∀ j ≤ N₀+(J+1), ‖iteratedFDeriv ℝ j f (u,w)‖ ≤ C*Real.exp (-c*‖w‖^2)) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (p : P) (z w : V) (b h : ℝ), b ∈ Icc (0:ℝ) 1 → h ∈ Icc (0:ℝ) 1 →
      (∀ t ∈ Icc (0:ℝ) 1, ((t*h,p),z+t • ((h*b) • w)) ∈ K) →
      let err := fun y : V => f (((h,p),z+(h*b) • y),y) -
        frechetTaylor (iteratedFDeriv ℝ 0 f) J ((((0,p),z) : (ℝ × P) × V),y)
          (h • (((1,0),b • y),0)) 0
      ContDiffAt ℝ ∞ err w ∧ ∀ k ≤ N₀,
        ‖iteratedFDeriv ℝ k err w‖ ≤ C₁ * h^(J+1) * Real.exp (-(c/2)*‖w‖^2) := by
  let m := N₀+(J+1)
  obtain ⟨M₀,one,unit⟩ := charged_unit_price V m
  have hm := zero_lt_one.trans_le one
  let B := (m.factorial:ℝ)*C*M₀^m
  let A := (m.factorial:ℝ)*Real.exp (1+1/(2*c))
  have bn : 0 ≤ B := by unfold B; positivity
  have an : 0 ≤ A := by unfold A; positivity
  refine ⟨B*A/(J.factorial:ℝ),by positivity,?_⟩
  intro p z w b h hb hh track err
  let g := f ∘ charged_track p z b
  let O := (Prod.fst ∘ charged_track p z b) ⁻¹' U
  have sr : ContDiff ℝ ∞ (charged_track p z b) := by unfold charged_track; fun_prop
  have oo : IsOpen O := op.preimage (continuous_fst.comp sr.continuous)
  have sf : ContDiffOn ℝ ∞ f (U ×ˢ univ) := fun u hu => (smooth u.1 hu.1 u.2).contDiffWithinAt
  have sg : ContDiffOn ℝ ∞ g O := sf.comp sr.contDiffOn (fun _ hx => ⟨hx,mem_univ _⟩)
  have hit (t) (ht : t ∈ Icc (0:ℝ) 1) : (charged_track p z b (t*h,w)).1 ∈ K := by
    change ((t*h,p),z+(t*h*b) • w) ∈ K
    simpa only [smul_smul,mul_assoc] using track t ht
  have origin : (((0:ℝ),p),z) ∈ U := inside (by simpa using track 0 (by simp))
  have same : err = (fun y : V => g (h,y) - frechetTaylor (fun t : ℝ => g (t,y)) J 0 h) := by
    funext y
    let base : ((ℝ × P) × V) × V := (((0,p),z),y)
    let v : ((ℝ × P) × V) × V := (((1,0),b • y),0)
    have path : (fun t : ℝ => g (t,y)) = (fun t : ℝ => f (base+t • v)) := by
      funext t
      apply congrArg f
      change (((t,p),z+(t*b) • y),y) = (((0+t•(1:ℝ),p+t•(0:P)),z+t•(b•y)),y+t•(0:V))
      simp [smul_smul]
    rw [path,charged_zero_taylor_line f base v h J (smooth _ origin y)] <;> rfl
  rw [same]
  have high (k) (hk : k ≤ N₀) (t) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ (k+(J+1)) g (t*h,w)‖ ≤ B*A*Real.exp (-(c/2)*‖w‖^2) := by
    have small : t*h ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg ht.1 hh.1,(mul_le_of_le_one_left hh.1 ht.2).trans hh.2⟩
    have km : k+(J+1) ≤ m := Nat.add_le_add_right hk _
    have est := charged_track_price f p z w b (t*h) hb small m _ km
      (C*Real.exp (-c*‖w‖^2)) M₀ (by positivity) unit
      (smooth _ (inside (hit t ht)) w) (price _ (hit t ht) w)
    have fac : ((k+(J+1)).factorial:ℝ) ≤ (m.factorial:ℝ) := by
      exact_mod_cast Nat.factorial_le km
    have absb : (1+‖w‖)^m * Real.exp (-c*‖w‖^2) ≤ A*Real.exp (-(c/2)*‖w‖^2) :=
      absorb_gaussian_power m hc ‖w‖ (norm_nonneg _)
    apply est.trans
    calc
      _ ≤ (m.factorial:ℝ)*((C*Real.exp (-c*‖w‖^2))*(1+‖w‖)^m)*M₀^m :=
        mul_le_mul (mul_le_mul_of_nonneg_right fac (by positivity)) (pow_le_pow_right₀ one km)
          (by positivity) (by positivity)
      _ = B*((1+‖w‖)^m*Real.exp (-c*‖w‖^2)) := by unfold B; ring
      _ ≤ B*(A*Real.exp (-(c/2)*‖w‖^2)) := mul_le_mul_of_nonneg_left absb bn
      _ = _ := by ring
  have priced (k) (hk : k ≤ N₀) := charged_width_jet g oo sg J k w h _
    hh.1 (fun t ht => inside (hit t ht)) (high k hk)
  refine ⟨(priced 0 (Nat.zero_le _)).1,?_⟩
  intro k hk
  exact (priced k hk).2.trans_eq (by ring)

end ChargedMovingJets

section ChargedMarkedPrice
local notation "Vᵣ" => CriticalEmbedding.E n
local notation "Aᵣ" => Fin (criticalDim n)
local notation "Nᵣ" => CriticalEmbedding.E q
local notation "Yᵣ" => CriticalEmbedding.E (criticalDim n)
local notation "Matᵣ" => Matrix (Fin n) (Fin n) ℂ
local notation "Colᵣ" => Fin n → MvPolynomial (Fin n) ℂ

private theorem charged_marked_receiver_jets {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {τ : Type*} [Fintype τ]
    (basis : Basis τ ℝ S) (j : S ≃ₗ[ℝ] SymmetricSquare Vᵣ)
    (μ α : ℝ) (G : Vᵣ → Yᵣ) (frame : Vᵣ → Nᵣ →L[ℝ] Yᵣ) (strength : Vᵣ → Nᵣ →L[ℝ] Nᵣ)
    (H : P → Matᵣ) (ξ : P → StrongDual ℝ Vᵣ) (fs : List (P → Colᵣ)) (b weight : P → ℝ)
    (m J «D» : ℕ) (Ω : Set P) (O : Set Vᵣ) (opΩ : IsOpen Ω) (op : IsOpen O)
    (K : Set P) (L : Set Vᵣ) (ck : IsCompact K) (cl : IsCompact L) (ko : K⊆Ω) (lo : L⊆O)
    (phys : PhysicalShapeRowSource μ α G frame strength O) (imm : ∀ x∈O,Function.Injective (fderiv ℝ G x))
    (hf : ContDiffOn ℝ ∞ frame O) (ht : ContDiffOn ℝ ∞ strength O)
    (normal : ∀ x∈O,∀ v : Nᵣ,frame x (strength x v)∈(LinearMap.range (fderiv ℝ G x).toLinearMap)ᗮ)
    (sH : ∀ a l,ContDiffOn ℝ ∞ (fun p => H p a l) Ω) (sξ : ContDiffOn ℝ ∞ ξ Ω)
    (symm : ∀ p∈Ω,(H p).transpose=H p) (positive : ∀ p∈Ω,(phaseImaginaryWeight (H p)).PosDef)
    (sb : ContDiffOn ℝ ∞ b Ω) (sw : ContDiffOn ℝ ∞ weight Ω)
    (sf : ∀ f∈fs,SmoothColumnOn Ω f) (i l : Fin n) :
    let E₁ := ratioReceiverEnergy basis j μ G frame strength H ξ fs b weight «D» i l
    ∃ c>0,∃ C≥0,∀ p∈K,∀ z w : Vᵣ,∀ h∈Icc (0:ℝ) 1,b p∈Icc (0:ℝ) 1 →
      (∀ t∈Icc (0:ℝ) 1,z+t • ((h*b p) • w)∈L) →
      let err := fun y : Vᵣ => E₁ (((h,p),z+(h*b p) • y),y) -
        frechetTaylor (iteratedFDeriv ℝ 0 E₁) J ((((0,p),z) : (ℝ × P) × Vᵣ),y)
          (h • (((1,0),b p • y),0)) 0
      ContDiffAt ℝ ∞ err w ∧ ∀ k ≤ m, ‖iteratedFDeriv ℝ k err w‖ ≤
        C*h^(J+1)*Real.exp (-c*‖w‖^2) := by
  intro E₁
  let U := ((univ : Set ℝ) ×ˢ Ω) ×ˢ O
  let K₀ := (Icc (0:ℝ) 1 ×ˢ K) ×ˢ L
  have cc : IsCompact K₀ := (isCompact_Icc.prod ck).prod cl
  have subK : K₀⊆U := fun p hp => ⟨⟨mem_univ _,ko hp.1.2⟩,lo hp.2⟩
  have opU : IsOpen U := (isOpen_univ.prod opΩ).prod op
  let mark : ((ℝ × P) × Vᵣ) →L[ℝ] P :=
    (ContinuousLinearMap.snd ℝ ℝ P).comp (ContinuousLinearMap.fst ℝ (ℝ × P) Vᵣ)
  let time : ((ℝ × P) × Vᵣ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ P).comp (ContinuousLinearMap.fst ℝ (ℝ × P) Vᵣ)
  let view := mark.prod (ContinuousLinearMap.snd ℝ (ℝ × P) Vᵣ)
  have markIn : MapsTo mark U Ω := fun _ h => h.1.2
  have viewIn : MapsTo view U (Ω ×ˢ O) := fun _ h => ⟨h.1.2,h.2⟩
  let grade := fun u : Fin fs.length × Fin 3 => positiveGrade fs u.1
  let shift := fun u : Fin fs.length × Fin 3 => u.2.val
  let rows := fun (u : Fin fs.length × Fin 3) (a : Aᵣ) (p : (ℝ × P) × Vᵣ) =>
    markedReceiverRow basis j μ G frame strength H ξ (fs.get u.1) «D» a u.2 (view p)
  have rs (u a) : SmoothCoefficientsOn U (rows u a) := by
    have reg := markedReceiverRow_regular basis j μ α G frame strength H ξ (fs.get u.1) «D» Ω O op
      phys imm hf ht normal sH symm positive sξ (sf _ (List.get_mem _ _)) a u.2
    exact fun e => (reg e).comp view.contDiff.contDiffOn viewIn
  have mp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : P → V} (h : ContDiffOn ℝ ∞ f Ω) :
      ContDiffOn ℝ ∞ (fun p : (ℝ × P) × Vᵣ => f (mark p)) U := h.comp mark.contDiff.contDiffOn markIn
  have packet (B : Set ((ℝ × P) × Vᵣ)) (cb : IsCompact B) (subB : B ⊆ U) :
      ∃ c>0,∃ C>0,∀ p∈B,∀ w,ContDiffAt ℝ ∞ E₁ (p,w) ∧ ∀ k≤m+(J+1),
        ‖iteratedFDeriv ℝ k E₁ (p,w)‖≤C*Real.exp (-c*‖w‖^2) :=
    exists_compact_receiver_energy_jets (m+(J+1)) (n*(«D»+1)) U B opU cb subB grade shift
      (fun p => time p*b (mark p)) time
      (fun p => weight (mark p)) (fun p => H (mark p)) (fun p => ξ (mark p)) rows receiverLift i l
      (time.contDiff.contDiffOn.mul (mp sb)) time.contDiff.contDiffOn (mp sw) (fun a d => mp (sH a d)) (mp sξ)
      (fun p hp => symm _ (markIn (subB hp))) (fun p hp => positive _ (markIn (subB hp))) rs
      (fun _ _ _ _ => rebasePolynomial_degree ..)
  have smooth (u) (hu : u ∈ U) (w) : ContDiffAt ℝ ∞ E₁ (u,w) := by
    obtain ⟨_,_,_,_,paid⟩ := packet {u} isCompact_singleton (singleton_subset_iff.mpr hu)
    exact (paid u (mem_singleton _) w).1
  obtain ⟨c,hc,C,hC,paid⟩ := packet K₀ cc subK
  obtain ⟨C₁,hC₁,price⟩ := charged_track_taylor E₁ U K₀ opU subK smooth m J c C hc hC
    (fun u hu w => (paid u hu w).2)
  refine ⟨c/2,by positivity,C₁,hC₁,?_⟩
  intro p hp z w h hh hb track
  exact price p z w (b p) h hb hh (fun t ht =>
    ⟨⟨⟨mul_nonneg ht.1 hh.1,(mul_le_of_le_one_left hh.1 ht.2).trans hh.2⟩,hp⟩,track t ht⟩)

end ChargedMarkedPrice

include sub balance hG imm in
/-- Offset derivatives of one scalar error. All orders use the same
history and the same Taylor polynomial, including when m exceeds J. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_positive_history_jets
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (L₀ : Set X) (cl : IsCompact L₀) (li : L₀ ⊆ N.domain)
    (ε : ℝ) (positive : 0 < ε) (s m J : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let e₁ := EuclideanSpace.basisFun (Fin n) ℝ
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ p ∈ K, ∀ hp : p ∈ T.domain,
      Endpoint.SpectralSeparated (T.originalRate p) ε →
      ∀ b ∈ Ioc (0:ℝ) 1, ∀ h ∈ Ioc (0:ℝ) 1, ∀ Q : Set X, IsOpen Q →
      let z := T.center p
      let d := h*b
      let err := fun w : X => chargedPositiveGram T basis probe cols s p hp d
          (z+d • w) (e₁ a) (e₁ l) -
        frechetTaylor (iteratedFDeriv ℝ 0 E₁) J ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w)
          (h • (((1,0),b • w),0)) 0
      (∀ w ∈ Q, ∀ t ∈ Icc (0:ℝ) 1, z + t • (d • w) ∈ L₀) →
      ContDiffOn ℝ ∞ err Q ∧ ∀ k ≤ m, ∀ w ∈ Q,
        ‖iteratedFDeriv ℝ k err w‖ ≤ C * h^(J+1) * Real.exp (-c * ‖w‖^2) := by
  intro E₁ e₁
  obtain ⟨O,α,op,lo,ond,phys⟩ := charged_shape_source N hG L₀ cl li
  obtain ⟨H,U,ch,ou,hu,uw,selected,avoid⟩ := charged_divisor_price_window T basis W sub K ck ki ε positive s
  let Ω := U ×ˢ (univ : Set ℝ)
  let B := H ×ˢ Icc (0:ℝ) 1
  let G := F ∘ (e.symm : X → M)
  let str := fun _ : X => ContinuousLinearMap.id ℝ (CriticalEmbedding.E q)
  let A := fun p : Z × ℝ => T.hessian p.1
  let ξ := fun p : Z × ℝ => T.frequency p.1
  let fs := T.bufferedRows basis probe cols s
  have bo : B ⊆ Ω := fun _ hp => ⟨hu hp.1,mem_univ _⟩
  have ud : U ⊆ T.domain := uw.trans W.inside
  have od : MapsTo Prod.fst Ω T.domain := fun _ hp => ud hp.1
  have sh (i j) : ContDiffOn ℝ ∞ (fun p => A p i j) Ω :=
    (T.hessian_smooth i j).comp contDiffOn_fst od
  have reg : ContDiffOn ℝ ∞ ξ Ω := T.frequency_smooth.comp contDiffOn_fst od
  have sym (p : Z × ℝ) (hp : p ∈ Ω) : (A p).transpose = A p := (T.sample _ (od hp)).2.2.1
  have pos (p : Z × ℝ) (hp : p ∈ Ω) : (phaseImaginaryWeight (A p)).PosDef :=
    (T.sample _ (od hp)).2.2.2.2.1
  have sf := T.bufferedRows_smooth basis probe cols sub hG imm U W.observers ou W.openObservers
    ud (fun _ hp => W.centers (uw hp)) (fun p hp => W.rays p (uw hp))
    (fun p hp => W.det p (uw hp)) s avoid
  have inj := fun x (hx : x ∈ O) => imm x (ond hx)
  have norm := fun x (hx : x ∈ O) => N.normal x (ond hx)
  obtain ⟨c,hc,C,hC,price⟩ := charged_marked_receiver_jets tensorBasis N.stress σ α G N.frame str
    A ξ fs Prod.snd (fun _ => 1) m J (3*s) Ω O (ou.prod isOpen_univ) op B L₀
    (ch.prod isCompact_Icc) cl bo lo phys inj (N.frameSmooth.mono ond) contDiffOn_const
    norm sh reg sym pos contDiffOn_snd contDiffOn_const sf a l
  refine ⟨c,hc,C,hC,?_⟩
  intro p hk hp sep b hb h hh Q oq z d err track
  have key := selected p hk sep
  have pk : (p,b) ∈ B := ⟨key,hb.1.le,hb.2⟩
  let raw := fun w : X => E₁ (((h,(p,b)),z+d • w),w) -
    frechetTaylor (iteratedFDeriv ℝ 0 E₁) J ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),w)
      (h • (((1,0),b • w),0)) 0
  have smooth (w) (hw : w ∈ Q) : ContDiffAt ℝ ∞ raw w ∧ ∀ k ≤ m,
      ‖iteratedFDeriv ℝ k raw w‖ ≤ C * h^(J+1) * Real.exp (-c * ‖w‖^2) :=
    price (p,b) pk z w h ⟨hh.1.le,hh.2⟩ ⟨hb.1.le,hb.2⟩ (track w hw)
  obtain ⟨_,_,_,_,receipt⟩ := Endpoint.charged_positive_history_taylor T basis W tensorBasis
    sub balance hG imm K ck ki L₀ cl li ε positive s 0 0 a l
  have same (w) (hw : w ∈ Q) : err =ᶠ[𝓝 w] raw := by
    filter_upwards [oq.mem_nhds hw] with x hx
    have eq := (receipt p hk hp sep b hb h hh x (track x hx)).1
    exact congrArg (fun r : ℝ => r - frechetTaylor (iteratedFDeriv ℝ 0 E₁) J
      ((((0,(p,b)),z) : (ℝ × (Z × ℝ)) × X),x) (h • (((1,0),b • x),0)) 0) eq.symm
  refine ⟨fun w hw => ((smooth w hw).1.congr_of_eventuallyEq (same w hw)).contDiffWithinAt,?_⟩
  intro k hk w hw
  rw [((same w hw).iteratedFDeriv ℝ k).eq_of_nhds]
  exact (smooth w hw).2 k hk

#print axioms CriticalEmbedding.Endpoint.charged_positive_history_jets

/-- Total variation of the input weight pays for the average. The error
may be measured with any law, including a restricted native angular law. -/
private theorem charged_mean_from_price {Θ : Type*} [MeasurableSpace Θ] (μ : Measure Θ)
    (β err : Θ → ℝ) (hβ : Integrable β μ) (fee : ℝ)
    (bound : ∀ᵐ θ ∂μ, ‖err θ‖ ≤ fee) :
    (∫⁻ θ, ENNReal.ofReal ‖β θ * err θ‖ ∂μ) ≤ (∫⁻ θ, ENNReal.ofReal (fee * ‖β θ‖) ∂μ) ∧
    ‖∫ θ, β θ * err θ ∂μ‖ ≤ fee * (∫ θ, ‖β θ‖ ∂μ) ∧
    (AEStronglyMeasurable err μ → Integrable (fun θ => β θ * err θ) μ) := by
  have dom : ∀ᵐ θ ∂μ, ‖β θ * err θ‖ ≤ fee * ‖β θ‖ := by
    filter_upwards [bound] with θ hθ
    rw [norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
  have paid := hβ.norm.const_mul fee
  refine ⟨lintegral_mono_ae (dom.mono (fun _ h => ENNReal.ofReal_le_ofReal h)),?_,
    fun hm => paid.mono' (hβ.aestronglyMeasurable.mul hm) dom⟩
  simpa only [integral_const_mul] using norm_integral_le_of_norm_le paid dom

include sub balance hG imm in
/-- A common physical width for a signed mixture of actual marks. Each
mark keeps its own center, normalized history and buffer. The price only
uses the lower bound for the buffers and the weight's integrated mass.
The upper integral estimate is valid even before proving measurability. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_positive_history_mean
    (K : Set Z) (ck : IsCompact K) (ki : K ⊆ W.parameters)
    (L₀ : Set X) (cl : IsCompact L₀) (li : L₀ ⊆ N.domain)
    (ε : ℝ) (positive : 0 < ε) (s J : ℕ) (a l : Fin n) :
    let E₁ := chargedReceiver tensorBasis T basis probe cols s a l
    let e₁ := EuclideanSpace.basisFun (Fin n) ℝ
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ (Θ : Type*) [MeasurableSpace Θ] (μ : Measure Θ) (β : Θ → ℝ), Integrable β μ →
    ∀ (key : Θ → T.domain) (b : Θ → ℝ) (r : ℝ), 0 < r →
      (∀ᵐ θ ∂μ, (key θ).val ∈ K ∧ Endpoint.SpectralSeparated (T.originalRate (key θ).val) ε ∧
        b θ ∈ Icc r 1) →
      ∀ d ∈ Ioc (0:ℝ) r, ∀ w : X,
      (∀ᵐ θ ∂μ, ∀ t ∈ Icc (0:ℝ) 1, T.center (key θ).val + t • (d • w) ∈ L₀) →
      let err := fun θ =>
        let p := (key θ).val
        let z := T.center p
        chargedPositiveGram T basis probe cols s p (key θ).property d (z + d • w) (e₁ a) (e₁ l) -
          frechetTaylor (iteratedFDeriv ℝ 0 E₁) J ((((0,(p,b θ)),z) : (ℝ × (Z × ℝ)) × X),w)
            ((d/b θ) • (((1,0),b θ • w),0)) 0
      let fee := C * (d/r)^(J+1) * Real.exp (-c * ‖w‖^2)
      (∫⁻ θ, ENNReal.ofReal ‖β θ * err θ‖ ∂μ) ≤ (∫⁻ θ, ENNReal.ofReal (fee * ‖β θ‖) ∂μ) ∧
      ‖∫ θ, β θ * err θ ∂μ‖ ≤ fee * (∫ θ, ‖β θ‖ ∂μ) ∧
      (AEStronglyMeasurable err μ → Integrable (fun θ => β θ * err θ) μ) := by
  intro E₁ e₁
  obtain ⟨c,hc,C,hC,price⟩ := Endpoint.charged_positive_history_taylor T basis W tensorBasis
    sub balance hG imm K ck ki L₀ cl li ε positive s 0 J a l
  refine ⟨c,hc,C,hC,?_⟩
  intro Θ _ μ β hβ key b r hr marks d hd w track err fee
  apply charged_mean_from_price μ β err hβ fee
  filter_upwards [marks,track] with θ good path
  let p := (key θ).val
  have bp : 0 < b θ := hr.trans_le good.2.2.1
  have quot : d/b θ ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hd.1 bp,(div_le_one bp).mpr (hd.2.trans good.2.2.1)⟩
  have eq : d/b θ*b θ = d := div_mul_cancel₀ d bp.ne'
  obtain ⟨read,paid⟩ := price p good.1 (key θ).property good.2.1 (b θ) ⟨bp,good.2.2.2⟩
    (d/b θ) quot w (fun t ht => by simpa only [eq] using path t ht)
  have est := charged_receiver_zero E₁ J _ _ _ (paid 0 le_rfl)
  rw [read,eq] at est
  have ratio : d/b θ ≤ d/r := div_le_div_of_nonneg_left hd.1.le hr good.2.2.1
  exact est.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ quot.1.le ratio _) hC) (Real.exp_pos _).le)

#print axioms CriticalEmbedding.Endpoint.charged_positive_history_mean

end ChargedPositiveEstimate

section ChargedMaskedPositiveEstimate

open GaussianPrimary
open scoped InnerProductSpace

private theorem charged_masked_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R I : X → V) (mask : X → ℝ) (x u v : X)
    (dr : DifferentiableAt ℝ R x) (di : DifferentiableAt ℝ I x)
    (dm : DifferentiableAt ℝ mask x) :
    let A := mask x
    let dA := fderiv ℝ mask x
    let mixed := fun t => inner ℝ (R x) (fderiv ℝ R x t) + inner ℝ (I x) (fderiv ℝ I x t)
    let mass := inner ℝ (R x) (R x) + inner ℝ (I x) (I x)
    let gram := fun r i : X → V => (1/2:ℝ) * (inner ℝ (fderiv ℝ r x u) (fderiv ℝ r x v) +
      inner ℝ (fderiv ℝ i x u) (fderiv ℝ i x v))
    gram (fun z => mask z • R z) (fun z => mask z • I z) =
      A^2 * gram R I + (1/2:ℝ) *
        (A * (dA u * mixed v + dA v * mixed u) + dA u * dA v * mass) := by
  dsimp only
  rw [fderiv_fun_smul dm dr,fderiv_fun_smul dm di]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm (fderiv ℝ R x u) (R x),real_inner_comm (fderiv ℝ I x u) (I x)]
  ring

private theorem charged_masked_error_read (A d core p₃ p₄ model fee : ℝ)
    (bound : ‖core - model‖ ≤ fee) :
    ‖(A^2 * core + d^3 * p₃ + d^4 * p₄) - (A^2 * model + d^3 * p₃ + d^4 * p₄)‖ ≤ A^2 * fee := by
  rw [show (A^2 * core + d^3 * p₃ + d^4 * p₄) - (A^2 * model + d^3 * p₃ + d^4 * p₄) =
      A^2 * (core - model) by ring,norm_mul,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg A)]
  exact mul_le_mul_of_nonneg_left bound (sq_nonneg A)

/-- The true spatial kernel of a masked native pair at positive width.
The cubic and quartic terms use the actual shapes at this width. Keeping
both terms exact transfers any approximation of the unmasked Gram
with just the squared mask factor. -/
theorem _root_.CriticalEmbedding.Endpoint.charged_masked_native_estimate
    {«ι» : Type*} [Fintype «ι»] {site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M}
    (B : FixedGaussianMaterial site) (mask : X → ℝ) (sm : ContDiff ℝ ∞ mask) (w u v : X) :
    let d := (B.width:ℝ)
    let x := B.center + d • w
    let A := mask x
    let dA := fderiv ℝ mask x
    let a := B.realShape
    let b := B.imagShape
    let mixed := fun t => inner ℝ (a w) (envelopeRow a w t) + inner ℝ (b w) (envelopeRow b w t)
    let mass := inner ℝ (a w) (a w) + inner ℝ (b w) (b w)
    let p₃ := (1/2:ℝ) * envelope w^2 * A * (dA u * mixed v + dA v * mixed u)
    let p₄ := (1/2:ℝ) * envelope w^2 * (dA u * dA v) * mass
    let gram := fun C : FixedGaussianMaterial site =>
      (1/2:ℝ) * (inner ℝ (fderiv ℝ C.nativeReal x u) (fderiv ℝ C.nativeReal x v) +
        inner ℝ (fderiv ℝ C.nativeImag x u) (fderiv ℝ C.nativeImag x v))
    gram (B.masked mask sm) = spatialAmplitudeKernel B.frequency a b d w A dA u v ∧
    ∀ model fee : ℝ, ‖gram B - model‖ ≤ fee →
      ‖gram (B.masked mask sm) - (A^2 * model + d^3 * p₃ + d^4 * p₄)‖ ≤ A^2 * fee := by
  intro d x A dA a b mixed mass p₃ p₄ gram
  have da := B.smooth_shapes.1.differentiable (by simp) w
  have db := B.smooth_shapes.2.differentiable (by simp) w
  have gram₀ : gram B = GaussianPrimary.kernel B.frequency a b d w u v :=
    actual_hermitian B.frequency a b B.width.property.ne' B.center w u v da db
  obtain ⟨square,moment⟩ := gaussian_position_moments B.frequency a b B.width.property.ne' B.center w da db
  change inner ℝ (B.nativeReal x) (B.nativeReal x) + inner ℝ (B.nativeImag x) (B.nativeImag x) =
    d^4 * envelope w^2 * mass at square
  change ∀ t : X, inner ℝ (B.nativeReal x) (fderiv ℝ B.nativeReal x t) +
    inner ℝ (B.nativeImag x) (fderiv ℝ B.nativeImag x t) = d^3 * envelope w^2 * mixed t at moment
  have split : gram (B.masked mask sm) = A^2 * gram B + d^3 * p₃ + d^4 * p₄ := by
    have re : (B.masked mask sm).nativeReal = fun z => mask z • B.nativeReal z :=
      funext fun z => (B.masked_positions mask sm z).1
    have im : (B.masked mask sm).nativeImag = fun z => mask z • B.nativeImag z :=
      funext fun z => (B.masked_positions mask sm z).2
    have product := charged_masked_pair B.nativeReal B.nativeImag mask x u v
      (B.native_regular.1.differentiable (by simp) x) (B.native_regular.2.differentiable (by simp) x)
      (sm.differentiable (by simp) x)
    dsimp only at product
    rw [← re,← im,moment v,moment u,square] at product
    refine product.trans ?_
    dsimp only [A,dA,p₃,p₄,gram]
    ring
  refine ⟨?_,fun model fee bound => ?_⟩
  · rw [split,gram₀] <;> rfl
  · rw [split]
    exact charged_masked_error_read A d (gram B) p₃ p₄ model fee bound

#print axioms CriticalEmbedding.Endpoint.charged_masked_native_estimate

end ChargedMaskedPositiveEstimate

end ChargedAngularMaterial
end OriginalMixedMomentCost
end RegisteredMixedCenterPlacement
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
