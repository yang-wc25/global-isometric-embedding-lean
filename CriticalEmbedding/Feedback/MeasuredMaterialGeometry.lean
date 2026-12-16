import CriticalEmbedding.Feedback.ChargedColumn
import CriticalEmbedding.Convergence.PhysicalNormalMeanJets
import CriticalEmbedding.Convergence.PhysicalCarrierGeometry

/-! Realize the complete material geometry on a normal chart,
using its measured shape and metric right inverse. -/

noncomputable section
noncomputable section
open Set Function Metric Filter IsManifold MeasureTheory Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal Classical
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09

variable {n : ℕ}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ, E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

local notation "IM" => 𝓘(ℝ,X)


open Endpoint.PrimaryGaussianTransport GlobalEmbedding.Continuation CriticalEmbedding.NewBatch08
open GlobalEmbedding.Upgrade Endpoint.GaussianPrimary
open CriticalEmbedding.ThirdBatch07.TerminalMixedGram Installation.PolarGap Installation.NativeAccelerationJets


private abbrev drawMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] drawMapNorm drawMapSeminorm drawMapSpace

private abbrev drawMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev drawMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := drawMapNorm A B
  infer_instance

attribute [local instance 2300] drawMapOpNorm drawMapTopology

private abbrev drawDualSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (StrongDual ℝ V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := ℝ)

attribute [local instance 2400] drawDualSeminorm

private abbrev drawFormNorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

private abbrev drawFormSeminorm (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    SeminormedAddCommGroup (ChartForm V) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormNorm drawFormSeminorm

private abbrev drawFormSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    NormedSpace ℝ (ChartForm V) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := V) (F := StrongDual ℝ V)

attribute [local instance 2400] drawFormSpace


variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {k : ℕ} {F : M → E (criticalDim n)} {ob : OpenPartialHomeomorph M (E n)} {σ : ℝ}
set_option maxHeartbeats 2100000



local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)

def physicalNormalColumnRead {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [FiniteDimensional ℝ S] {h:ℕ} (tensor:S≃ₗ[ℝ] SymmetricSquare Model) (i:Fin h) :
    (S→L[ℝ] CriticalEmbedding.E h) →L[ℝ] ChartForm Model :=
  (normalMeanStressReader tensor).comp ((ContinuousLinearMap.compL ℝ S (CriticalEmbedding.E h) ℝ)
    (PiLp.proj 2 (fun _ : Fin h => ℝ) i))

theorem measured_riesz_section_price {S₁ : Type*} {h : ℕ}
    [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    (B₀ : S₁ →L[ℝ] CriticalEmbedding.E h) (R₁ : CriticalEmbedding.E h →L[ℝ] S₁) (right : Function.RightInverse R₁ B₀)
    {K : ℝ} (budget : ‖R₁‖ ≤ K) :
    ‖metricRowRightInverse (InnerProductSpace.toDual ℝ S₁).toContinuousLinearEquiv B₀‖ ≤ 1+K := by
  have nonnegative : 0 ≤ K := (norm_nonneg _).trans budget
  have pos : 0 < 1+K := by linarith only [nonnegative]
  have gain (u : CriticalEmbedding.E h) : (1+K)⁻¹*‖u‖ ≤ ‖B₀.adjoint u‖ := by
    by_cases zero : u=0
    · simp only [zero,norm_zero,map_zero,mul_zero,le_refl]
    have npos := norm_pos_iff.mpr zero
    have self : ‖u‖^2 = inner ℝ (B₀.adjoint u) (R₁ u) := by
      rw [B₀.adjoint_inner_left, right, real_inner_self_eq_norm_sq]
    have lower : ‖u‖*‖u‖ ≤ (‖B₀.adjoint u‖*K)*‖u‖ := calc
      _ = inner ℝ (B₀.adjoint u) (R₁ u) := by simpa only [pow_two] using self
      _ ≤ ‖B₀.adjoint u‖*‖R₁ u‖ := real_inner_le_norm _ _
      _ ≤ ‖B₀.adjoint u‖*(K*‖u‖) := mul_le_mul_of_nonneg_left
        ((R₁.le_opNorm u).trans (mul_le_mul_of_nonneg_right budget (norm_nonneg _))) (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
    rw [←div_eq_inv_mul,div_le_iff₀ pos]
    exact ((mul_le_mul_iff_of_pos_right npos).mp lower).trans
      (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
  have bound := CriticalEmbedding.Correction.IntegerCarriers.mixed_carrier_riesz_row_inverse_norm_le B₀ right.surjective (inv_pos.mpr pos) gain
  simpa only [inv_inv] using bound

theorem measured_column_jet_on {S₁ : Type} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁]
    [FiniteDimensional ℝ S₁] {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ} {h : ℕ}
    (chart₀ : NormalMeanChart S₁ h F e σ) {O Z : Set Model} (opened : IsOpen O)
    (domain : O ⊆ chart₀.domain) (body : Z ⊆ O) (v : {s : ℝ // 0<s}) (N : ℕ) {fee : ℝ}
    (rows : WeightedJetBound N v Z chart₀.row fee) (l : Fin h) :
    let Fc := F ∘ (e.symm : Model→M)
    let identity := fun _ : Model => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    ForcingJet N v O Z (normalizedNormalShapeRow σ Fc (physicalShapeColumns chart₀.frame identity l))
      (‖physicalNormalColumnRead chart₀.stress l‖*fee) := by
  intro Fc identity
  have smooth := chart₀.rowSmooth.mono domain
  have jets : ForcingJet N v O Z chart₀.row fee := ⟨smooth,smooth.of_le (by simp),rows⟩
  apply ForcingJet.congr opened body (ForcingJet.linear opened body (physicalNormalColumnRead chart₀.stress l) jets)
  intro z hz
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  have reading := normalizedNormalShapeRow_frame_apply σ Fc chart₀.frame identity l z a b
  change normalizedNormalShapeRow σ Fc (physicalShapeColumns chart₀.frame identity l) z a b =
    (chart₀.row z (chart₀.stress.symm (symmetricSquareProduct Model a b))) l
  change normalizedNormalShapeRow σ Fc
    (fun y => chart₀.frame y (identity y (EuclideanSpace.single l 1))) z a b = _
  rw [reading,chart₀.shape z (domain hz),show (identity z).adjoint =
    ContinuousLinearMap.id ℝ (CriticalEmbedding.E h) by simp only [identity,ContinuousLinearMap.adjoint_id]]
  change (((chart₀.frame z).adjoint (nativeSecondFormArray Fc z a b)) l) / σ =
    σ⁻¹*(((chart₀.frame z).adjoint (nativeSecondFormArray Fc z a b)) l)
  rw [div_eq_mul_inv,mul_comm]

/-- The two purchased jet tables of the measured row, at scale one and at the
flight scale, pay the unweighted row slope and every positive carrier order
on the same sample set. The Riesz inverse is priced using the right inverse
of the same row in the material metric. -/
theorem geometry_of_measured_sections
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ} {h : ℕ}
    (chart₀ : NormalMeanChart S₁ h F e σ) (O Z : Set Model) (opened : IsOpen O)
    (domain : O ⊆ chart₀.domain) (body : Z ⊆ O)
    (N : ℕ) (v : {s : ℝ // 0<s}) (ell Δ cG G₀ rowLow rowHigh frameFee K : ℝ)
    (ellNN : 0 ≤ ell) (within : ell ≤ v) (gain : ell / (v:ℝ) ≤ Δ)
    (low : WeightedJetBound 1 ⟨1,zero_lt_one⟩ Z chart₀.row rowLow)
    (high : WeightedJetBound N v Z chart₀.row rowHigh)
    (frame : WeightedJetBound N v Z chart₀.frame frameFee)
    (inverse : ∀ z ∈ Z, ∃ R : CriticalEmbedding.E h →L[ℝ] S₁,
      Function.RightInverse R (chart₀.row z) ∧ ‖R‖ ≤ K) :
    let Fc := F ∘ (e.symm : Model→M)
    let identity := fun _ : Model => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let cost := ∑l:Fin h,‖physicalNormalColumnRead chart₀.stress l‖
    ContDiffOn ℝ ∞ Fc O → (∀z∈O,Injective (fderiv ℝ Fc z)) →
    (∀z∈Z,∀a:Model,cG*‖a‖^2≤‖fderiv ℝ Fc z a‖^2) →
    (∀k≤N,∀z∈Z,ell^k*‖iteratedFDeriv ℝ (k+1) Fc z‖≤G₀) →
      (∀z∈O,chart₀.row z=physicalMaterialShapeRow chart₀.stress σ Fc chart₀.frame identity z) ∧
      (∀z∈Z,(∑l:Fin h,‖iteratedFDeriv ℝ 1
        (normalizedNormalShapeRow σ Fc (physicalShapeColumns chart₀.frame identity l)) z‖)≤cost*rowLow) ∧
      PhysicalSourceRowGeometry chart₀.stress σ Fc chart₀.frame identity O Z ell Δ N
        cG G₀ (cost*rowHigh) (1+K) frameFee 1 := by
  intro Fc identity cost smooth injective gram position
  let B₀ := physicalMaterialShapeRow chart₀.stress σ Fc chart₀.frame identity
  have same (z : Model) (hz : z∈O) : chart₀.row z=B₀ z := by
    exact normalChart_physical_shape chart₀ z (domain hz) (smooth.contDiffAt (opened.mem_nhds hz))
  let cols := physicalShapeColumns chart₀.frame identity
  have lowCols (l : Fin h) := measured_column_jet_on chart₀ opened domain body
    ⟨1,zero_lt_one⟩ 1 low l
  have highCols (l : Fin h) := measured_column_jet_on chart₀ opened domain body v N high l
  have components (l : Fin h) : ContDiffOn ℝ ∞ (normalizedNormalShapeRow σ Fc (cols l)) O :=
    (highCols l).smooth
  refine ⟨same,?_,{
    smooth:=smooth,immersion:=injective,gram:=gram,position:=position,
    rowSmooth:=physicalMaterialShapeRow_smooth chart₀.stress σ Fc chart₀.frame identity components,
    onto:=fun z hz=>by change Surjective (B₀ z); rw [←same z hz]; exact chart₀.onto z (domain hz),
    reading:=fun z hz=>physicalMaterialShapeRow_read chart₀.stress σ Fc chart₀.frame identity
      (smooth.contDiffAt (opened.mem_nhds hz)),normal:=fun z hz a=>chart₀.normal z (domain hz) a,
    components:=components,rows:=?_,frameSmooth:=chart₀.frameSmooth.mono domain,
    strengthSmooth:=contDiffOn_const,inverse:=?_,frameJets:=?_ }⟩
  · intro z hz
    change _≤(∑l:Fin h,‖physicalNormalColumnRead chart₀.stress l‖)*rowLow
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    have paid := (lowCols l).budget.2.2 1 le_rfl z hz
    change (1:ℝ)^1*‖iteratedFDeriv ℝ 1 _ z‖ ≤ _ at paid
    rw [one_pow,one_mul] at paid
    exact paid
  · intro k positive allowed z hz
    have ratioNN := div_nonneg ellNN v.property.le
    have atOne : ell/(v:ℝ)≤1 := (div_le_one v.property).2 within
    have cap : (ell/(v:ℝ))^k ≤ Δ :=
      (show (ell/(v:ℝ))^k≤(ell/(v:ℝ))^1 from pow_le_pow_of_le_one ratioNN atOne positive).trans
        (by simpa only [pow_one] using gain)
    have factor : ell^k=(ell/(v:ℝ))^k*(v:ℝ)^k := by rw [←mul_pow,div_mul_cancel₀ _ v.property.ne']
    calc
      _ ≤ ∑l:Fin h,(‖physicalNormalColumnRead chart₀.stress l‖*rowHigh)*Δ := by
        apply Finset.sum_le_sum
        intro l _
        rw [factor,mul_assoc,mul_comm _ Δ]
        exact mul_le_mul cap ((highCols l).budget.2.2 k allowed z hz)
          (mul_nonneg (pow_nonneg v.property.le _) (norm_nonneg _)) (ratioNN.trans gain)
      _ = _ := by simp only [cost,Finset.sum_mul]
  · intro z hz
    change ‖metricRowRightInverse _ (B₀ z)‖≤1+K
    rw [←same z (body hz)]
    obtain ⟨T,eq,fee⟩ := inverse z hz
    exact measured_riesz_section_price _ T eq fee
  · intro k hk z hz
    refine ⟨(mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ellNN within k) (norm_nonneg _)).trans
      (frame.2 k hk z hz),?_⟩
    by_cases zero : k=0
    · subst k
      rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
      exact ContinuousLinearMap.norm_id_le
    · rw [iteratedFDeriv_const_of_ne zero,Pi.zero_apply,norm_zero,mul_zero]
      exact zero_le_one


#print axioms geometry_of_measured_sections

/-- A paid jet table of the actual **row derivative** supplies the extra
wide factor lost by the ordinary row-value projection. All other geometry
fields come from the same measured chart. -/
theorem measured_geometry_from_row_slope
    {S₁ : Type*} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ} {h : ℕ}
    (chart₀ : NormalMeanChart S₁ h F e σ) {O Z : Set Model} (opened : IsOpen O)
    (domain : O ⊆ chart₀.domain) (inside : Z ⊆ O)
    (N : ℕ) (v : Pos) {Δ cG G₀ R₀ R_B F₀ E₀ C : ℝ}
    (slope : WeightedJetBound N v Z (fderiv ℝ chart₀.row) C) :
    let Fc := F ∘ (e.symm : Model→M)
    let identity := fun _ : Model ↦ ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let cost := ∑ j : Fin h, ‖physicalNormalColumnRead chart₀.stress j‖
    PhysicalSourceRowGeometry chart₀.stress σ Fc chart₀.frame identity O Z (v:ℝ) Δ N
      cG G₀ R₀ R_B F₀ E₀ →
    PhysicalSourceRowGeometry chart₀.stress σ Fc chart₀.frame identity O Z (v:ℝ) (v:ℝ) N
      cG G₀ (cost*C) R_B F₀ E₀ := by
  intro Fc identity cost geo
  let R := fun l : Fin h ↦ normalizedNormalShapeRow σ Fc (physicalShapeColumns chart₀.frame identity l)
  let L := fun l : Fin h ↦ physicalNormalColumnRead chart₀.stress l
  have smooth : ContDiffOn ℝ ∞ (fderiv ℝ chart₀.row) O :=
    (chart₀.rowSmooth.mono domain).fderiv_of_isOpen opened (m:=∞) (by simp)
  have book : ForcingJet N v O Z (fderiv ℝ chart₀.row) C :=
    ⟨smooth,smooth.of_le (by simp),slope⟩
  have read (l : Fin h) : EqOn (R l) (L l ∘ chart₀.row) O := by
    intro z hz
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    have value := normalizedNormalShapeRow_frame_apply σ Fc chart₀.frame identity l z a b
    change normalizedNormalShapeRow σ Fc
      (fun y ↦ chart₀.frame y (identity y (EuclideanSpace.single l 1))) z a b = _
    change _ = (chart₀.row z (chart₀.stress.symm (symmetricSquareProduct Model a b))) l
    rw [value,chart₀.shape z (domain hz),show (identity z).adjoint =
      ContinuousLinearMap.id ℝ (CriticalEmbedding.E h) by simp only [identity,ContinuousLinearMap.adjoint_id]]
    change (((chart₀.frame z).adjoint (nativeSecondFormArray Fc z a b)) l) / σ =
      σ⁻¹*(((chart₀.frame z).adjoint (nativeSecondFormArray Fc z a b)) l)
    rw [div_eq_mul_inv,mul_comm]
  have derivative (l : Fin h) :
      ForcingJet N v O Z (fderiv ℝ (R l)) (‖L l‖*C) := by
    let L₁ := ContinuousLinearMap.compL ℝ Model (S₁→L[ℝ] CriticalEmbedding.E h)
      (ChartForm Model) (L l)
    have norm : ‖L₁‖≤‖L l‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun T ↦ ContinuousLinearMap.opNorm_comp_le _ _)
    have paid := (ForcingJet.linear opened inside L₁ book).increase
      (mul_le_mul_of_nonneg_right norm slope.1)
    apply ForcingJet.congr opened inside paid
    intro z hz
    rw [((read l).eventuallyEq_of_mem (opened.mem_nhds hz)).fderiv_eq]
    exact fderiv_comp z (L l).differentiableAt
      ((chart₀.rowSmooth.contDiffAt (chart₀.openDomain.mem_nhds (domain hz))).differentiableAt (by simp))
  refine ⟨geo.smooth,geo.immersion,geo.gram,geo.position,geo.rowSmooth,geo.onto,geo.reading,
    geo.normal,geo.components,?_,geo.frameSmooth,geo.strengthSmooth,geo.inverse,geo.frameJets⟩
  intro d positive hN x hx
  cases d with
  | zero => omega
  | succ k =>
    change (∑ i:Fin h,(v:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) (R i) x‖)≤(cost*C)*(v:ℝ)
    have paid (i:Fin h) :
        (v:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) (R i) x‖≤ (‖L i‖*C)*(v:ℝ) := by
      rw [pow_succ,mul_right_comm,←norm_iteratedFDeriv_fderiv]
      exact mul_le_mul_of_nonneg_right ((derivative i).budget.2.2 k (by omega) x hx) v.property.le
    apply (Finset.sum_le_sum fun i _ ↦ paid i).trans_eq
    simp only [L,cost,Finset.sum_mul]

#print axioms measured_geometry_from_row_slope

theorem measured_material_grid_geometry
    {S₁ : Type} [NormedAddCommGroup S₁] [InnerProductSpace ℝ S₁] [FiniteDimensional ℝ S₁]
    {F : M→Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ} {h : ℕ}
    (chart₀ : NormalMeanChart S₁ h F e σ) (O Z : Set Model) (opened : IsOpen O)
    (domain : O ⊆ chart₀.domain) (body : Z ⊆ O)
    (N : ℕ) (v : {s : ℝ // 0<s}) (ell Δ cG G₀ rowLow rowHigh frameFee K : ℝ)
    (ellNN : 0 ≤ ell) (within : ell ≤ v) (gain : ell / (v:ℝ) ≤ Δ)
    (low : WeightedJetBound 1 ⟨1,zero_lt_one⟩ Z chart₀.row rowLow)
    (high : WeightedJetBound N v Z chart₀.row rowHigh)
    (frame : WeightedJetBound N v Z chart₀.frame frameFee)
    (inverse : ∀z∈Z,FullMetricRowJetPrice (chart₀.metric z) 0 K (chart₀.row z)) :
    let Fc := F ∘ (e.symm : Model→M)
    let identity := fun _ : Model => ContinuousLinearMap.id ℝ (CriticalEmbedding.E h)
    let cost := ∑l:Fin h,‖physicalNormalColumnRead chart₀.stress l‖
    ContDiffOn ℝ ∞ Fc O → (∀z∈O,Injective (fderiv ℝ Fc z)) →
    (∀z∈Z,∀a:Model,cG*‖a‖^2≤‖fderiv ℝ Fc z a‖^2) →
    (∀k≤N,∀z∈Z,ell^k*‖iteratedFDeriv ℝ (k+1) Fc z‖≤G₀) →
      (∀z∈O,chart₀.row z=physicalMaterialShapeRow chart₀.stress σ Fc chart₀.frame identity z) ∧
      (∀z∈Z,(∑l:Fin h,‖iteratedFDeriv ℝ 1
        (normalizedNormalShapeRow σ Fc (physicalShapeColumns chart₀.frame identity l)) z‖)≤cost*rowLow) ∧
      PhysicalSourceRowGeometry chart₀.stress σ Fc chart₀.frame identity O Z ell Δ N
        cG G₀ (cost*rowHigh) (1+K) frameFee 1 := by
  exact geometry_of_measured_sections chart₀ O Z opened domain body N v ell Δ cG G₀ rowLow
    rowHigh frameFee K ellNN within gain low high frame
    (fun z hz => ⟨_,(inverse z hz).2.1,(inverse z hz).2.2.1⟩)

#print axioms measured_riesz_section_price
#print axioms measured_column_jet_on
#print axioms measured_material_grid_geometry

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
