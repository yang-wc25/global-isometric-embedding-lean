import CriticalEmbedding.Feedback.FourthPaidKernel
import CriticalEmbedding.Endpoint.MaterialTargetJets
import CriticalEmbedding.Convergence.PhysicalReachedGraphProjection

/-! Actual chart fees from the prestate row, graph and frame accounts only. -/
noncomputable section
open Filter Set Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.FourthPolarization
open CriticalEmbedding.Phase1 CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeRealTariffDualXNorm {n : ℕ} : NormedAddCommGroup (E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeRealTariffDualXSpace {n : ℕ} : NormedSpace ℝ (E n →L[ℝ] ℝ) := inferInstance
private local instance nativeRealTariffChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeRealTariffChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (E n)) := inferInstance

variable {κ «ι» M : Type*} {S : Type} {n : ℕ} [DecidableEq κ]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)
local notation "IY" => 𝓘(ℝ,E (criticalDim n))
variable [Fintype «ι»] [DecidableEq «ι»] [T2Space M] [CompactSpace M]
local notation "Site" => MixedPhysicalSite κ «ι» n M
local notation "Weight" => MixedPhysicalWeight κ n M
local notation "Pos" => {t : ℝ // 0 < t}



local notation "Field" => QuarticMeanField n M
section Cell
variable {k : ℕ} (L : MixedPhysicalSite κ «ι» n M) (o : «ι» → E n) (b : {u : ℝ // 0 < u}) (i : «ι») (index : Fin n → ℤ)
local notation "e₀" => (L.chart i)
local notation "K₀" => (physicalGridSourceBody L.atlas L.center L.scale o b i index)
local notation "χ₀" => (physicalGridMask L.atlas L.center L.scale o b i index)
local notation "cut₀" => (χ₀ ∘ ((e₀).symm : X → M))
variable (R : NormalMeanChart S k L.G (L.chart i) L.slope)
local notation "Fc" => (L.G ∘ ((e₀).symm : X → M))
local notation "V" => E k


local notation "cols" => (fun (l : Fin k) (x : X) ↦ R.frame x (EuclideanSpace.single l 1))
local notation "sample" => (R.support ∩ K₀)
local notation "Bᵣ" => (R.row)
local notation "readᵣ" => (integerFeedbackStressRead R.stress)
local notation "formᵣ" => (normalMeanStressReader R.stress)
local notation "syn" => (normalRowSynthesis L.slope Fc cols)

/-- Choose only the chart domain actually funded by the affine
construction. The normality of a competing displacement is used on
this open chart, not all of the ambient surjectivity locus. -/
def restricted_zero_cell {K : Type*} [TopologicalSpace K] [ChartedSpace (E n) K]
    [IsManifold 𝓘(ℝ,E n) ∞ K] {f : K → E (criticalDim n)} {e : OpenPartialHomeomorph K (E n)}
    {σ : ℝ} {a : ℕ} (N : NormalMeanChart S a f e σ)
    (O : Set (E n)) (openO : IsOpen O) (incl : O ⊆ N.domain) (fit : N.support ⊆ O) :
    NormalMeanChart S a f e σ :=
  {N with
    domain := O
    openDomain := openO
    inside := incl.trans N.inside
    buffered := fit
    metricSmooth := N.metricSmooth.mono incl
    rowSmooth := N.rowSmooth.mono incl
    frameSmooth := N.frameSmooth.mono incl
    forcingSmooth := N.forcingSmooth.mono incl
    positive := fun z hz ↦ N.positive z (incl hz)
    onto := fun z hz ↦ N.onto z (incl hz)
    vanishes := fun z hz ↦ N.vanishes z (incl hz)
    normal := fun z hz ↦ N.normal z (incl hz)
    shape := fun z hz ↦ N.shape z (incl hz) }


section Normalize
variable (N : NormalMeanChart S k L.reference (L.chart i) L.σ)
local notation "ref" => (L.reference ∘ ((e₀).symm : X → M))

/-- The observation uses s⁻¹ F while the affine-ball certificate is
given on F itself. Both slots of the second differential have the
same target scaling, and the tangent ranges agree. -/
theorem read_rescaled_normal (z : X) :
    (fderiv ℝ Fc z).toLinearMap.range = (fderiv ℝ ref z).toLinearMap.range ∧
    ∀ u v : X, fderiv ℝ (fderiv ℝ Fc) z u v =
      (L.scale:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ ref) z u v := by
  let s := (L.scale:ℝ)
  have pos : 0 < s := L.scale.2
  have first : fderiv ℝ Fc = fun y ↦ s⁻¹ • fderiv ℝ ref y := by
    funext y
    change fderiv ℝ (s⁻¹ • ref) y = _
    rw [fderiv_const_smul_field] <;> rfl
  constructor
  · rw [first]
    ext r
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨s⁻¹ • u,(fderiv ℝ ref z).map_smul _ _⟩
    · rintro ⟨u,rfl⟩
      refine ⟨s • u,?_⟩
      change s⁻¹ • fderiv ℝ ref z (s • u) = fderiv ℝ ref z u
      rw [map_smul,smul_smul,inv_mul_cancel₀ pos.ne',one_smul]
  · intro u v
    rw [first]
    exact congrArg (fun T : X → X →L[ℝ] X →L[ℝ] Y ↦ T z u v)
      (fderiv_const_smul_field (𝕜 := ℝ) (f := fderiv ℝ ref) s⁻¹)

/-- Restrict the *same* measured chart to the real physical mask and
the chosen positive metric. Its row, stress identification, frame,
domain and hence all missing stress spaces are unchanged. -/
def rescaled_cell (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ q : S, q ≠ 0 → 0 < met q q)
    (buffered : K₀ ⊆ N.domain) : NormalMeanChart S k L.G (L.chart i) L.slope where
  domain := N.domain
  openDomain := N.openDomain
  inside := N.inside
  support := K₀
  compact := (physicalGridSourceBody_spec L.atlas L.center L.scale o b i index L.smallScale).1
  buffered := buffered
  stress := N.stress
  metric := fun _ ↦ met
  row := N.row
  frame := N.frame
  forcing := fun _ ↦ 0
  metricSmooth := contDiffOn_const
  rowSmooth := N.rowSmooth
  frameSmooth := N.frameSmooth
  forcingSmooth := contDiffOn_const
  positive := fun _ _ ↦ positive
  onto := N.onto
  vanishes := fun _ _ _ ↦ rfl
  normal := by
    intro z hz q
    rw [(read_rescaled_normal L i z).1]
    exact N.normal z hz q
  shape := by
    intro z hz u w
    have eq := read_rescaled_normal L i z
    dsimp only
    rw [N.shape z hz u w]
    have sameProjection := congrArg (fun p : Submodule ℝ Y ↦ pᗮ.starProjection) eq.1
    rw [sameProjection,eq.2,map_smul,map_smul,smul_smul]
    change ((L.scale:ℝ)*L.slope)⁻¹ • _ = _
    rw [mul_inv_rev]
end Normalize

/-- The synthesis floor is forced by the supplied right inverse of the
*same* physical rows. The extra 1 keeps the formula legal at rank zero. -/
def zero_synthesis_floor {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    [FiniteDimensional ℝ S] (j : S ≃ₗ[ℝ] SymmetricSquare X) (R_B : ℝ) : Pos :=
  ⟨(1+‖integerFeedbackStressRead j‖*max 0 R_B)⁻¹,
    inv_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (integerFeedbackStressRead j).opNorm_nonneg (le_max_left _ _)))⟩


theorem graph_pays_floor {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)}
    {σ : ℝ} (N : NormalMeanChart S k F e σ)
    (x : X) (hx : x ∈ N.domain) (R_B : ℝ) (Z : V →L[ℝ] S)
    (sec : (N.row x).comp Z = ContinuousLinearMap.id ℝ V) (cap : ‖Z‖ ≤ R_B)
    (t : V) :
    ((zero_synthesis_floor N.stress R_B):ℝ)*‖t‖ ≤ ‖normalRowSynthesis σ (F ∘ (e.symm : X → M)) (fun l x ↦ N.frame x (EuclideanSpace.single l 1)) x t‖ := by
  let H := normalRowSynthesis σ (F ∘ (e.symm : X → M)) (fun l x ↦ N.frame x (EuclideanSpace.single l 1)) x t
  let U : S →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ V t).comp (N.row x)
  have identity (a b : X) (q : S) (eq : q = N.stress.symm (symmetricSquareProduct X a b)) :
      (integerFeedbackStressRead N.stress) H q = U q := by
    rw [eq,integerFeedbackStressRead_product]
    have sym : symmetricSquareProduct X b a = symmetricSquareProduct X a b :=
      symmetricSquareProduct_comm X b a
    unfold H
    rw [RealizedNormalMean.synthesis_pair N x hx,RealizedNormalMean.synthesis_pair N x hx,sym]
    change (inner ℝ t (N.row x (N.stress.symm (symmetricSquareProduct X a b))) +
      inner ℝ t (N.row x (N.stress.symm (symmetricSquareProduct X a b)))) / 2 =
      inner ℝ t (N.row x (N.stress.symm (symmetricSquareProduct X a b)))
    ring

  have equal : (integerFeedbackStressRead N.stress) H = U := by
    let left := ((integerFeedbackStressRead N.stress) H).toLinearMap.comp N.stress.symm.toLinearMap
    let right := U.toLinearMap.comp N.stress.symm.toLinearMap
    have onTensor : left.comp (symmetricSquareQuotient X) = right.comp (symmetricSquareQuotient X) := by
      apply TensorProduct.ext'
      intro a b
      exact identity a b _ rfl
    have desc (u : SymmetricSquare X) : left u = right u := by
      induction u using Submodule.Quotient.induction_on with
      | _ u => exact DFunLike.congr_fun onTensor u
    apply ContinuousLinearMap.ext
    intro s
    have e := desc (N.stress s)
    change (integerFeedbackStressRead N.stress) H (N.stress.symm (N.stress s)) = U (N.stress.symm (N.stress s)) at e
    simpa only [N.stress.symm_apply_apply] using e
  have diag : (integerFeedbackStressRead N.stress) H (Z t) = ‖t‖^2 := by
    have ri : N.row x (Z t) = t := DFunLike.congr_fun sec t
    rw [equal]
    change inner ℝ t (N.row x (Z t)) = _
    rw [ri,real_inner_self_eq_norm_sq]
  let M₀ := 1+‖(integerFeedbackStressRead N.stress)‖*max 0 R_B
  have z0 : 0 ≤ max 0 R_B := le_max_left _ _
  have pos : 0 < M₀ := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (integerFeedbackStressRead N.stress).opNorm_nonneg z0)
  change M₀⁻¹ * ‖t‖ ≤ ‖H‖
  rw [inv_mul_le_iff₀ pos]
  by_cases zero : t = 0
  · simpa only [zero,norm_zero] using (mul_nonneg pos.le (norm_nonneg H))
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr zero)
  calc
    ‖t‖*‖t‖ = (integerFeedbackStressRead N.stress) H (Z t) := (sq _).symm.trans diag.symm
    _ ≤ ‖(integerFeedbackStressRead N.stress) H (Z t)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖(integerFeedbackStressRead N.stress) H‖ * ‖Z t‖ := ((integerFeedbackStressRead N.stress) H).le_opNorm _
    _ ≤ (‖(integerFeedbackStressRead N.stress)‖*‖H‖) * (max 0 R_B * ‖t‖) := mul_le_mul (((integerFeedbackStressRead N.stress)).le_opNorm _)
      ((Z.le_opNorm _).trans (mul_le_mul_of_nonneg_right (cap.trans (le_max_right _ _)) (norm_nonneg _)))
      (norm_nonneg _) (mul_nonneg (integerFeedbackStressRead N.stress).opNorm_nonneg (norm_nonneg H))
    _ = (‖(integerFeedbackStressRead N.stress)‖*max 0 R_B) * ‖H‖ * ‖t‖ := by ring
    _ ≤ M₀ * ‖H‖ * ‖t‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)) (norm_nonneg _)
/-- A single linear read of the actual measured row, fixed before the chart. -/
def zero_component (j : S ≃ₗ[ℝ] SymmetricSquare X) (l : Fin k) :
    (S →L[ℝ] E k) →L[ℝ] ChartForm X :=
  (normalMeanStressReader j).comp
    (ContinuousLinearMap.compL ℝ S (E k) ℝ (EuclideanSpace.proj l))

theorem component_reads (z : X) (hz : z ∈ R.domain) (l : Fin k) :
    normalizedNormalShapeRow L.slope Fc (cols l) z = zero_component R.stress l (Bᵣ z) := by
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro c
  let ident := fun _ : X ↦ ContinuousLinearMap.id ℝ V
  have value := normalizedNormalShapeRow_frame_apply L.slope Fc R.frame ident l z a c
  change normalizedNormalShapeRow L.slope Fc (cols l) z a c =
    (((ContinuousLinearMap.id ℝ V).adjoint) ((R.frame z).adjoint (nativeSecondFormArray Fc z a c))) l /
      L.slope at value
  change _ = (Bᵣ z (R.stress.symm (symmetricSquareProduct X a c))) l
  rw [R.shape z hz a c,value]
  simp only [ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply]
  change _ = L.slope⁻¹*(((R.frame z).adjoint (nativeSecondFormArray Fc z a c)) l)
  rw [div_eq_mul_inv,mul_comm]

/-- No direct prices for the divided Hessian or inverse graph coefficients:
the input is a single measured row bound and a pointwise right section. -/
theorem graph_pays_rows {v : Pos} {d : ℕ} {A K : ℝ}
    (rows : WeightedJetBound d v sample Bᵣ A)
    (sec : ∀ z ∈ sample, ∃ Z : V →L[ℝ] S,
      (Bᵣ z).comp Z = ContinuousLinearMap.id ℝ V ∧ ‖Z‖ ≤ K) :
    let row := fun l : Fin k ↦ ‖zero_component R.stress l‖*A
    (∀ l, WeightedJetBound d v sample (normalizedNormalShapeRow L.slope Fc (cols l)) (row l)) ∧
    ∀ z ∈ sample, normalRowEntryMap L.slope Fc cols z ∈ FirstJetClass.firstJets
      (‖bilinearEntries n‖*∑ l,row l) ((zero_synthesis_floor R.stress K) : ℝ) := by
  intro row
  have inside : sample ⊆ R.domain := Set.inter_subset_left.trans R.buffered
  have raw : ForcingJet d v R.domain sample Bᵣ A :=
    ⟨R.rowSmooth,R.rowSmooth.of_le (by simp),rows⟩
  have p (l : Fin k) :
      WeightedJetBound d v sample (normalizedNormalShapeRow L.slope Fc (cols l)) (row l) := by
    have f := ForcingJet.linear R.openDomain inside (zero_component R.stress l) raw
    have g : ForcingJet d v R.domain sample (normalizedNormalShapeRow L.slope Fc (cols l)) (row l) :=
      f.congr R.openDomain inside (fun x hx ↦ component_reads L i R x hx l)
    exact g.budget.2
  refine ⟨p,?_⟩
  intro z hz
  obtain ⟨Z,hz₁,hz₂⟩ := sec z hz
  apply physicalSourceRow_entryClass (μ:=L.slope) (G:=Fc) cols z row
  · intro l
    simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using (p l).2 0 (Nat.zero_le _) z hz
  · exact graph_pays_floor R z (inside hz) K Z hz₁ hz₂

lemma covered_origin {y : X} (center : y ∈ K₀) {t : Pos}
    (spread : 2*materialGridRadius n b ≤ (t:ℝ)) :
    K₀ ⊆ Metric.closedBall y (t:ℝ) := by
  intro z hz
  have hy := Metric.mem_ball.mp (physicalGridSourceBody_ball L o b i index center)
  have hz₀ := Metric.mem_ball.mp (physicalGridSourceBody_ball L o b i index hz)
  rw [dist_comm] at hy
  apply Metric.mem_closedBall.mpr
  refine (dist_triangle z (nativeGridCenter (o i) b index) y).trans ?_
  exact (add_le_add hz₀.le hy.le).trans (by rwa [← two_mul])

lemma inside_origin {y : X} (center : y ∈ K₀) {t : Pos}
    (spread : 2*materialGridRadius n b ≤ (t:ℝ)) :
    K₀ ⊆ Metric.ball y (t:ℝ) := by
  intro z hz
  have hy := Metric.mem_ball.mp (physicalGridSourceBody_ball L o b i index center)
  have hz₀ := Metric.mem_ball.mp (physicalGridSourceBody_ball L o b i index hz)
  rw [dist_comm] at hy
  apply Metric.mem_ball.mpr
  refine lt_of_le_of_lt (dist_triangle z (nativeGridCenter (o i) b index) y) ?_
  exact (add_lt_add hz₀ hy).trans_le (by rwa [← two_mul])

lemma tile_narrow {v t : Pos} (fit : (v:ℝ) ≤ b)
    (spread : 2*materialGridRadius n b ≤ (t:ℝ)) : (v:ℝ) ≤ t := by
  have d : 1 ≤ Real.sqrt (n:ℝ)+1 := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have pay : (b:ℝ) ≤ materialGridRadius n b := le_mul_of_one_le_left b.2.le d
  exact (fit.trans pay).trans ((le_mul_of_one_le_left (materialGridRadius_pos n b).le
    (by norm_num : (1:ℝ) ≤ 2)).trans spread)

private lemma under_cell {d : ℕ} {v t : Pos} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Z U : Set X} {f : X → W} {C : ℝ} (thin : (v:ℝ) ≤ t) (incl : Z ⊆ U)
    (h : WeightedJetBound d t U f C) : WeightedJetBound d v Z f C := by
  refine ⟨h.1,?_⟩
  exact fun j hj z hz ↦ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.2.le thin j)
    (norm_nonneg (iteratedFDeriv ℝ j f z))).trans (h.2 j hj z (incl hz))

section Ball
variable (N : NormalMeanChart S k L.reference (L.chart i) L.σ)
variable (met : S ≃L[ℝ] StrongDual ℝ S) (positive : ∀ s : S, s ≠ 0 → 0 < met s s)
def fixed_graph_fee (n k m : ℕ) (B K : ℝ) : ℝ :=
  (Endpoint.PrimaryGaussianTransport.exists_material_projection_prices
    (n:=n) (k:=k) met positive B K (m+2)).choose

local notation "raw₂" => (rescaled_cell L o b i index N met positive)
/-- Work on the precise open part of the Q18 closed ball.  Only here is
the next physical reference an immersion.  This restriction does not
modify the measured stress row or the reference order. -/
def rescaled_ball {y : X} (center : y ∈ K₀) (t : Pos)
    (spread : 2*materialGridRadius n b ≤ (t:ℝ))
    (good : Metric.closedBall y (t:ℝ) ⊆ N.domain) :
    NormalMeanChart S k L.G (L.chart i) L.slope :=
  restricted_zero_cell (raw₂ ((covered_origin L o b i index center spread).trans good))
    (Metric.ball y (t:ℝ)) Metric.isOpen_ball (Metric.ball_subset_closedBall.trans good)
    (inside_origin L o b i index center spread)

theorem rescaled_ball_source {y : X} (center : y ∈ K₀) (t : Pos)
    (spread : 2*materialGridRadius n b ≤ (t:ℝ))
    (good : Metric.closedBall y (t:ℝ) ⊆ N.domain) :
    let R₀ := rescaled_ball L o b i index N met positive center t spread good
    R₀.domain ⊆ N.domain ∧ R₀.stress = N.stress ∧ R₀.row = N.row ∧ R₀.frame = N.frame ∧
    R₀.metric = (fun _ ↦ met) ∧ R₀.support = K₀ :=
  ⟨Metric.ball_subset_closedBall.trans good,rfl,rfl,rfl,rfl,rfl⟩

/-- A centre can be *any* point of the actual occupied support.
The fee is chosen before the reached state or grid, using the same
right inverse and row-derivative constants as the measured affine ball.
All the statements are for the one restricted chart consumed by
`received_zero_cell` and `zero_paid_kernel`. -/
theorem same_support_geometry (m : ℕ) (B K : ℝ) :
    let C := fixed_graph_fee met positive n k m B K
    0 ≤ C ∧
    ∀ (v t : Pos), (v:ℝ) ≤ b → ∀ spread : 2*materialGridRadius n b ≤ (t:ℝ),
    (t:ℝ) ≤ 1 → ∀ y, ∀ center : y ∈ K₀,
    let U := Metric.closedBall y (t:ℝ)
    ∀ inside : U ⊆ N.domain,
    (∀ z ∈ U, ∃ Z : V →L[ℝ] S, (N.row z).comp Z = ContinuousLinearMap.id ℝ V ∧ ‖Z‖ ≤ K) →
    ∀ A F : ℝ,
    WeightedJetBound (m+3) t U N.row A →
    WeightedJetBound (m+3) t U (fderiv ℝ N.row) B →
    WeightedJetBound (m+3) t U N.frame F →
    let R₀ := rescaled_ball L o b i index N met positive center t spread inside
    let active := R₀.support ∩ K₀
    let frame₀ := fun (l : Fin k) (x : X) ↦ R₀.frame x (EuclideanSpace.single l 1)
    let cost := fun l : Fin k ↦ ‖zero_component N.stress l‖*A
    K₀ ⊆ U ∧ K₀ ⊆ R₀.domain ∧
    (∀ z ∈ active, normalRowEntryMap L.slope Fc frame₀ z ∈ FirstJetClass.firstJets
      (‖bilinearEntries n‖*∑ l,cost l) (zero_synthesis_floor N.stress K : ℝ)) ∧
    (∀ l, WeightedJetBound (m+3) v active (normalizedNormalShapeRow L.slope Fc (frame₀ l)) (cost l)) ∧
    JetBudget (m+3) v R₀.domain active R₀.frame F ∧
    WeightedJetBound (m+3) v active (fun z ↦ metricKernelProjection (R₀.metric z) (R₀.row z)) C := by
  intro C
  have h := (Endpoint.PrimaryGaussianTransport.exists_material_projection_prices
    (n:=n) (k:=k) met positive B K (m+2)).choose_spec
  refine ⟨h.1,?_⟩
  intro v t fit spread small y center U inside sec A F rows der frame R₀ active frame₀ cost
  have incl : K₀ ⊆ U := covered_origin L o b i index center spread
  have thin := tile_narrow (n:=n) b fit spread
  have support : active ⊆ U := Set.inter_subset_right.trans incl
  have pair := graph_pays_rows L o b i index R₀
    (under_cell thin support rows) (fun z hz ↦ sec z (support hz))
  have colsJet : JetBudget (m+3) v R₀.domain active R₀.frame F :=
    ⟨R₀.frameSmooth.of_le (by simp),under_cell thin support frame⟩
  have derSmall : WeightedJetBound (m+2) t U (fderiv ℝ N.row) B :=
    ⟨der.1,fun j hj z hz ↦ der.2 j (by omega) z hz⟩
  have proj := (h.2 t small N.domain U N.openDomain inside N.row N.onto N.rowSmooth derSmall sec).1
  exact ⟨incl,inside_origin L o b i index center spread,pair.2,pair.1,colsJet,
    under_cell thin support proj⟩

/-- The signed Picard difference really represents the *changed* fourth
tensor on the kernel of every occupied read. In particular the normal
field here is the one used in the ground identity, not the one later
reconstructed from the fresh sample. -/
theorem physical_picard_representative {y : X} (center : y ∈ K₀) (t : Pos)
    (spread : 2*materialGridRadius n b ≤ (t:ℝ))
    (good : Metric.closedBall y (t:ℝ) ⊆ L.obs i ∩ N.domain)
    (imm : ∀ z ∈ L.obs i, Function.Injective (fderiv ℝ (L.reference ∘ ((e₀).symm : X → M)) z))
    (dim : Module.finrank ℝ Y = Module.finrank ℝ X + Module.finrank ℝ (E k))
    (P : Field)
    (normal : ∀ z ∈ (e₀).target, P.field ((e₀).symm z) ∈
      PolarGap.firstJetNormal (fderiv ℝ (L.reference ∘ ((e₀).symm : X → M)) z))
    (seed iterate output : SymmetricTensorSection (I:=IM) (M:=M))
    (W : X → ChartForm X) (ground : X → StrongDual ℝ S) :
    let R₀ := rescaled_ball L o b i index N met positive center t spread
      (good.trans Set.inter_subset_right)
    let read := fun (T : SymmetricTensorSection (I:=IM) (M:=M)) z ↦
      integerFeedbackStressRead N.stress (chartTensorField e₀ T.val z)
    let lin := chartTensorField e₀ (linearStrain (I:=IM) L.σ L.reference P.field)
    let residual := fun z ↦ read seed z - read iterate z +
      (ground z - integerFeedbackStressRead N.stress (W z))
    (∀ z ∈ (e₀).target, ∀ u v : X, chartTensorField e₀ output.val z u v =
      chartTensorField e₀ seed.val z u v - W z u v) →
    (∀ z ∈ (e₀).target, read iterate z - integerFeedbackStressRead N.stress (lin z) = ground z) →
    ContDiffOn ℝ ∞ (chartTensorField e₀ output.val) (e₀).target →
    ContDiffOn ℝ ∞ residual R₀.domain ∧
    ∀ z ∈ R₀.domain, ∀ s : S, integerFeedbackStressRead R₀.stress
      (chartTensorField e₀ output.val z) (R₀.kernelPart z s) = residual z (R₀.kernelPart z s) := by
  intro R₀ read lin residual changeGram exactGround regular
  have hd : e₀ ∈ maximalAtlas IM ∞ M :=
    nativeChart_mem_maximalAtlas (L.atlas.smoothChart i) (L.center i) L.scale
  have identity (z : X) (hz : z ∈ R₀.domain) :
      residual z = read output z - integerFeedbackStressRead N.stress (lin z) := by
    have trueGram : chartTensorField e₀ output.val z = chartTensorField e₀ seed.val z - W z := by
      apply ContinuousLinearMap.ext
      intro u
      apply ContinuousLinearMap.ext
      intro w
      exact changeGram z (R₀.inside hz) u w
    dsimp only [residual]
    rw [← exactGround z (R₀.inside hz)]
    dsimp only [read]
    rw [trueGram,map_sub]
    abel
  constructor
  · have smooth : ContDiffOn ℝ ∞ lin (e₀).target :=
      (chartTensorField_metricCrossTerm_contDiffOn e₀ hd _ _ L.smooth P.smooth).const_smul L.σ⁻¹
    have signed := ((integerFeedbackStressRead N.stress).contDiff.comp_contDiffOn regular).sub
      ((integerFeedbackStressRead N.stress).contDiff.comp_contDiffOn smooth)
    exact (signed.mono R₀.inside).congr identity
  intro z hz s
  have atZ := good (Metric.ball_subset_closedBall hz)
  have germs : ∀ᶠ w in 𝓝 z, P.field ((e₀).symm w) ∈
      PolarGap.firstJetNormal (fderiv ℝ (L.reference ∘ ((e₀).symm : X → M)) w) := by
    filter_upwards [(e₀).open_target.mem_nhds (R₀.inside hz)] with w hw
    exact normal w hw
  let q := R₀.kernelPart z s
  have inK : q ∈ (N.row z).ker := R₀.kernelPart_mem hz s
  have kill := N.normal_strain_kills_row_kernel P hd L.smooth atZ.2 (imm z atZ.1) dim germs q inK
  change read output z q = residual z q
  rw [identity z hz,ContinuousLinearMap.sub_apply]
  change _ = read output z q - integerFeedbackStressRead N.stress
    (chartTensorField e₀ (linearStrain (I:=IM) L.σ L.reference P.field) z) q
  rw [kill,sub_zero]

end Ball
end Cell
end CriticalEmbedding.Convergence.FourthPolarization
