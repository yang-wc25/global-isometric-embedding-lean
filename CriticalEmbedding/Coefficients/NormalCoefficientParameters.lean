import CriticalEmbedding.Coefficients.NativeNormalEnergySeed
import CriticalEmbedding.Coefficients.RewrittenIntegerWindow

/-! A single finite parameter space acts on every old label and every
material point. One positive ball preserves the exact primitive energy,
normality and rank-three reserve. At a nominated point the derivative of
this same family contains each list of normal sphere-tangent operators. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Bundle Function Manifold Matrix GlobalEmbedding.Paper Stress Continuation Incidence Incidence.OldClassification Incidence.OldRows Incidence.FundedBaseline
  Incidence.MasterGroup Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open scoped BigOperators ContDiff Topology Classical

private theorem normal_parameter_line {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {P : A → B} {L : A →L[ℝ] B} (h : HasFDerivAt P L 0) (a : A) :
    HasDerivAt (fun t : ℝ => P (t • a)) (L a) 0 := by
  have hp : HasDerivAt (fun t : ℝ => t • a) a 0 := by
    simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const a
  have h' : HasFDerivAt P L ((0 : ℝ) • a) := by simpa only [zero_smul] using h
  exact h'.comp_hasDerivAt 0 hp

section Moving

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E) M] [CompactSpace M]

abbrev NormalCoefficientParameters (n : ℕ) := OldLine n → FourEnergy →L[ℝ] ReferenceAmbient n

variable {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := E) f)

def UnitReferenceSeed.deformed (a : NormalCoefficientParameters n) (i : OldLine n) (x : M) :
    FourEnergy →L[ℝ] ReferenceAmbient n :=
  (referenceNormalSphereSpray (I := 𝓘(ℝ,E)) f id (fun _ => 1) (fun _ => 1) seed.columns (a i) 1 x).toContinuousLinearMap

private theorem UnitReferenceSeed.deformed_family_smooth
    (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x)) :
    ContMDiff ((𝓘(ℝ,NormalCoefficientParameters n)).prod 𝓘(ℝ,E))
      𝓘(ℝ,NormalCoefficientParameters n) ∞
      (fun z : NormalCoefficientParameters n × M => fun i => seed.deformed z.1 i z.2) := by
  have family := referenceNormalSprayGlobalFamily_spec
    (I := 𝓘(ℝ,E)) (IY := 𝓘(ℝ,E)) (ι := OldLine n)
    f id (fun _ _ => (1 : ℝ)) (fun _ _ => (1 : ℝ)) (fun _ => seed.columns)
    hf hi contMDiff_id (fun _ _ => zero_lt_one)
    (fun _ => contMDiff_const) (fun _ => contMDiff_const) (fun _ => seed.smooth)
    (fun x _ u => seed.normal x u)
    (fun x _ => by simpa only [seedColumnEnergy,columnEnergy,one_pow] using seed.energy x)
    (Z := Empty) (fun z => z.elim) (fun z => z.elim)
    (by intro z; exact z.elim) (by intro z; exact z.elim) (by intro z; exact z.elim)
  exact family.1

theorem UnitReferenceSeed.deformed_smooth (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x)) (i : OldLine n) :
    ContMDiff ((𝓘(ℝ,NormalCoefficientParameters n)).prod 𝓘(ℝ,E))
      𝓘(ℝ,FourEnergy →L[ℝ] ReferenceAmbient n) ∞
      (fun z : NormalCoefficientParameters n × M => seed.deformed z.1 i z.2) :=
  contMDiff_pi_module_iff.mp (seed.deformed_family_smooth hf hi) i

theorem UnitReferenceSeed.deformed_zero (i : OldLine n) (x : M) :
    seed.deformed 0 i x = seed.columns x := by
  have ht : referenceNormalSphereTangent (I := 𝓘(ℝ,E)) f id
      (fun _ => 1) (fun _ => 1) seed.columns
      (0 : FourEnergy →L[ℝ] ReferenceAmbient n) x = 0 := by
    simp [referenceNormalSphereTangent,supportedCoefficientTangent]
  have hz : referenceNormalSphereSpray (I := 𝓘(ℝ,E)) f id
      (fun _ => 1) (fun _ => 1) seed.columns
      (0 : FourEnergy →L[ℝ] ReferenceAmbient n) 1 x = (seed.columns x).toLinearMap := by
    rw [referenceNormalSphereSpray,ht]
    simp [coefficientSpherePath,columnEnergy,energyRadiusFactor]
  apply ContinuousLinearMap.ext
  intro u
  simpa only [UnitReferenceSeed.deformed,Pi.zero_apply,LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearMap.coe_coe]
    using congrArg (fun L : FourEnergy →ₗ[ℝ] ReferenceAmbient n => L u) hz

theorem UnitReferenceSeed.deformed_normal (a : NormalCoefficientParameters n) (i : OldLine n) (x : M) (u : FourEnergy) :
    seed.deformed a i x u ∈ normalSpace (I := 𝓘(ℝ,E)) f x :=
  referenceNormalSphereSpray_normal (I := 𝓘(ℝ,E)) f id (fun _ => 1) (fun _ => 1) seed.columns
    (a i) 1 x (seed.normal x) u

theorem UnitReferenceSeed.deformed_energy (a : NormalCoefficientParameters n) (i : OldLine n) (x : M) :
    (1/2:ℝ)*∑ j : Fin 4, ‖accelerationColumn (seed.deformed a i x).toLinearMap j‖^2/(residualFrequency j)^2 = 1 := by
  rw [acceleration_energy_identity]
  have h := referenceNormalSphereSpray_energy (I := 𝓘(ℝ,E)) f id (fun _ => 1) (fun _ => 1) seed.columns
    (a i) 1 x zero_lt_one (by simpa only [seedColumnEnergy, columnEnergy, one_pow] using seed.energy x)
  with_unfolding_all
    simpa only [UnitReferenceSeed.deformed, one_pow,
      LinearMap.coe_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap'] using h

/-- Every list of tangents is realized by one parameter direction,
independent of the angular mark during evaluation and differentiation. -/
theorem UnitReferenceSeed.realizes_tangents (x : M)
    (K : OldLine n → FourEnergy →ₗ[ℝ] normalSpace (I := 𝓘(ℝ,E)) f x)
    (hk : K ∈ sphereCoefficientTangents (fun _ => (seed.normalColumn x).toLinearMap)) :
    ∃ a : NormalCoefficientParameters n, ∀ i u,
      HasDerivAt (fun s : ℝ => seed.deformed (s • a) i x u) ((K i u : normalSpace (I := 𝓘(ℝ,E)) f x) : ReferenceAmbient n) 0 := by
  have h (i : OldLine n) : coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (seed.columns x).toLinearMap
      (((normalSpace (I := 𝓘(ℝ,E)) f x).subtypeL.comp (K i).toContinuousLinearMap).toLinearMap) = 0 := by
    exact hk i (Set.mem_univ i)
  choose a ha using fun i => referenceNormalSphereSpray_parameter_hasDerivAt (I := 𝓘(ℝ,E))
    f id (fun _ => 1) (fun _ => 1) seed.columns x zero_lt_one rfl (K i).toContinuousLinearMap (h i)
  exact ⟨a,ha⟩

theorem UnitReferenceSeed.rank_neighborhood (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x)) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ Metric.closedBall (0 : NormalCoefficientParameters n) r, ∀ i x,
      3 ≤ Module.finrank ℝ (seed.deformed a i x).toLinearMap.range := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let c := (EuclideanSpace.basisFun (Fin (2*n-1)) ℝ).toBasis
  let L (i : OldLine n) (z : NormalCoefficientParameters n × M) :=
    LinearMap.toMatrix b c (seed.deformed z.1 i z.2).toLinearMap
  have rank (i z) : (L i z).rank = Module.finrank ℝ (seed.deformed z.1 i z.2).toLinearMap.range := by
    dsimp only [L]
    rw [Matrix.rank_eq_finrank_range_toLin _ c b,Matrix.toLin_toMatrix]
  have hcont (i : OldLine n) : Continuous (L i) := by
    apply continuous_pi
    intro j
    apply continuous_pi
    intro k
    let eval : (FourEnergy →L[ℝ] ReferenceAmbient n) →L[ℝ] ReferenceAmbient n :=
      ContinuousLinearMap.apply ℝ (ReferenceAmbient n) (b k)
    have hval := eval.continuous.comp (seed.deformed_smooth hf hi i).continuous
    have hcoord := ((c.coord j).toContinuousLinearMap.continuous).comp hval
    with_unfolding_all
      simpa only [L, LinearMap.toMatrix_apply, Function.comp_def, eval,
        ContinuousLinearMap.apply_apply, LinearMap.coe_toContinuousLinearMap',
        Module.Basis.coord_apply, ContinuousLinearMap.coe_coe] using hcoord
  let O (i) := {z | 3 ≤ (L i z).rank}
  obtain ⟨r,hr,works⟩ := compactChartParameterNeighborhood (univ : Set M) isCompact_univ O
    (fun i => openRealLowerRank (L i) (hcont i) _) 0 (fun i x _ => by
      change 3 ≤ (L i (0,x)).rank
      rw [rank,seed.deformed_zero]
      exact seed.rank x)
  refine ⟨r,hr,?_⟩
  intro a ha i x
  have h := works i (show (a,x) ∈ Metric.closedBall 0 r ×ˢ (univ : Set M) from ⟨ha,mem_univ x⟩)
  exact (rank i (a,x)) ▸ h

/-- Actual one-label coefficient operator at time one. -/
def UnitReferenceSeed.parameterOperator (x : M) (a : FourEnergy →L[ℝ] ReferenceAmbient n) :
    FourEnergy →L[ℝ] ReferenceAmbient n :=
  (referenceNormalSphereSpray (I := 𝓘(ℝ,E)) f id (fun _ => 1) (fun _ => 1) seed.columns a 1 x).toContinuousLinearMap

def UnitReferenceSeed.variationAt (x : M) :
    NormalCoefficientParameters n →ₗ[ℝ] (OldLine n → FourEnergy →ₗ[ℝ] ReferenceAmbient n) where
  toFun a i := ((fderiv ℝ (seed.parameterOperator x) 0) (a i)).toLinearMap
  map_add' a b := by
    funext i
    change ((fderiv ℝ (seed.parameterOperator x) 0) (a i+b i)).toLinearMap = _
    rw [map_add]; rfl
  map_smul' c a := by
    funext i
    change ((fderiv ℝ (seed.parameterOperator x) 0) (c • a i)).toLinearMap = _
    rw [map_smul]; rfl

theorem UnitReferenceSeed.variationAt_hasDerivAt (x : M) (a : NormalCoefficientParameters n)
    (i : OldLine n) (u : FourEnergy) :
    HasDerivAt (fun s : ℝ => seed.deformed (s • a) i x u) (seed.variationAt x a i u) 0 := by
  obtain ⟨L,h,_⟩ := referenceNormalSphereSpray_hasFDerivAt_parameter (I := 𝓘(ℝ,E)) f id
    (fun _ => 1) (fun _ => 1) seed.columns x zero_lt_one
  change HasFDerivAt (seed.parameterOperator x) L 0 at h
  have hL := normal_parameter_line h (a i)
  let ev := ContinuousLinearMap.apply ℝ (ReferenceAmbient n) u
  have hv := ev.hasFDerivAt.comp_hasDerivAt 0 hL
  change HasDerivAt _ ((fderiv ℝ (seed.parameterOperator x) 0) (a i) u) 0
  rw [h.fderiv]
  exact hv

theorem UnitReferenceSeed.variationAt_lifts (x : M)
    (K : OldLine n → FourEnergy →ₗ[ℝ] normalSpace (I := 𝓘(ℝ,E)) f x)
    (hk : K ∈ sphereCoefficientTangents (fun _ => (seed.normalColumn x).toLinearMap)) :
    ∃ a : NormalCoefficientParameters n, ∀ i u, seed.variationAt x a i u = (K i u : ReferenceAmbient n) := by
  obtain ⟨a,ha⟩ := seed.realizes_tangents x K hk
  exact ⟨a,fun i u => (seed.variationAt_hasDerivAt x a i u).unique (ha i u)⟩

section Reading

variable {W W₀ W₁ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]

def UnitReferenceSeed.scalarParameterVariation (x : M) (row : OldLine n → Module.Dual ℝ W)
    (l : normalSpace (I := 𝓘(ℝ,E)) f x) (r : OldLine n → FourEnergy) :
    NormalCoefficientParameters n →ₗ[ℝ] Module.Dual ℝ W :=
  (scalarIncidenceVariation row l.val r).comp (seed.variationAt x)

theorem UnitReferenceSeed.scalarParameterVariation_hasDerivAt (x : M) (row : OldLine n → Module.Dual ℝ W)
    (l : normalSpace (I := 𝓘(ℝ,E)) f x) (r : OldLine n → FourEnergy)
    (a : NormalCoefficientParameters n) (w : W) :
    HasDerivAt (fun s : ℝ => ∑ i, row i w * inner ℝ l.val (seed.deformed (s • a) i x (r i)))
      (seed.scalarParameterVariation x row l r a w) 0 := by
  change HasDerivAt _ (scalarIncidenceVariation row l.val r (seed.variationAt x a) w) 0
  rw [scalarIncidenceVariation_apply]
  apply HasDerivAt.fun_sum
  intro i _
  let c := innerSL ℝ l.val
  have h := c.hasFDerivAt.comp_hasDerivAt 0 (seed.variationAt_hasDerivAt x a i (r i))
  exact h.const_mul (row i w)

theorem UnitReferenceSeed.joint_range_contains_sphere (x : M)
    (row₀ : OldLine n → Module.Dual ℝ W₀) (row₁ : OldLine n → Module.Dual ℝ W₁)
    (l₀ l₁ : normalSpace (I := 𝓘(ℝ,E)) f x) (r₀ r₁ : OldLine n → FourEnergy) :
    let A (_ : OldLine n) := (seed.normalColumn x).toLinearMap
    (((scalarIncidenceVariation row₀ l₀ r₀).domRestrict (sphereCoefficientTangents A)).prod
      ((scalarIncidenceVariation row₁ l₁ r₁).domRestrict (sphereCoefficientTangents A))).range ≤
    ((seed.scalarParameterVariation x row₀ l₀ r₀).prod (seed.scalarParameterVariation x row₁ l₁ r₁)).range := by
  intro A y hy
  obtain ⟨K,rfl⟩ := hy
  obtain ⟨a,ha⟩ := seed.variationAt_lifts x K.val K.property
  refine ⟨a,Prod.ext ?_ ?_⟩
  · ext w
    change scalarIncidenceVariation row₀ l₀.val r₀ (seed.variationAt x a) w =
      scalarIncidenceVariation row₀ l₀ r₀ K.val w
    simp only [scalarIncidenceVariation_apply,ha] <;> rfl
  · ext w
    change scalarIncidenceVariation row₁ l₁.val r₁ (seed.variationAt x a) w =
      scalarIncidenceVariation row₁ l₁ r₁ K.val w
    simp only [scalarIncidenceVariation_apply,ha] <;> rfl

theorem UnitReferenceSeed.distinct_left_parameter_surjective (x : M)
    (row₀ : OldLine n → Module.Dual ℝ W₀) (row₁ : OldLine n → Module.Dual ℝ W₁)
    (h₀ : ∀ v, (∀ i, row₀ i v=0) → v=0) (h₁ : ∀ v, (∀ i, row₁ i v=0) → v=0)
    (l₀ l₁ : normalSpace (I := 𝓘(ℝ,E)) f x) (hl : l₀ ≠ 0) (hd : l₁ ∉ Submodule.span ℝ {l₀})
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (θ φ : Fin (n/20) → Real.Angle) :
    let r := electedReadings A (fun _ => accelerationEnergyCoordinates) θ φ
    Surjective ((seed.scalarParameterVariation x row₀ l₀ (fun i => r i 0)).prod
      (seed.scalarParameterVariation x row₁ l₁ (fun i => r i 1))) := by
  intro r
  have hn (i : OldLine n) (j : Fin 2) : r i j ≠ 0 := by
    fin_cases j <;> exact (fourHarmonic_energy_coordinates accelerationEnergyCoordinates).1 _
  have hs := distinct_left_incidence_surjective row₀ row₁ h₀ h₁
    (fun _ => (seed.normalColumn x).toLinearMap) l₀ l₁ hl hd r hn (fun _ => seed.normal_rank x)
  intro y
  obtain ⟨K,hK⟩ := hs y
  apply seed.joint_range_contains_sphere x row₀ row₁ l₀ l₁ (fun i => r i 0) (fun i => r i 1)
  exact ⟨K,hK⟩

end Reading

section Tests

variable {q : ℕ} {lo hi : ℝ} {V : ℝ × PaidMark n M lo hi → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V]

def ParameterAngularTests (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (B : (z : ℝ × PaidMark n M lo hi) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × PaidMark n M lo hi) → OldLine n → V z →L[ℝ] ℝ)
    (mask : ℝ × PaidMark n M lo hi → OldLine n → ℝ) (ε : ℝ) : Prop :=
  letI : ∀ z, FiniteDimensional ℝ (V z) :=
    fun z => VectorBundle.finiteDimensional ℝ (StressCoordinateModel n) V z
  ∀ (x : M) (p : Icc lo hi) (θ φ : Fin (n/20) → Real.Angle),
  let z₀ : ℝ × PaidMark n M lo hi := (ε,x,θ,p)
  let z₁ : ℝ × PaidMark n M lo hi := (ε,x,φ,p)
  let R₀ := maskedRestriction (B z₀) (row z₀) (mask z₀)
  let R₁ := maskedRestriction (B z₁) (row z₁) (mask z₁)
  let r := electedReadings A (fun _ => accelerationEnergyCoordinates) θ φ
  let J (l₀ l₁ : normalSpace (I := 𝓘(ℝ,E)) f x) :=
    (seed.scalarParameterVariation x R₀ l₀ (fun i => r i 0)).prod
      (seed.scalarParameterVariation x R₁ l₁ (fun i => r i 1))
  (∀ l₀ l₁, l₀ ≠ 0 → l₁ ∉ Submodule.span ℝ {l₀} → Surjective (J l₀ l₁)) ∧
  (θ ≠ φ → ∀ l, l ≠ 0 → Module.finrank ℝ (B z₀).toLinearMap.ker + 2*(n/20)+8 <
    Module.finrank ℝ (J l l).range)

theorem normalMarkedTests_parameter (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (B : (z : ℝ × PaidMark n M lo hi) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × PaidMark n M lo hi) → OldLine n → V z →L[ℝ] ℝ)
    (mask : ℝ × PaidMark n M lo hi → OldLine n → ℝ) (ε : ℝ)
    (h : NormalMarkedTests f seed A B row mask ε) : ParameterAngularTests seed A B row mask ε := by
  letI : ∀ z, FiniteDimensional ℝ (V z) :=
    fun z => VectorBundle.finiteDimensional ℝ (StressCoordinateModel n) V z
  dsimp only [ParameterAngularTests]
  intro x p θ φ
  let mark (t : Fin (n/20) → Real.Angle) : ℝ × PaidMark n M lo hi := (ε,x,t,p)
  let R (t : Fin (n/20) → Real.Angle) := maskedRestriction (B (mark t)) (row (mark t)) (mask (mark t))
  have detect (t : Fin (n/20) → Real.Angle) (l : normalSpace (I := 𝓘(ℝ,E)) f x) (hl : l ≠ 0)
      (w : (B (mark t)).toLinearMap.ker) (hz : ∀ i, R t i w=0) : w=0 := by
    let D := (innerSL ℝ w).toLinearMap.smulRight l
    obtain ⟨H,_,hD,_⟩ := (h x p t).1 D (fun _ => 0)
    have eq : (0 : normalSpace (I := 𝓘(ℝ,E)) f x) = (inner ℝ w w) • l := by
      have he := hD w
      change (∑ i, R t i w • _) = _ at he
      simpa only [hz,zero_smul,Finset.sum_const_zero,D,LinearMap.smulRight_apply,
        ContinuousLinearMap.coe_coe,innerSL_apply_apply] using he
    by_contra hne
    exact (smul_ne_zero (real_inner_self_pos.mpr hne).ne' hl) eq.symm
  constructor
  · intro l₀ l₁ hl hd
    exact seed.distinct_left_parameter_surjective x (R θ) (R φ) (detect θ l₀ hl) (detect φ l₀ hl)
      l₀ l₁ hl hd A θ φ
  · intro hne l hl
    let r := electedReadings A (fun _ => accelerationEnergyCoordinates) θ φ
    have hdim := (h x p θ).2 φ hne l hl
    exact hdim.trans_le (Submodule.finrank_mono
      (seed.joint_range_contains_sphere x (R θ) (R φ) l l (fun i => r i 0) (fun i => r i 1)))

end Tests

end Moving

private local instance normalCoefficientParametersCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section Selected

open scoped AtlasParameterInstances

variable {E M I₀ R U Flag : Type*} [Fintype I₀] [Fintype R] [Fintype U] [Fintype Flag]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] {n q : ℕ}

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

def NativeParameterWindow (f : M → ReferenceAmbient n) (seed : UnitReferenceSeed (E := E) f) {pos : 0<n} (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin) (m : MasterChoices n)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n q → M → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (pulse : Fin q) (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (detector : Fin q → Fin (colors n) → ℝ) : Prop :=
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := 𝓘(ℝ,E)) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := 𝓘(ℝ,E)) b foot continuous_fst
  let G := characterPhysicalFields (Iso := I₀) (z.integerRead axis) (fun j => raw (.inl j))
  let A := CoupledQuint.measuring pos name (upperSiteLabel (p := q) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
  let base (x : M) (i : Fin q) := restoredScalarList pos axis z m name ρ θ raw i x
  let ren := name.trans expandName
  let tag (s : RetainedSite n q) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  ∃ a : ℝ, 0<a ∧ (∀ ε ∈ Ioc 0 a, CoupledQuint.Returns (I := 𝓘(ℝ,E)) pos name (layout m) G θ upperSiteLabel (paidSiteColor (n := n)) d ε
      (solvedScalarFamily A ds base ε)) ∧ ∀ ε, |ε| ≤ a →
    ParameterAngularTests seed z.oldRows
    (coupledPhysicalHeld (n := n) foot σ A ds d base (fundedReceiver name) (paidPulse pulse) δ C detector harm)
    (physicalOptionalReading (n := n) foot σ (fun l => G (.inl (.inl l))))
    (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2)) ε

/-- The parameter tests use the given reference seed and the elected candidate's
original return interval. -/
theorem NativeFourierCandidate.normal_parameter_window (f : M → ReferenceAmbient n) (seed : UnitReferenceSeed (E := E) f)
    {pos : 0<n} (D : NativeInventory 𝓘(ℝ,E) M n pos) (Cdrop : ℕ) {Nmin : Fin 2 → ℕ} (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (cand : NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m) (δ : ℝ) :
    NativeParameterWindow f seed (fundedTorusAxis n) z m (affineGlobalField D.atlas f₀ (D.jetCoordinates t))
      D.name ρ sf θ d ds b g (Fin.last D.beforePulse) lo hi δ C
      (restoredMasterCode z D.name (fundedReceiver D.name) (rowCode code)) := by
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := 𝓘(ℝ,E)) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  obtain ⟨a,ha,hret,hmark⟩ := NativeFourierCandidate.normal_seed_window f seed D Cdrop f₀ t b g
    ρ sf θ sw d ds lo hi C code z m cand δ
  exact ⟨a,ha,hret,fun ε hε => normalMarkedTests_parameter seed z.oldRows _ _ _ ε (hmark ε hε)⟩

theorem NativeFourierCandidate.exists_normal_parameter_window [BoundarylessManifold 𝓘(ℝ,E) M]
    (f : M → ReferenceAmbient n) (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (himm : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x))
    {pos : 0<n} (D : NativeInventory 𝓘(ℝ,E) M n pos) (Cdrop : ℕ) {Nmin : Fin 2 → ℕ} (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (cand : NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m) :
    ∃ (seed : UnitReferenceSeed (E := E) f) (r : ℝ), 0<r ∧
    (∀ a ∈ Metric.closedBall (0 : NormalCoefficientParameters n) r, ∀ i x,
      3 ≤ Module.finrank ℝ (seed.deformed a i x).toLinearMap.range ∧
      (1/2:ℝ)*(∑ j : Fin 4, ‖accelerationColumn (seed.deformed a i x).toLinearMap j‖^2/(residualFrequency j)^2) = 1) ∧
    ∀ δ : ℝ,
    NativeParameterWindow f seed (fundedTorusAxis n) z m (affineGlobalField D.atlas f₀ (D.jetCoordinates t))
      D.name ρ sf θ d ds b g (Fin.last D.beforePulse) lo hi δ C
      (restoredMasterCode z D.name (fundedReceiver D.name) (rowCode code)) := by
  obtain ⟨seed,_⟩ := NativeFourierCandidate.exists_normal_seed_window f hf himm D Cdrop f₀ t b g
    ρ sf θ sw d ds lo hi C code z m cand
  obtain ⟨r,hr,rank⟩ := seed.rank_neighborhood hf himm
  refine ⟨seed,r,hr,fun a ha i x => ⟨rank a ha i x,seed.deformed_energy a i x⟩,?_⟩
  intro δ
  exact NativeFourierCandidate.normal_parameter_window f seed D Cdrop f₀ t b g
    ρ sf θ sw d ds lo hi C code z m cand δ

end Selected

#print axioms UnitReferenceSeed.scalarParameterVariation_hasDerivAt
#print axioms NativeFourierCandidate.normal_parameter_window
#print axioms NativeFourierCandidate.exists_normal_parameter_window

end CriticalEmbedding.Coefficients.FlagStarRows

