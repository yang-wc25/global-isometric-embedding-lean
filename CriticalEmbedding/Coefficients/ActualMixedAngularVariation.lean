import CriticalEmbedding.Coefficients.NormalCoefficientParameters

/-! Along a torus line the derivative of a scalar incidence has three
terms. The marking moves its held-kernel row, its left vector, and its
integer-character reading. Variations fixing all first vector readings
annihilate the first two terms for any derivatives of the moving frame. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Matrix Manifold Stress GlobalEmbedding.Paper Incidence Incidence.OldRows Incidence.OldClassification
open Incidence.FundedBaseline Incidence.MasterGroup Incidence.FundedGraph Incidence.FundedInventory
  Incidence.PhysicalRegister Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding
open scoped ContDiff BigOperators InnerProductSpace Classical

variable {n : ℕ} {E M W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E) M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := E) f)

def integerEnergyValue (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (θ : Fin (n/20) → Real.Angle) (i : OldLine n) :
    FourEnergy := accelerationEnergyCoordinates (fourHarmonicColumn (markedIntegerAngle (A i) θ))

def integerEnergyVelocity (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (θ : Fin (n/20) → Real.Angle)
    (direction : Fin (n/20) → ℝ) (i : OldLine n) : FourEnergy :=
  markedIntegerRate (A i) direction • accelerationEnergyCoordinates (fourHarmonicVelocity (markedIntegerAngle (A i) θ))

def torusLine (θ : Fin (n/20) → Real.Angle) (direction : Fin (n/20) → ℝ) (t : ℝ) : Fin (n/20) → Real.Angle :=
  fun j => θ j + ((t*direction j : ℝ) : Real.Angle)

theorem integerEnergyValue_hasDerivAt (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (θ : Fin (n/20) → Real.Angle) (direction : Fin (n/20) → ℝ) (i : OldLine n) :
    HasDerivAt (fun t => integerEnergyValue A (torusLine θ direction t) i) (integerEnergyVelocity A θ direction i) 0 :=
  character_fourHarmonic_hasDerivAt accelerationEnergyCoordinates (A i) θ direction

theorem torusLine_zero (θ : Fin (n/20) → Real.Angle) (direction : Fin (n/20) → ℝ) : torusLine θ direction 0=θ := by
  funext j
  simp [torusLine]

def UnitReferenceSeed.mixedParameterVariation (x : M) (row rowDot : OldLine n → Module.Dual ℝ W)
    (l leftDot : normalSpace (I := 𝓘(ℝ,E)) f x) (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (θ : Fin (n/20) → Real.Angle) (direction : Fin (n/20) → ℝ) :
    NormalCoefficientParameters n →ₗ[ℝ] Module.Dual ℝ W :=
  seed.scalarParameterVariation x rowDot l (integerEnergyValue A θ) +
    seed.scalarParameterVariation x row leftDot (integerEnergyValue A θ) +
    seed.scalarParameterVariation x row l (integerEnergyVelocity A θ direction)

/-- The dot on the coefficient variation is computed along the original
integer-angle line, in any differentiated frame and projective chart. -/
theorem UnitReferenceSeed.mixedParameterVariation_hasDerivAt (x : M) (row : ℝ → OldLine n → Module.Dual ℝ W)
    (rowDot : OldLine n → Module.Dual ℝ W)
    (l : ℝ → normalSpace (I := 𝓘(ℝ,E)) f x) (leftDot : normalSpace (I := 𝓘(ℝ,E)) f x)
    (hrow : ∀ i w, HasDerivAt (fun t => row t i w) (rowDot i w) 0) (hl : HasDerivAt l leftDot 0)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (θ : Fin (n/20) → Real.Angle) (direction : Fin (n/20) → ℝ)
    (a : NormalCoefficientParameters n) (w : W) :
    HasDerivAt (fun t => seed.scalarParameterVariation x (row t) (l t) (integerEnergyValue A (torusLine θ direction t)) a w)
      (seed.mixedParameterVariation x (row 0) rowDot (l 0) leftDot A θ direction a w) 0 := by
  let H := seed.variationAt x a
  let S := normalSpace (I := 𝓘(ℝ,E)) f x
  have hl' : HasDerivAt (fun t => (l t : ReferenceAmbient n)) (leftDot : ReferenceAmbient n) 0 :=
    S.subtypeL.hasFDerivAt.comp_hasDerivAt 0 hl
  have dv (i : OldLine n) :
      HasDerivAt (fun t => H i (integerEnergyValue A (torusLine θ direction t) i))
        (H i (integerEnergyVelocity A θ direction i)) 0 :=
    (H i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (integerEnergyValue_hasDerivAt A θ direction i)
  simp only [UnitReferenceSeed.mixedParameterVariation, UnitReferenceSeed.scalarParameterVariation,
    LinearMap.add_apply, LinearMap.comp_apply, scalarIncidenceVariation_apply]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  apply ((hrow i w).mul (hl'.inner ℝ (dv i))).congr_deriv
  simp only [torusLine_zero, H]
  ring

theorem detect_of_span (row : OldLine n → Module.Dual ℝ W) (s : Finset (OldLine n))
    (hs : Submodule.span ℝ (Set.range fun i : s => row i.val)=⊤) (w : W) (hw : ∀ i : s, row i.val w=0) : w=0 := by
  let ev : Module.Dual ℝ W →ₗ[ℝ] ℝ := {
    toFun := fun l => l w
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have hspan : Submodule.span ℝ (range fun i : s => row i.val) ≤ ev.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hw i
  by_contra hne
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℝ hne
  have hz : l w = 0 := hspan (by rw [hs]; exact Submodule.mem_top)
  exact one_ne_zero (hl.symm.trans hz)

theorem weighted_extension {ι : Type*} [Fintype ι] (s : Finset ι) (d : s → ℝ) (c : ι → ℝ) :
    (∑ i, c i * (if hi : i ∈ s then d ⟨i,hi⟩ else 0)) = ∑ i : s, c i.val*d i := by
  let g (i : ι) := c i*(if hi : i∈s then d ⟨i,hi⟩ else 0)
  change (∑ i,g i) = _
  calc
    _ = ∑ i ∈ s, g i := (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => by simp [g,hi])).symm
    _ = ∑ i : s, c i.val*d i := by
      rw [← Finset.sum_attach s g]
      apply Finset.sum_congr rfl
      intro i _
      simp [g,i.property]

/-- With every first vector fixed, and hence both moving-frame terms
fixed, the same global finite sphere spray pays an arbitrary second
scalar covector on the held kernel. -/
theorem UnitReferenceSeed.vertical_mixed_lifts (x : M) (row rowDot : OldLine n → Module.Dual ℝ W)
    (l leftDot : normalSpace (I := 𝓘(ℝ,E)) f x) (hl : l ≠ 0)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (θ : Fin (n/20) → Real.Angle) (direction : Fin (n/20) → ℝ)
    (hspan : Submodule.span ℝ (Set.range fun i : varyingTorusRows A direction => row i.val)=⊤)
    (D : Module.Dual ℝ W) :
    ∃ a : NormalCoefficientParameters n,
      (∀ i, seed.variationAt x a i (integerEnergyValue A θ i)=0) ∧
      seed.mixedParameterVariation x row rowDot l leftDot A θ direction a = D := by
  classical
  let s := varyingTorusRows A direction
  obtain ⟨d,hd⟩ := exists_tensor_sum_of_detects (fun i : s => row i.val) (detect_of_span row s hspan) D
  let b (i : OldLine n) := if h : i∈s then d ⟨i,h⟩ else 0
  let v (i : OldLine n) := (b i/‖l‖^2) • l
  have hv (i : OldLine n) : inner ℝ l (v i) = b i := by
    have hnorm : ‖l.val‖ ≠ 0 := norm_ne_zero_iff.mpr (fun hz => hl (Subtype.ext hz))
    change inner ℝ l.val ((b i / ‖l.val‖ ^ 2) • l.val) = b i
    calc
      _ = (b i / ‖l.val‖ ^ 2) * inner ℝ l.val l.val := real_inner_smul_right l.val l.val _
      _ = (b i / ‖l.val‖ ^ 2) * ‖l.val‖ ^ 2 :=
        congrArg (fun s : ℝ => (b i / ‖l.val‖ ^ 2) * s) (real_inner_self_eq_norm_sq l.val)
      _ = b i := div_mul_cancel₀ _ (pow_ne_zero _ hnorm)
  obtain ⟨H,hrad,hfirst,hder⟩ := seed.angular_velocity A x θ direction v
  obtain ⟨a,ha⟩ := seed.variationAt_lifts x H hrad
  have first (i : OldLine n) : seed.variationAt x a i (integerEnergyValue A θ i) = 0 := by
    rw [ha]
    exact congrArg Subtype.val (hfirst i)
  have second (i : OldLine n) : inner ℝ l.val (seed.variationAt x a i (integerEnergyVelocity A θ direction i)) = b i := by
    by_cases hi : i∈s
    · have hh := (H i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (integerEnergyValue_hasDerivAt A θ direction i)
      have he : H i (integerEnergyVelocity A θ direction i) = v i := hh.unique (hder i hi)
      rw [ha,he]
      exact hv i
    · have hz : markedIntegerRate (A i) direction=0 := by
        by_contra hh
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hh⟩)
      simp [integerEnergyVelocity,hz,b,hi]
  refine ⟨a,first,?_⟩
  ext w
  change scalarIncidenceVariation rowDot l.val (integerEnergyValue A θ) (seed.variationAt x a) w +
    scalarIncidenceVariation row leftDot.val (integerEnergyValue A θ) (seed.variationAt x a) w +
    scalarIncidenceVariation row l.val (integerEnergyVelocity A θ direction) (seed.variationAt x a) w = D w
  simp only [scalarIncidenceVariation_apply,first,inner_zero_right,mul_zero,Finset.sum_const_zero,zero_add,second]
  refine Eq.trans ?_ ((weighted_extension s d (fun i => row i w)).trans (hd w))
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [b,hi]

/-- At a nonzero detected angular direction the two scalar incidence
equations have joint surjective parameter derivative on the actual finite
sphere spray, including arbitrary row and left-vector velocity terms. -/
theorem UnitReferenceSeed.full_mixed_parameter_surjective (x : M) (row rowDot : OldLine n → Module.Dual ℝ W)
    (l leftDot : normalSpace (I := 𝓘(ℝ,E)) f x) (hl : l ≠ 0)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (θ : Fin (n/20) → Real.Angle) (direction : Fin (n/20) → ℝ)
    (hspan : Submodule.span ℝ (Set.range fun i : varyingTorusRows A direction => row i.val)=⊤) :
    Surjective ((seed.scalarParameterVariation x row l (integerEnergyValue A θ)).prod
      (seed.mixedParameterVariation x row rowDot l leftDot A θ direction)) := by
  intro target
  let F := seed.scalarParameterVariation x row l (integerEnergyValue A θ)
  let G := seed.mixedParameterVariation x row rowDot l leftDot A θ direction
  have detect (w : W) (hw : ∀ i, row i w=0) : w=0 :=
    detect_of_span row _ hspan w (fun i => hw i.val)
  obtain ⟨d,hd⟩ := exists_tensor_sum_of_detects row detect target.1
  have hr (i) : integerEnergyValue A θ i ≠ 0 :=
    (fourHarmonic_energy_coordinates accelerationEnergyCoordinates).1 _
  choose H hrad hread using fun i => exists_rank_three_scalar_reading
    (seed.normalColumn x).toLinearMap l hl (integerEnergyValue A θ i) (hr i) (seed.normal_rank x) (d i)
  obtain ⟨a,ha⟩ := seed.variationAt_lifts x H (fun i _ => hrad i)
  have hF : F a = target.1 := by
    ext w
    change scalarIncidenceVariation row l.val (integerEnergyValue A θ) (seed.variationAt x a) w=target.1 w
    rw [scalarIncidenceVariation_apply]
    calc
      _ = ∑ i, row i w * d i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ha]
        exact congrArg (fun v : ℝ => row i w * v) (hread i)
      _ = _ := hd w
  obtain ⟨b,hb,hG⟩ := seed.vertical_mixed_lifts x row rowDot l leftDot hl A θ direction hspan (target.2-G a)
  have hz : F b=0 := by
    ext w
    change scalarIncidenceVariation row l.val (integerEnergyValue A θ) (seed.variationAt x b) w=0
    simp only [scalarIncidenceVariation_apply,hb,inner_zero_right,mul_zero,Finset.sum_const_zero]
  refine ⟨a+b,Prod.ext ?_ ?_⟩
  · change F (a+b)=target.1
    rw [map_add,hF,hz,add_zero]
  · change G (a+b)=target.2
    rw [map_add,hG]
    abel

theorem UnitReferenceSeed.mixed_rank (x : M) (row rowDot : OldLine n → Module.Dual ℝ W)
    (l leftDot : normalSpace (I := 𝓘(ℝ,E)) f x) (hl : l ≠ 0)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (θ : Fin (n/20) → Real.Angle) (direction : Fin (n/20) → ℝ)
    (hspan : Submodule.span ℝ (Set.range fun i : varyingTorusRows A direction => row i.val)=⊤) :
    Module.finrank ℝ
      ((seed.scalarParameterVariation x row l (integerEnergyValue A θ)).prod
        (seed.mixedParameterVariation x row rowDot l leftDot A θ direction)).range = 2*Module.finrank ℝ W := by
  rw [LinearMap.range_eq_top.mpr (seed.full_mixed_parameter_surjective x row rowDot l leftDot hl A θ direction hspan),
    finrank_top,Module.finrank_prod,Subspace.dual_finrank_eq,two_mul]

#print axioms UnitReferenceSeed.mixedParameterVariation_hasDerivAt
#print axioms UnitReferenceSeed.full_mixed_parameter_surjective
#print axioms UnitReferenceSeed.mixed_rank

end CriticalEmbedding.Coefficients.FlagStarRows
