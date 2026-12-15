import CriticalEmbedding.Feedback.FreshGramFinite
import CriticalEmbedding.Endpoint.PolynomialMomentSampling

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set MeasureTheory Function CriticalEmbedding.Endpoint
open scoped Topology Classical BigOperators RealInnerProductSpace
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev FreshBasisRows (σ : Type*) [Fintype σ] (p : ℕ) :=
  EuclideanSpace ℝ (PolynomialMomentIndex σ p)

abbrev FreshMomentFeatures (σ : Type*) [Fintype σ] (p : ℕ) := ℝ × FreshBasisRows σ p

def freshMomentFeatures {Θ σ : Type*} [Fintype σ] (x : Θ → σ → ℝ) (p : ℕ) (θ : Θ) :
    FreshMomentFeatures σ p := (1,polynomialMoments (polynomialMomentExponent p) x θ)

variable {Θ σ : Type*} [Fintype σ] {p degree slots : ℕ} (x : Θ → σ → ℝ)
local notation:max "𝕄" z:arg => FreshMomentFeatures σ z
local notation:max "𝒯" z:arg => freshMomentFeatures x z

theorem fresh_features_span [Nonempty Θ] (p : ℕ)
    (lo hi : σ → ℝ) (width : ∀ j, lo j < hi j)
    (innerBox : Set.pi univ (fun j => Ioo (lo j) (hi j)) ⊆ Set.range x) :
    ∀ l : 𝕄 p →L[ℝ] ℝ, (∀ θ, l (𝒯 p θ) = 0) → l = 0 := by
  intro l vanish
  let W := FreshBasisRows σ p
  let rows := polynomialMoments (polynomialMomentExponent p) x
  let f := l.comp (ContinuousLinearMap.inr ℝ ℝ W)
  have relation (θ : Θ) : l (1,0) + f (rows θ) = 0 := by
    change l (1,0) + l (0,rows θ) = 0
    rw [←map_add]
    simp only [show ((1,0) : 𝕄 p) + (0,rows θ) = (1,rows θ) by simp]
    exact vanish θ
  let v := (InnerProductSpace.toDual ℝ W).symm f
  have same : InnerProductSpace.toDual ℝ W v = f := (InnerProductSpace.toDual ℝ W).apply_symm_apply _
  have vac : v = 0 := by
    refine polynomialMoments_faithful_openBox (polynomialMomentExponent p)
      (polynomialMomentExponent_injective p) (polynomialMomentExponent_ne_zero p)
      x lo hi width innerBox v (-l (1,0)) ?_
    intro θ
    rw [real_inner_comm]
    change (InnerProductSpace.toDual ℝ W v) (rows θ) = -l (1,0)
    rw [same]
    linarith [relation θ]
  have gone : f = 0 := by rw [←same,vac,map_zero]
  have mass : l (1,0) = 0 := by
    simpa [gone] using relation (Classical.arbitrary Θ)
  apply ContinuousLinearMap.ext
  rintro ⟨a,b⟩
  change l (a,b) = 0
  have split : ((a,b) : 𝕄 p) = a • (1,0) + (0,b) := by simp
  rw [split,map_add,map_smul,mass,smul_zero,zero_add]
  exact DFunLike.congr_fun gone b

/-- Products of two listed rows require *twice the coordinate precision*,
not a total-degree assumption or a factor from the ambient dimension. -/
theorem fresh_moment_gram_reader (room : p+p ≤ degree)
    (l : 𝕄 p →L[ℝ] ℝ) :
    ∃ G : 𝕄 degree →L[ℝ] 𝕄 p,
      ∀ θ, G (𝒯 degree θ) = l (𝒯 p θ) • 𝒯 p θ := by
  classical
  let I := PolynomialMomentIndex σ p
  let v := EuclideanSpace.basisFun I ℝ
  let e : Option I → 𝕄 p := fun idx => idx.elim (1,0) (fun i => (0,v i))
  let expn : Option I → (σ →₀ ℕ) := fun idx =>
    idx.elim 0 (polynomialMomentExponent p)
  let r := fun (idx : Option I) (θ : Θ) =>
    angularMonomial (expn idx) (x θ)
  have raw (i : Option I) (s : σ) : expn i s ≤ p := by
    cases i with
    | none => exact Nat.zero_le _
    | some j => exact polynomialMomentExponent_le p j s
  have expand (θ : Θ) : 𝒯 p θ = ∑ i, r i θ • e i := by
    let idx : EuclideanSpace ℝ I →L[ℝ] 𝕄 p := ContinuousLinearMap.inr ℝ ℝ _
    let z := polynomialMoments (polynomialMomentExponent p) x θ
    have tail : (∑ i, r (some i) θ • e (some i)) = idx z := by
      calc
        _ = ∑ i, z i • idx (v i) := rfl
        _ = idx (∑ i, z i • v i) := by rw [map_sum]; simp only [map_smul]
        _ = idx z := congrArg idx (v.sum_repr z)
    rw [Fintype.sum_option,tail]
    have zero : r none θ = 1 := angularMonomial_zero _
    rw [zero,one_smul]
    change ((1,z) : 𝕄 p) = (1,0) + (0,z)
    simp
  have pair (i j : Option I) :
      ∃ F : 𝕄 degree →L[ℝ] ℝ, ∀ θ, F (𝒯 degree θ) = r i θ * r j θ := by
    let y := expn i + expn j
    have lim (s : σ) : y s ≤ degree := (Nat.add_le_add (raw i s) (raw j s)).trans room
    have mul (θ : Θ) : r i θ * r j θ = angularMonomial y (x θ) := by
      unfold r y angularMonomial
      rw [← map_mul,MvPolynomial.monomial_mul_monomial,one_mul]
    by_cases hy : y = 0
    · refine ⟨ContinuousLinearMap.fst ℝ _ _,fun θ => ?_⟩
      rw [mul,hy,angularMonomial_zero] <;> rfl
    obtain ⟨a,ha⟩ := exists_polynomialMomentExponent degree y hy lim
    refine ⟨(EuclideanSpace.proj a).comp (ContinuousLinearMap.snd ℝ ℝ _),fun θ => ?_⟩
    rw [mul,←ha] <;> rfl
  choose F eval using pair
  refine ⟨∑ i, ∑ j, (F i j).smulRight (l (e i) • e j),fun θ => ?_⟩
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply,eval]
  rw [expand θ,map_sum,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul,smul_smul,mul_right_comm]


/-- The existing cubature gives the entire Gram matrix exactly.
Its cardinality is not used in the proof. -/
theorem fresh_table_gram_exact [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [CompactSpace Θ] (μ : Measure Θ) [IsProbabilityMeasure μ] (cx : Continuous x)
    (Q : PositiveMomentRule μ (polynomialMoments (polynomialMomentExponent degree) x) slots)
    (room : p+p ≤ degree) (l : 𝕄 p →L[ℝ] ℝ) :
    (∑ j, l (𝒯 p (Q.node j)) • (Q.weight j • 𝒯 p (Q.node j))) =
      ∫ z, l (𝒯 p z) • 𝒯 p z ∂μ := by
  obtain ⟨G,hit⟩ := fresh_moment_gram_reader x room l
  let F := G.comp (ContinuousLinearMap.inr ℝ ℝ (FreshBasisRows σ degree))
  let c := G (1,0)
  let rows := polynomialMoments (polynomialMomentExponent degree) x
  have eq (θ) : l (𝒯 p θ) • 𝒯 p θ = c + F (rows θ) := by
    rw [←hit]
    change G (1,rows θ) = G (1,0) + G (0,rows θ)
    rw [←map_add]
    simp
  have a := Q.affine_exact F c (polynomialMoments_integrable μ _ x cx)
  change (∑ j, Q.weight j • (c + F (rows (Q.node j)))) = ∫ z, c + F (rows z) ∂μ at a
  simp_rw [←eq] at a
  exact Eq.trans (Finset.sum_congr rfl fun j _ => smul_comm _ _ _) a

#print axioms fresh_features_span
#print axioms fresh_moment_gram_reader
#print axioms fresh_table_gram_exact
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
