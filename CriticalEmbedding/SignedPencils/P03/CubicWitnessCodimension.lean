import CriticalEmbedding.SignedPencils.P03.IntrinsicCubicRank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Card

/-!
# The fixed cubic witness on frozen stress rows

For each label use the actual mixed and square readings of the same
stresses. Freezing the two right-vector readings on the terminal plane
costs at most twice its dimension. A nonzero witness annihilates fewer
than the terminal spanning threshold of mixed labels. On the remaining
labels the held erasure hypothesis supplies a basis of square evaluations
on the frozen difference space. The witness equations on those columns
are individually prescribable by row variations in that space.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set

attribute [local instance] Classical.propDecidable

section FrozenRows

variable {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    (W : Submodule K (LinearMap.BilinForm K X)) (P : Submodule K X)

/-- The two rows of mixed readings that are kept fixed on the whole
terminal plane. The order agrees with the marked cubic column. -/
def freezeCubicRows (b : Fin 2 → X) : W →ₗ[K] (Fin 2 → Module.Dual K P) :=
  LinearMap.pi fun ν =>
    { toFun := fun q => ((q : LinearMap.BilinForm K X).flip (b ν)).comp P.subtype
      map_add' := fun q s => by ext p; rfl
      map_smul' := fun t q => by ext p; rfl }

def frozenCubicRows (X₀ : Submodule K W) (u : X) (b : Fin 2 → X) : Submodule K W :=
  (X₀ ⊓ (W.subtype.flip u).ker) ⊓ (freezeCubicRows W P b).ker

theorem frozenCubicRows_mixed (X₀ : Submodule K W) (u : X) (b : Fin 2 → X)
    (q : frozenCubicRows W P X₀ u b) (p : P) (ν : Fin 2) :
    ((q : W) : LinearMap.BilinForm K X) p (b ν) = 0 := by
  have h := congrFun q.property.2 ν
  exact DFunLike.congr_fun h p

theorem finrank_le_frozenCubicRows_add [FiniteDimensional K X]
    (X₀ : Submodule K W) (u : X) (b : Fin 2 → X) :
    finrank K ↥(X₀ ⊓ (W.subtype.flip u).ker : Submodule K W) ≤
      finrank K (frozenCubicRows W P X₀ u b) + 2 * finrank K P := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  let H := X₀ ⊓ (W.subtype.flip u).ker
  let F := freezeCubicRows W P b
  have hsup := (H ⊔ F.ker).finrank_le
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq H F.ker
  have hnull := F.finrank_range_add_finrank_ker
  have hrow : finrank K F.range ≤ 2 * finrank K P := by
    refine F.range.finrank_le.trans_eq ?_
    rw [Module.finrank_pi_fintype,Fin.sum_univ_two,Subspace.dual_finrank_eq,two_mul]
  change finrank K H ≤ finrank K ↥(H ⊓ F.ker : Submodule K W) + 2*finrank K P
  omega

/-- The fixed-direction bound on the first two constraints and the
terminal dimension give the manuscript's difference-space estimate. -/
theorem frozenCubicRows_dimension_budget [FiniteDimensional K X]
    (X₀ : Submodule K W) (u : X) (b : Fin 2 → X) (h r p : ℕ)
    (hrows : h ≤ finrank K ↥(X₀ ⊓ (W.subtype.flip u).ker : Submodule K W) + 3*r)
    (hP : finrank K P ≤ p) :
    h ≤ finrank K (frozenCubicRows W P X₀ u b) + 3*r + 2*p := by
  have hc := finrank_le_frozenCubicRows_add W P X₀ u b
  omega

variable {ι η : Type*}

/-- The full restricted Schur array, ordered in its left and right frames. -/
def restrictedCubicSchur (Q : ι → W) (R : η → X) : P →ₗ[K] (ι → η → K) :=
  LinearMap.pi fun a => LinearMap.pi fun i => ((Q a : LinearMap.BilinForm K X).flip (R i)).comp P.subtype

def mixedCubicScores (Q : ι → W) (b : Fin 2 → X) : P →ₗ[K] ((Fin 2 × ι) → K) :=
  LinearMap.pi fun i => ((Q i.2 : LinearMap.BilinForm K X).flip (b i.1)).comp P.subtype

/-- Projecting the onto restricted Schur map to any two distinct right
basis vectors is onto the entire mixed-score space. -/
theorem mixedCubicScores_surjective (Q : ι → W) (R : η → X) (pick : Fin 2 ↪ η)
    (hschur : Function.Surjective (restrictedCubicSchur W P Q R)) :
    Function.Surjective (mixedCubicScores W P Q (R ∘ pick)) := by
  classical
  intro y
  let extend (a : ι) (i : η) : K := if h : ∃ ν : Fin 2, pick ν = i then y (h.choose,a) else 0
  obtain ⟨p,hp⟩ := hschur extend
  refine ⟨p,?_⟩
  funext i
  have h : ∃ ν : Fin 2, pick ν = pick i.1 := ⟨i.1,rfl⟩
  have he : h.choose = i.1 := pick.injective h.choose_spec
  change restrictedCubicSchur W P Q R p i.2 (pick i.1) = _
  rw [hp]
  simp only [extend,dif_pos h,he]

end FrozenRows

section Erasure

variable {K X J ι : Type*} [Field K] [AddCommGroup X] [Module K X] [Fintype J]
    (W : Submodule K (LinearMap.BilinForm K X)) (P : Submodule K X)

/-- The actual masked square reading on the held forms. -/
def heldCubicSquare (β : J → P) (mask : J → K) (j : J) : Module.Dual K W :=
  mask j • (W.subtype.flip (β j : X)).flip (β j : X)

/-- A label contributes if its mask and its mixed witness vector both survive. -/
def cubicWitnessSurvivors (β : J → P) (mask : J → K)
    (M : P →ₗ[K] ((Fin 2 × ι) → K)) (Λ : ((Fin 2 × ι) → K) →ₗ[K] (ι → K)) :
    Finset J := by
  classical
  exact Finset.univ.filter (fun j => mask j ≠ 0 ∧ Λ (M (β j)) ≠ 0)

theorem cubicWitnessSurvivors_mem (β : J → P) (mask : J → K)
    (M : P →ₗ[K] ((Fin 2 × ι) → K)) (Λ : ((Fin 2 × ι) → K) →ₗ[K] (ι → K)) (j : J)
    (hj : j∈cubicWitnessSurvivors P β mask M Λ) : mask j≠0 ∧ Λ (M (β j))≠0 := by
  classical
  exact (Finset.mem_filter.mp hj).2

/-- Fewer than p directions can kill the nonzero composition Λ M, as
every p labels span the same plane and the mixed map is onto. -/
theorem cubicWitness_killed_card_lt (β : J → P) (M : P →ₗ[K] ((Fin 2 × ι) → K))
    (hM : Function.Surjective M) (Λ : ((Fin 2 × ι) → K) →ₗ[K] (ι → K)) (hΛ : Λ ≠ 0)
    (p : ℕ) (hgeneral : ∀ T : Finset J, T.card = p → span K (β '' (T : Set J)) = ⊤) :
    (Finset.univ.filter (fun j => Λ (M (β j)) = 0)).card < p := by
  classical
  by_contra! h
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq h
  have hker : span K (β '' (T : Set J)) ≤ (Λ.comp M).ker := by
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact (Finset.mem_filter.mp (hT hj)).2
  rw [hgeneral T hcard] at hker
  apply hΛ
  apply LinearMap.ext
  intro x
  obtain ⟨w,rfl⟩ := hM x
  exact hker (show w ∈ (⊤ : Submodule K P) from mem_top)

theorem cubicWitness_survivor_card (β : J → P) (mask : J → K)
    (M : P →ₗ[K] ((Fin 2 × ι) → K)) (hM : Function.Surjective M)
    (Λ : ((Fin 2 × ι) → K) →ₗ[K] (ι → K)) (hΛ : Λ ≠ 0) (p e : ℕ)
    (hgeneral : ∀ T : Finset J, T.card = p → span K (β '' (T : Set J)) = ⊤)
    (hbudget : e + p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card + 1) :
    e ≤ (cubicWitnessSurvivors P β mask M Λ).card := by
  classical
  let active := Finset.univ.filter (fun j => mask j ≠ 0)
  let killed := Finset.univ.filter (fun j => Λ (M (β j)) = 0)
  let V := cubicWitnessSurvivors P β mask M Λ
  have hcov : active ⊆ V ∪ killed := by
    intro j hj
    by_cases h : Λ (M (β j)) = 0
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2,h⟩)
  have hsum := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have hkill : killed.card < p := cubicWitness_killed_card_lt P β M hM Λ hΛ p hgeneral
  change e+p ≤ active.card + 1 at hbudget
  change e ≤ V.card
  omega

/-- Restrictions of the actual held square evaluations span the dual of
any nominated difference space. -/
theorem cubicSquare_span_restrict (β : J → P) (mask : J → K) (V : Submodule K W) (T : Finset J)
    (hfull : span K (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    span K ((fun j => (heldCubicSquare W P β mask j).comp V.subtype) '' (T : Set J)) = ⊤ := by
  letI : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  let f : Module.Dual K W →ₗ[K] Module.Dual K V := V.subtype.dualMap
  have hs : Function.Surjective f := LinearMap.dualMap_surjective_of_injective (f := V.subtype) V.subtype_injective
  have he : (fun j => (heldCubicSquare W P β mask j).comp V.subtype) '' (T : Set J) =
      f '' (heldCubicSquare W P β mask '' (T : Set J)) := by
    rw [Set.image_image]
    rfl
  rw [he,← Submodule.map_span,hfull,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hs

end Erasure

section WitnessCost

variable {K X J ι : Type*} [Field K] [AddCommGroup X] [Module K X]
    [FiniteDimensional K X] [Fintype J] [Fintype ι]
    (W : Submodule K (LinearMap.BilinForm K X)) (P : Submodule K X)

/-- The equations for the fixed projective witness on the original
masked columns. The row array is allowed to move. -/
def cubicWitnessReadout (β : J → P) (mask : J → K) (b : Fin 2 → X)
    (Λ : ((Fin 2 × ι) → K) →ₗ[K] (ι → K)) (Q : ι → W) (j : J) : K :=
  ∑ a, Λ (mixedCubicScores W P Q b (β j)) a * heldCubicSquare W P β mask j (Q a)

/-- On the difference space the mixed scores are frozen. Only the
independently variable rows of square scores enter the equations. -/
def cubicWitnessVariation (β : J → P) (mask : J → K) (V : Submodule K W)
    (w : J → ι → K) : (ι → V) →ₗ[K] (J → K) :=
  LinearMap.pi fun j => ∑ a, w j a • ((heldCubicSquare W P β mask j).comp V.subtype).comp
    (LinearMap.proj a : (ι → V) →ₗ[K] V)

theorem cubicWitnessVariation_apply (β : J → P) (mask : J → K) (V : Submodule K W)
    (w : J → ι → K) (v : ι → V) (j : J) :
    cubicWitnessVariation W P β mask V w v j =
      ∑ a, w j a * heldCubicSquare W P β mask j (v a) := by
  simp [cubicWitnessVariation,LinearMap.sum_apply,smul_eq_mul]

theorem cubicWitnessReadout_add_frozen (β : J → P) (mask : J → K) (X₀ : Submodule K W)
    (u : X) (b : Fin 2 → X) (Λ : ((Fin 2 × ι) → K) →ₗ[K] (ι → K)) (Q : ι → W)
    (v : ι → frozenCubicRows W P X₀ u b) :
    cubicWitnessReadout W P β mask b Λ (fun a => Q a + (v a : W)) =
      cubicWitnessReadout W P β mask b Λ Q +
        cubicWitnessVariation W P β mask (frozenCubicRows W P X₀ u b)
          (fun j => Λ (mixedCubicScores W P Q b (β j))) v := by
  funext j
  have hmix : mixedCubicScores W P (fun a => Q a + (v a : W)) b (β j) =
      mixedCubicScores W P Q b (β j) := by
    funext i
    change (Q i.2 : LinearMap.BilinForm K X) (β j) (b i.1) +
      ((v i.2 : W) : LinearMap.BilinForm K X) (β j) (b i.1) = _
    rw [frozenCubicRows_mixed W P X₀ u b (v i.2) (β j) i.1,add_zero] <;> rfl
  simp only [cubicWitnessReadout,hmix,Pi.add_apply,cubicWitnessVariation_apply,
    map_add,mul_add,Finset.sum_add_distrib]

private theorem independent_score_values_onto {V I : Type*} [AddCommGroup V] [Module K V]
    [Fintype I] (score : I → Module.Dual K V) (hi : LinearIndependent K score) :
    Function.Surjective (LinearMap.pi score) := by
  have hfun : LinearIndependent K (fun i v => score i v) :=
    hi.map' (LinearMap.ltoFun K V K K) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have hspan := span_flip_eq_top_iff_linearIndependent.mpr hfun
  change span K ((LinearMap.pi score).range : Set (I → K)) = ⊤ at hspan
  exact LinearMap.range_eq_top.mp (by simpa only [Submodule.span_eq] using hspan)

/-- Prescribe weighted coordinates in independent linear functionals,
with a possibly different nonzero coefficient in each target coordinate. -/
private theorem weighted_independent_scores_onto {V I A : Type*}
    [AddCommGroup V] [Module K V] [Fintype I] [Fintype A]
    (score : I → Module.Dual K V) (hi : LinearIndependent K score)
    (weight : I → A → K) (hw : ∀ i, weight i ≠ 0) :
    Function.Surjective (fun v : A → V => fun i => ∑ k, weight i k * score i (v k)) := by
  classical
  have hpos (i : I) : ∃ k, weight i k ≠ 0 := by
    by_contra! h
    exact hw i (funext h)
  choose a ha using hpos
  intro target
  have onto := independent_score_values_onto score hi
  choose v hv using fun k : A => onto (fun i => if k=a i then target i/weight i k else 0)
  refine ⟨v,?_⟩
  funext i
  have hval (k : A) : score i (v k)=(if k=a i then target i/weight i k else 0) :=
    congrFun (hv k) i
  change ∑ k, weight i k * score i (v k)=target i
  simp_rw [hval]
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact (mul_comm _ _).trans (div_mul_cancel₀ _ (ha i))

/-- Nonzero witness vectors may use different left entries at different
labels. Independent square evaluations allow all those equations to be
prescribed at once, even for coincident choices of the left entry. -/
theorem cubicWitnessVariation_onto_selected {I : Type*} [Fintype I]
    (β : J → P) (mask : J → K) (V : Submodule K W) (w : J → ι → K) (pick : I → J)
    (hi : LinearIndependent K (fun i => (heldCubicSquare W P β mask (pick i)).comp V.subtype))
    (hw : ∀ i, w (pick i) ≠ 0) :
    Function.Surjective (fun v : ι → V => fun i => cubicWitnessVariation W P β mask V w v (pick i)) := by
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  let score : I → Module.Dual K V := fun i => (heldCubicSquare W P β mask (pick i)).comp V.subtype
  intro target
  obtain ⟨v,hv⟩ := weighted_independent_scores_onto score hi (fun i => w (pick i)) hw target
  refine ⟨v,?_⟩
  funext i
  exact (cubicWitnessVariation_apply W P β mask V w v (pick i)).trans (congrFun hv i)

/-- The independent labels are extracted from the actual finite surviving
set. No independent table of score variations is an input. -/
theorem cubicWitnessVariation_rank (β : J → P) (mask : J → K) (V : Submodule K W)
    (w : J → ι → K) (T : Finset J) (hw : ∀ j ∈ T, w j ≠ 0)
    (hfull : span K (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    finrank K V ≤ finrank K (cubicWitnessVariation W P β mask V w).range := by
  classical
  let scores := fun j => (heldCubicSquare W P β mask j).comp V.subtype
  let s := scores '' (T : Set J)
  have hs : span K s = ⊤ := cubicSquare_span_restrict W P β mask V T hfull
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  letI : Module.Finite K (span K s) := Module.Finite.span_of_finite K (T.finite_toSet.image scores)
  obtain ⟨f,hf,_hfspan,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq K s
  choose pick hp heq using hf
  have hind : LinearIndependent K (fun i => scores (pick i)) := by simpa only [heq] using hi
  let D := Fin (finrank K (span K s))
  let M := cubicWitnessVariation W P β mask V w
  let readings : M.range →ₗ[K] (D → K) := LinearMap.pi fun i =>
    (LinearMap.proj (pick i) : (J → K) →ₗ[K] K).comp M.range.subtype
  have hread : Function.Surjective readings := by
    intro y
    obtain ⟨v,hv⟩ := cubicWitnessVariation_onto_selected W P β mask V w pick hind
      (fun i => hw (pick i) (hp i)) y
    exact ⟨⟨M v,⟨v,rfl⟩⟩,hv⟩
  letI : AddCommGroup M.range := Module.addCommMonoidToAddCommGroup K
  have hdim := readings.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hread,finrank_top] at hdim
  have hle : finrank K (D → K) ≤ finrank K M.range := by omega
  have hspanDim : finrank K (span K s) = finrank K V := calc
    _ = finrank K (⊤ : Submodule K (Module.Dual K V)) :=
      congrArg (fun U : Submodule K (Module.Dual K V) => finrank K U) hs
    _ = finrank K (Module.Dual K V) := finrank_top K _
    _ = finrank K V := by rw [Subspace.dual_finrank_eq]
  have hcoord : finrank K (D → K) = finrank K (span K s) := by
    simp only [D,Module.finrank_fin_fun]
  exact (hcoord.trans hspanDim) ▸ hle

/-- For this particular nonzero witness the affine fibre has codimension
at least the full frozen-row dimension. The terminal assumptions are the
p-direction spanning and active square erasure properties of the held data. -/
theorem fixed_cubic_witness_codimension {η : Type*}
    (β : J → P) (mask : J → K) (X₀ : Submodule K W)
    (u : X) (R : η → X) (pick : Fin 2 ↪ η) (Q : ι → W)
    (hschur : Function.Surjective (restrictedCubicSchur W P Q R))
    (Λ : ((Fin 2 × ι) → K) →ₗ[K] (ι → K)) (hΛ : Λ ≠ 0)
    (p e : ℕ) (hgeneral : ∀ T : Finset J, T.card = p → span K (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span K (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    let b := R ∘ pick
    let V := frozenCubicRows W P X₀ u b
    let w := fun j => Λ (mixedCubicScores W P Q b (β j))
    let M := cubicWitnessVariation W P β mask V w
    finrank K V + finrank K M.ker ≤ finrank K (ι → V) ∧
      ∀ v : ι → V, cubicWitnessReadout W P β mask b Λ (fun a => Q a + (v a : W)) =
        cubicWitnessReadout W P β mask b Λ Q + M v := by
  classical
  let b := R ∘ pick
  let V := frozenCubicRows W P X₀ u b
  let mix := mixedCubicScores W P Q b
  let w := fun j => Λ (mix (β j))
  let M := cubicWitnessVariation W P β mask V w
  let T := cubicWitnessSurvivors P β mask mix Λ
  have honto : Function.Surjective mix := mixedCubicScores_surjective W P Q R pick hschur
  have hcard : e ≤ T.card := cubicWitness_survivor_card P β mask mix honto Λ hΛ p e hgeneral hbudget
  obtain ⟨S,hST,hS⟩ := Finset.exists_subset_card_eq hcard
  have hgood (j) (hj : j ∈ S) : mask j ≠ 0 ∧ w j ≠ 0 :=
    cubicWitnessSurvivors_mem P β mask mix Λ j (hST hj)
  have hs := herase S hS fun j hj => (hgood j hj).1
  have hrank := cubicWitnessVariation_rank W P β mask V w S (fun j hj => (hgood j hj).2) hs
  letI : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  have hnull := M.finrank_range_add_finrank_ker
  change finrank K V ≤ finrank K M.range at hrank
  refine ⟨?_,cubicWitnessReadout_add_frozen W P β mask X₀ u b Λ Q⟩
  change finrank K V + finrank K M.ker ≤ finrank K (ι → V)
  omega

/-- Inserting one quadratic-row component identifies a dual witness on
the full table with the matrix applied to the mixed vector in the paper. -/
private def insertWitnessRow (a : ι) : ((Fin 2 × ι) → K) →ₗ[K] (CubicRow ι → K) where
  toFun x i := if i.2.2 = a then x (i.1,i.2.1) else 0
  map_add' x y := by funext i; by_cases hi : i.2.2 = a <;> simp [hi]
  map_smul' t x := by funext i; by_cases hi : i.2.2 = a <;> simp [hi]

private def matrixOfCubicWitness (f : Module.Dual K (CubicRow ι → K)) :
    ((Fin 2 × ι) → K) →ₗ[K] (ι → K) := LinearMap.pi fun a => f.comp (insertWitnessRow a)

private theorem matrixOfCubicWitness_ne_zero (f : Module.Dual K (CubicRow ι → K)) (hf : f ≠ 0) :
    matrixOfCubicWitness f ≠ 0 := by
  classical
  intro h
  apply hf
  apply LinearMap.ext
  intro x
  let v (a : ι) (k : Fin 2 × ι) := x (k.1,k.2,a)
  have he : ∑ a, insertWitnessRow (K := K) a (v a) = x := by
    funext i
    simp [Finset.sum_apply,insertWitnessRow,v]
  have hz (a : ι) : f (insertWitnessRow a (v a)) = 0 := congrFun (DFunLike.congr_fun h (v a)) a
  change f x = 0
  rw [← he,map_sum]
  exact Finset.sum_eq_zero fun a _ => hz a

/-- Actual masked columns on arbitrary real or complex stresses. -/
def stressCubicColumn (β : J → P) (mask : J → K) (b : Fin 2 → X) (Q : ι → W) (j : J) :
    CubicRow ι → K := fun i => mask j *
      ((Q i.2.1 : LinearMap.BilinForm K X) (β j) (b i.1) * (Q i.2.2 : LinearMap.BilinForm K X) (β j) (β j))

private theorem witness_applied_stressCubicColumn (β : J → P) (mask : J → K) (b : Fin 2 → X)
    (Q : ι → W) (f : Module.Dual K (CubicRow ι → K)) (j : J) :
    f (stressCubicColumn W P β mask b Q j) =
      cubicWitnessReadout W P β mask b (matrixOfCubicWitness f) Q j := by
  classical
  let v := mixedCubicScores W P Q b (β j)
  let sq (a : ι) := heldCubicSquare W P β mask j (Q a)
  have hcol : stressCubicColumn W P β mask b Q j = ∑ a, sq a • insertWitnessRow a v := by
    funext i
    simp [stressCubicColumn,Finset.sum_apply,insertWitnessRow,v,sq,mixedCubicScores,heldCubicSquare,
      mul_ite,mul_comm,mul_left_comm,mul_assoc]
  rw [hcol,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul]
  exact mul_comm _ _

/-- A deficient table produces a nonzero matrix witness on its actual
mixed scores. No witness matrix or independently evaluated column occurs
among the assumptions. -/
theorem exists_matrixWitness_of_bad_stressCubicColumn (β : J → P) (mask : J → K)
    (b : Fin 2 → X) (Q : ι → W) (hbad : span K (range (stressCubicColumn W P β mask b Q)) ≠ ⊤) :
    ∃ Λ : ((Fin 2 × ι) → K) →ₗ[K] (ι → K),
      Λ ≠ 0 ∧ cubicWitnessReadout W P β mask b Λ Q = 0 := by
  classical
  let U := span K (range (stressCubicColumn W P β mask b Q))
  obtain ⟨f,hf,hker⟩ := U.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hbad)
  refine ⟨matrixOfCubicWitness f,matrixOfCubicWitness_ne_zero f hf,?_⟩
  funext j
  rw [← witness_applied_stressCubicColumn]
  exact hker (subset_span ⟨j,rfl⟩)

/-- Varying rows through the initial failing frame yields an actual
linear kernel for its elected witness, with the full codimension cost. -/
theorem bad_cubic_frozen_fiber_codimension {η : Type*}
    (β : J → P) (mask : J → K) (X₀ : Submodule K W) (u : X)
    (R : η → X) (pick : Fin 2 ↪ η) (Q : ι → W)
    (hschur : Function.Surjective (restrictedCubicSchur W P Q R))
    (p e : ℕ) (hgeneral : ∀ T : Finset J, T.card = p → span K (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span K (heldCubicSquare W P β mask '' (T : Set J)) = ⊤)
    (hbad : span K (range (stressCubicColumn W P β mask (R ∘ pick) Q)) ≠ ⊤) :
    let b := R ∘ pick
    let V := frozenCubicRows W P X₀ u b
    ∃ Λ : ((Fin 2 × ι) → K) →ₗ[K] (ι → K), Λ ≠ 0 ∧
      let M := cubicWitnessVariation W P β mask V (fun j => Λ (mixedCubicScores W P Q b (β j)))
      finrank K V + finrank K M.ker ≤ finrank K (ι → V) ∧
      ∀ v : ι → V, cubicWitnessReadout W P β mask b Λ (fun a => Q a + (v a : W)) = 0 ↔
        v ∈ M.ker := by
  obtain ⟨Λ,hΛ,hzero⟩ := exists_matrixWitness_of_bad_stressCubicColumn W P β mask (R ∘ pick) Q hbad
  obtain ⟨hcost,he⟩ := fixed_cubic_witness_codimension W P β mask X₀ u R pick Q hschur Λ hΛ
    p e hgeneral hbudget herase
  refine ⟨Λ,hΛ,hcost,?_⟩
  intro v
  rw [he v,hzero,zero_add] <;> rfl

/-- The Schur normal restricted to the terminal plane at the original
pencil and covector. -/
def intrinsicTerminalSchur {E : Type*} [AddCommGroup E] [Module K E]
    (C : W →ₗ[K] E) (u : X) : P →ₗ[K]
      (SignedPencilScratch.leftAt W C u →ₗ[K] Module.Dual K (SignedPencilScratch.rightAt W C u)) where
  toFun p := SignedPencilScratch.schurAt W C u p
  map_add' p q := by
    ext a b
    let T := SignedPencilScratch.kernelForm W C (a : C.ker)
    change T ((p : X)+(q : X)) (b : X)=T (p : X) (b : X)+T (q : X) (b : X)
    rw [map_add,LinearMap.add_apply]
  map_smul' t p := by
    ext a b
    let T := SignedPencilScratch.kernelForm W C (a : C.ker)
    change T (t • (p : X)) (b : X)=t • T (p : X) (b : X)
    rw [map_smul,LinearMap.smul_apply]

theorem restrictedCubicSchur_onto_of_intrinsic {E η : Type*} [AddCommGroup E] [Module K E]
    (C : W →ₗ[K] E) (u : X) (L : Basis ι K (SignedPencilScratch.leftAt W C u))
    (R : Basis η K (SignedPencilScratch.rightAt W C u))
    (h : Function.Surjective (intrinsicTerminalSchur W P C u)) :
    Function.Surjective (restrictedCubicSchur W P (fun a => ((L a : C.ker) : W))
      (fun t => (R t : X))) := by
  let e : (SignedPencilScratch.leftAt W C u →ₗ[K] Module.Dual K (SignedPencilScratch.rightAt W C u))
      ≃ₗ[K] (ι → η → K) := (L.constr K).symm.trans (LinearEquiv.piCongrRight fun _ => (R.constr K).symm)
  exact e.surjective.comp h

/-- The frozen-fibre bound for bases of the actual two kernels, with the
onto condition on the intrinsic restricted Schur normal. -/
theorem held_cubic_frozen_fiber_codimension {E η : Type*} [AddCommGroup E] [Module K E]
    (C : W →ₗ[K] E) (u : X)
    (L : Basis ι K (SignedPencilScratch.leftAt W C u))
    (R : Basis η K (SignedPencilScratch.rightAt W C u)) (pick : Fin 2 ↪ η)
    (hschur : Function.Surjective (intrinsicTerminalSchur W P C u))
    (β : J → P) (mask : J → K) (X₀ : Submodule K W)
    (p e : ℕ) (hgeneral : ∀ T : Finset J, T.card = p → span K (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span K (heldCubicSquare W P β mask '' (T : Set J)) = ⊤)
    (hbad : span K (range (stressCubicColumn W P β mask (fun ν => (R (pick ν) : X))
      (fun a => ((L a : C.ker) : W)))) ≠ ⊤) :
    let b := fun ν => (R (pick ν) : X)
    let Q := fun a => ((L a : C.ker) : W)
    let V := frozenCubicRows W P X₀ u b
    ∃ Λ : ((Fin 2 × ι) → K) →ₗ[K] (ι → K), Λ ≠ 0 ∧
      let M := cubicWitnessVariation W P β mask V (fun j => Λ (mixedCubicScores W P Q b (β j)))
      finrank K V + finrank K M.ker ≤ finrank K (ι → V) ∧ ∀ v : ι → V,
        cubicWitnessReadout W P β mask b Λ (fun a => Q a + (v a : W)) = 0 ↔ v ∈ M.ker :=
  bad_cubic_frozen_fiber_codimension W P β mask X₀ u (fun t => (R t : X)) pick
    (fun a => ((L a : C.ker) : W)) (restrictedCubicSchur_onto_of_intrinsic W P C u L R hschur)
    p e hgeneral hbudget herase hbad

end WitnessCost

end CriticalEmbedding.SignedPencils.P03
