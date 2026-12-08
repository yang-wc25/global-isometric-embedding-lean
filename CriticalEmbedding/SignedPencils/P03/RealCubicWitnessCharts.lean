import CriticalEmbedding.SignedPencils.P03.CubicWitnessCharts
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Finite real charts for the frozen cubic failure

Real columns give a real projective annihilator. Choose a basis of the
frozen stress dual from surviving discrete square scores. In those
coordinates the equation at the ith selected label involves only the
ith square score of each left row. A nonzero entry of the witness thus
solves one real coordinate at each label by scalar division. The
choices of witness pivot, labels and solved entries are all finite.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Module Submodule Set
open scoped ContDiff TensorProduct

attribute [local instance] Classical.propDecidable

abbrev RealWitnessSpace (r : ℕ) := ((Fin 2 × Fin r) → ℝ) →ₗ[ℝ] (Fin r → ℝ)
abbrev RealRowCoordinates (V : Type*) [AddCommGroup V] [Module ℝ V] := Fin (finrank ℝ V) → ℝ

def realRowCoordinates (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    V ≃ₗ[ℝ] RealRowCoordinates V := (finBasis ℝ V).equivFun

theorem realWitnessSpace_finrank (r : ℕ) : finrank ℝ (RealWitnessSpace r) = 2*r*r := by
  change finrank ℝ (((Fin 2 × Fin r) → ℝ) →ₗ[ℝ] (Fin r → ℝ)) = _
  rw [← ((Pi.basisFun ℝ (Fin 2 × Fin r)).constr (M' := Fin r → ℝ) ℝ).finrank_eq]
  simp [Module.finrank_pi_fintype,Nat.mul_assoc]

section RealProjective

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

def realCoordinatePivot (t : Fin (finrank ℝ H)) : CubicWitnessPivot H ℝ where
  read := (finBasis ℝ H).coord t
  center := finBasis ℝ H t
  normalized := by simp

def realWitnessParameter (p : CubicWitnessPivot H ℝ) (t : RealRowCoordinates p.read.ker) : H :=
  p.chart ((realRowCoordinates p.read.ker).symm t)

private theorem realWitnessParameter_smooth (p : CubicWitnessPivot H ℝ) (f : Module.Dual ℝ H) :
    ContDiff ℝ ∞ (fun t => f (realWitnessParameter p t)) := by
  let D := ((f.comp p.read.ker.subtype).comp (realRowCoordinates p.read.ker).symm.toLinearMap).toContinuousLinearMap
  have h : (fun t => f (realWitnessParameter p t)) = fun t => f p.center + D t :=
    funext fun t => map_add f _ _
  rw [h]
  exact contDiff_const.add D.contDiff

private theorem every_real_witness_in_chart (z : H) (hz : z ≠ 0) :
    ∃ (i : Fin (finrank ℝ H)) (t : RealRowCoordinates (realCoordinatePivot (H := H) i).read.ker),
      (realCoordinatePivot i).read z ≠ 0 ∧
      realWitnessParameter (realCoordinatePivot i) t = (realCoordinatePivot i).normalize z := by
  classical
  have hi : ∃ i, (finBasis ℝ H).coord i z ≠ 0 := by
    by_contra! he
    apply hz
    apply (realRowCoordinates H).injective
    exact funext fun i => (he i).trans (by simp)
  obtain ⟨i,hi⟩ := hi
  let p := realCoordinatePivot (H := H) i
  obtain ⟨v,hv,_⟩ := p.chart_unique (p.normalize z) (p.normalize_read z hi)
  exact ⟨i,realRowCoordinates p.read.ker v,hi,by
    change p.chart ((realRowCoordinates p.read.ker).symm (realRowCoordinates p.read.ker v)) = _
    rwa [LinearEquiv.symm_apply_apply]⟩

end RealProjective

private local instance realFrozenRowAddGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    {W : Submodule ℝ (LinearMap.BilinForm ℝ X)} (V : Submodule ℝ W) : AddCommGroup V :=
  Module.addCommMonoidToAddCommGroup ℝ

section SquareBasis

variable {X J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype J]
    {r : ℕ} (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (β : J → P) (mask : J → ℝ) (V : Submodule ℝ W)

private def realSquare (j : J) : Module.Dual ℝ V := (heldCubicSquare W P β mask j).comp V.subtype

private theorem realSquareBasis_on_survivors
    (mix : P →ₗ[ℝ] ((Fin 2 × Fin r) → ℝ)) (hM : Function.Surjective mix)
    (Λ : RealWitnessSpace r) (hΛ : Λ ≠ 0) (p e : ℕ)
    (hgeneral : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    ∃ labels : Fin (finrank ℝ V) → J,
      LinearIndependent ℝ (fun i => realSquare W P β mask V (labels i)) ∧
      ∀ i, Λ (mix (β (labels i))) ≠ 0 := by
  classical
  let T := cubicWitnessSurvivors P β mask mix Λ
  have hcard := cubicWitness_survivor_card P β mask mix hM Λ hΛ p e hgeneral hbudget
  obtain ⟨S,hST,hS⟩ := Finset.exists_subset_card_eq hcard
  have hgood (j) (hj : j ∈ S) : mask j ≠ 0 ∧ Λ (mix (β j)) ≠ 0 :=
    cubicWitnessSurvivors_mem P β mask mix Λ j (hST hj)
  let s := realSquare W P β mask V '' (S : Set J)
  have hs : span ℝ s = ⊤ := cubicSquare_span_restrict W P β mask V S
    (herase S hS (fun j hj => (hgood j hj).1))
  letI : Module.Finite ℝ (span ℝ s) :=
    Module.Finite.span_of_finite ℝ (S.finite_toSet.image (realSquare W P β mask V))
  obtain ⟨f,hf,_,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ s
  choose q hq heq using hf
  have hd : finrank ℝ V = finrank ℝ (span ℝ s) := Eq.symm <| calc
    _ = finrank ℝ (⊤ : Submodule ℝ (Module.Dual ℝ V)) :=
      congrArg (fun U : Submodule ℝ (Module.Dual ℝ V) => finrank ℝ U) hs
    _ = finrank ℝ (Module.Dual ℝ V) := finrank_top ℝ _
    _ = finrank ℝ V := by rw [Subspace.dual_finrank_eq]
  let eqv := finCongr hd
  refine ⟨q ∘ eqv,?_,fun i => (hgood _ (hq (eqv i))).2⟩
  simpa only [Function.comp_def,heq] using hi.comp eqv eqv.injective

private def scoreCoordinates (labels : Fin (finrank ℝ V) → J)
    (hi : LinearIndependent ℝ (fun i => realSquare W P β mask V (labels i))) :
    V ≃ₗ[ℝ] (Fin (finrank ℝ V) → ℝ) := by
  let f := fun i => realSquare W P β mask V (labels i)
  have hf : LinearIndependent ℝ (fun i v => f i v) :=
    hi.map' (LinearMap.ltoFun ℝ V ℝ ℝ) (LinearMap.ker_eq_bot.mpr DFunLike.coe_injective)
  have h := span_flip_eq_top_iff_linearIndependent.mpr hf
  change span ℝ ((LinearMap.pi f).range : Set (Fin (finrank ℝ V) → ℝ)) = ⊤ at h
  have hsur := LinearMap.range_eq_top.mp (show (LinearMap.pi f).range = ⊤ by
    simpa only [Submodule.span_eq] using h)
  have hdim : finrank ℝ V = finrank ℝ (Fin (finrank ℝ V) → ℝ) := by
    rw [Module.finrank_fin_fun]
  exact LinearEquiv.ofBijective (LinearMap.pi f)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsur,hsur⟩

private theorem scoreCoordinates_apply (labels : Fin (finrank ℝ V) → J)
    (hi : LinearIndependent ℝ (fun i => realSquare W P β mask V (labels i)))
    (v : V) (i : Fin (finrank ℝ V)) :
    scoreCoordinates W P β mask V labels hi v i = heldCubicSquare W P β mask (labels i) (v : W) :=
  rfl

end SquareBasis

section RealRowSolution

variable {r d : ℕ}

abbrev UnsolvedRealRows (a : Fin d → Fin r) := {k : Fin d × Fin r // k.2 ≠ a k.1}

private theorem unsolvedRealRows_card (a : Fin d → Fin r) :
    Fintype.card (UnsolvedRealRows a) + d = r*d := by
  let eqv : {k : Fin d × Fin r // k.2 = a k.1} ≃ Fin d :=
    { toFun := fun k => k.val.1
      invFun := fun i => ⟨(i,a i),rfl⟩
      left_inv := fun k => Subtype.ext (Prod.ext rfl k.property.symm)
      right_inv := fun _ => rfl }
  have hc : Fintype.card {k : Fin d × Fin r // k.2 = a k.1} = d :=
    (Fintype.card_congr eqv).trans (Fintype.card_fin d)
  have hle : d ≤ d*r := by
    have h := Fintype.card_le_of_injective (fun k : {k : Fin d × Fin r // k.2 = a k.1} => k.val)
      Subtype.val_injective
    simpa only [hc,Fintype.card_prod,Fintype.card_fin] using h
  change Fintype.card {k : Fin d × Fin r // ¬ k.2 = a k.1} + d = _
  rw [Fintype.card_subtype_compl,hc,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.mul_comm r d]
  omega

/-- All nonsolved entries in column i are direct coordinates. The missing
entry is determined by that label's one real scalar equation. -/
def solveRealRows (a : Fin d → Fin r) (w : Fin d → Fin r → ℝ) (c : Fin d → ℝ)
    (t : UnsolvedRealRows a → ℝ) (k : Fin r) (i : Fin d) : ℝ :=
  if ha : k = a i then
    -(c i + ∑ l : {l : Fin r // l ≠ a i}, w i l.val * t ⟨(i,l.val),l.property⟩) / w i (a i)
  else t ⟨(i,k),ha⟩

private theorem solveRealRows_recovers (a : Fin d → Fin r) (w : Fin d → Fin r → ℝ)
    (c : Fin d → ℝ) (x : Fin r → Fin d → ℝ) (hw : ∀ i, w i (a i) ≠ 0)
    (hx : ∀ i, c i + ∑ k, w i k * x k i = 0) :
    solveRealRows a w c (fun k => x k.val.2 k.val.1) = x := by
  funext k i
  by_cases hk : k = a i
  · subst k
    rw [solveRealRows,dif_pos rfl]
    have hi := hx i
    have hsum : ∑ k : Fin r, w i k * x k i =
        w i (a i) * x (a i) i + ∑ k : {k : Fin r // k ≠ a i}, w i k.val * x k.val i := by
      calc
        _ = w i (a i) * x (a i) i + ∑ k ∈ ({a i}ᶜ : Finset (Fin r)), w i k * x k i :=
          Fintype.sum_eq_add_sum_compl (a i) (fun k => w i k * x k i)
        _ = _ := congrArg (w i (a i) * x (a i) i + ·)
          (Finset.sum_subtype ({a i}ᶜ : Finset (Fin r))
            (fun k => show k ∈ ({a i}ᶜ : Finset (Fin r)) ↔ k ≠ a i by simp)
            (fun k => w i k * x k i))
    rw [hsum] at hi
    apply (div_eq_iff (hw i)).mpr
    linarith only [hi,mul_comm (w i (a i)) (x (a i) i)]
  · simp [solveRealRows,hk]

end RealRowSolution

section FiniteCharts

variable {X J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype J]
    {r : ℕ} (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (β : J → P) (mask : J → ℝ) (V : Submodule ℝ W)

private abbrev PivotData (r d n : ℕ) (J : Type*) := Fin n × (Fin d → J) × (Fin d → Fin r)

abbrev RealFrozenPivot (r : ℕ) := {k : PivotData r (finrank ℝ V) (finrank ℝ (RealWitnessSpace r)) J //
  LinearIndependent ℝ (fun i => realSquare W P β mask V (k.2.1 i))}

variable (b : Fin 2 → X) (Q : Fin r → W)

private def labelWitnessWeight (j : J) (k : Fin r) : Module.Dual ℝ (RealWitnessSpace r) where
  toFun Λ := Λ (mixedCubicScores W P Q b (β j)) k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def labelWitnessOffset (j : J) : Module.Dual ℝ (RealWitnessSpace r) where
  toFun Λ := cubicWitnessReadout W P β mask b Λ Q j
  map_add' f g := by simp [cubicWitnessReadout,add_mul,Finset.sum_add_distrib]
  map_smul' s f := by simp [cubicWitnessReadout,Finset.mul_sum,mul_assoc]

private abbrev RealPivotSource (k : RealFrozenPivot W P β mask V r) :=
  RealRowCoordinates (realCoordinatePivot (H := RealWitnessSpace r) k.val.1).read.ker ×
    (UnsolvedRealRows k.val.2.2 → ℝ)

private def pivotWeights (k : RealFrozenPivot W P β mask V r) (ts : RealPivotSource W P β mask V k)
    (i : Fin (finrank ℝ V)) (j : Fin r) : ℝ :=
  labelWitnessWeight W P β b Q (k.val.2.1 i) j
    (realWitnessParameter (realCoordinatePivot k.val.1) ts.1)

private def pivotOffsets (k : RealFrozenPivot W P β mask V r) (ts : RealPivotSource W P β mask V k)
    (i : Fin (finrank ℝ V)) : ℝ :=
  labelWitnessOffset W P β mask b Q (k.val.2.1 i)
    (realWitnessParameter (realCoordinatePivot k.val.1) ts.1)

private def pivotDomain (k : RealFrozenPivot W P β mask V r) : Set (RealPivotSource W P β mask V k) :=
  {ts | ∀ i, pivotWeights W P β mask V b Q k ts i (k.val.2.2 i) ≠ 0}

private def pivotLift (k : RealFrozenPivot W P β mask V r) (ts : RealPivotSource W P β mask V k) :
    RealRowCoordinates (Fin r → V) :=
  let e := scoreCoordinates W P β mask V k.val.2.1 k.property
  let x := solveRealRows k.val.2.2 (pivotWeights W P β mask V b Q k ts)
    (pivotOffsets W P β mask V b Q k ts) ts.2
  realRowCoordinates (Fin r → V) (fun a => e.symm (x a))

private theorem pivotWeights_smooth (k : RealFrozenPivot W P β mask V r)
    (i : Fin (finrank ℝ V)) (j : Fin r) :
    ContDiff ℝ ∞ (fun ts => pivotWeights W P β mask V b Q k ts i j) :=
  (realWitnessParameter_smooth (realCoordinatePivot k.val.1)
    (labelWitnessWeight W P β b Q (k.val.2.1 i) j)).comp contDiff_fst

private theorem pivotOffsets_smooth (k : RealFrozenPivot W P β mask V r) (i : Fin (finrank ℝ V)) :
    ContDiff ℝ ∞ (fun ts => pivotOffsets W P β mask V b Q k ts i) :=
  (realWitnessParameter_smooth (realCoordinatePivot k.val.1)
    (labelWitnessOffset W P β mask b Q (k.val.2.1 i))).comp contDiff_fst

private theorem isOpen_realPivotDomain (k : RealFrozenPivot W P β mask V r) :
    IsOpen (pivotDomain W P β mask V b Q k) := by
  have he : pivotDomain W P β mask V b Q k = ⋂ i,
      {ts | pivotWeights W P β mask V b Q k ts i (k.val.2.2 i) ≠ 0} := by
    ext ts
    simp [pivotDomain]
  rw [he]
  exact isOpen_iInter_of_finite (fun i => isOpen_compl_singleton.preimage
    (pivotWeights_smooth W P β mask V b Q k i (k.val.2.2 i)).continuous)

private theorem contDiffOn_realPivotLift (k : RealFrozenPivot W P β mask V r) :
    ContDiffOn ℝ ∞ (pivotLift W P β mask V b Q k) (pivotDomain W P β mask V b Q k) := by
  classical
  let π := k.val.2.2
  let U := pivotDomain W P β mask V b Q k
  let h := pivotWeights W P β mask V b Q k
  let c := pivotOffsets W P β mask V b Q k
  let x := fun t : RealPivotSource W P β mask V k => solveRealRows π (h t) (c t) t.2
  have hcoord (j : UnsolvedRealRows π) :
      ContDiff ℝ ∞ (fun t : RealPivotSource W P β mask V k => t.2 j) := by fun_prop
  have hs : ContDiffOn ℝ ∞ x U := by
    apply contDiffOn_pi.mpr
    intro a
    apply contDiffOn_pi.mpr
    intro i
    by_cases ha : a = π i
    · subst a
      simp only [x,solveRealRows,dif_pos rfl]
      have hsum : ContDiff ℝ ∞ (fun t : RealPivotSource W P β mask V k =>
          ∑ l : {l : Fin r // l ≠ π i}, h t i l.val * t.2 ⟨(i,l.val),l.property⟩) :=
        ContDiff.sum fun l _ => (pivotWeights_smooth W P β mask V b Q k i l.val).mul
          (hcoord ⟨(i,l.val),l.property⟩)
      exact ((pivotOffsets_smooth W P β mask V b Q k i).add hsum).neg.contDiffOn.div
        (pivotWeights_smooth W P β mask V b Q k i (π i)).contDiffOn (fun t ht => ht i)
    · simp only [x,solveRealRows,dif_neg ha]
      exact (hcoord ⟨(i,a),ha⟩).contDiffOn
  let e := scoreCoordinates W P β mask V k.val.2.1 k.property
  let decode : (Fin r → Fin (finrank ℝ V) → ℝ) →L[ℝ] RealRowCoordinates (Fin r → V) :=
    ((realRowCoordinates (Fin r → V)).toLinearMap.comp
      (LinearEquiv.piCongrRight (fun _ : Fin r => e.symm)).toLinearMap).toContinuousLinearMap
  exact decode.contDiff.comp_contDiffOn hs

private theorem realPivotSource_dim (k : RealFrozenPivot W P β mask V r) :
    finrank ℝ (RealPivotSource W P β mask V k) + finrank ℝ V + 1 = 2*r*r+r*finrank ℝ V := by
  let p := realCoordinatePivot (H := RealWitnessSpace r) k.val.1
  have hw := p.finrank_kernel_add_one
  rw [realWitnessSpace_finrank] at hw
  have hfree := unsolvedRealRows_card k.val.2.2
  change finrank ℝ (RealRowCoordinates p.read.ker × (UnsolvedRealRows k.val.2.2 → ℝ)) + _ + _ = _
  rw [Module.finrank_prod,← (realRowCoordinates p.read.ker).finrank_eq,Module.finrank_pi]
  omega

private def pivotCoversRow (v : Fin r → V) : Prop :=
  ∃ (k : RealFrozenPivot W P β mask V r) (t : RealPivotSource W P β mask V k),
    t ∈ pivotDomain W P β mask V b Q k ∧
    pivotLift W P β mask V b Q k t = realRowCoordinates (Fin r → V) v

private theorem coveredRow_fixed_image (v : Fin r → V)
    (h : pivotCoversRow W P β mask V b Q v) :
    let A (k : RealFrozenPivot W P β mask V r) := RealPivotSource W P β mask V k
    let N (k : RealFrozenPivot W P β mask V r) := (realRowCoordinates (A k)).symm.toContinuousLinearEquiv
    ∃ k, realRowCoordinates (Fin r → V) v ∈ (pivotLift W P β mask V b Q k ∘ N k) ''
      (N k ⁻¹' pivotDomain W P β mask V b Q k) := by
  let N (k : RealFrozenPivot W P β mask V r) :=
    (realRowCoordinates (RealPivotSource W P β mask V k)).symm.toContinuousLinearEquiv
  obtain ⟨k,t,hU,ht⟩ := h
  refine ⟨k,(N k).symm t,?_,?_⟩
  · change N k ((N k).symm t) ∈ pivotDomain W P β mask V b Q k
    rwa [(N k).apply_symm_apply]
  · change pivotLift W P β mask V b Q k (N k ((N k).symm t)) = _
    rw [(N k).apply_symm_apply]
    exact ht

end FiniteCharts

section RealCover

variable {X J η : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype J]
    {r : ℕ} (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (β : J → P) (mask : J → ℝ) (X₀ : Submodule ℝ W) (u : X)
    (R : η → X) (pick : Fin 2 ↪ η) (Q : Fin r → W)

private theorem deficient_sample_in_real_pivot (b : Fin 2 → X)
    (hmix : Function.Surjective (mixedCubicScores W P Q b))
    (p e : ℕ) (hgeneral : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤)
    (v : Fin r → frozenCubicRows W P X₀ u b)
    (hv : span ℝ (range (stressCubicColumn W P β mask b (fun a => Q a + (v a : W)))) ≠ ⊤) :
    pivotCoversRow W P β mask (frozenCubicRows W P X₀ u b) b Q v := by
  classical
  let V := frozenCubicRows W P X₀ u b
  let I := RealFrozenPivot W P β mask V r
  let A (k : I) := RealPivotSource W P β mask V k
  let U (k : I) := pivotDomain W P β mask V b Q k
  let f (k : I) := pivotLift W P β mask V b Q k
  let Q' := fun a => Q a + (v a : W)
  obtain ⟨Λ,hΛ,hzero⟩ := exists_matrixWitness_of_bad_stressCubicColumn W P β mask b Q' hv
  obtain ⟨k₀,t,ht,hrec⟩ := every_real_witness_in_chart Λ hΛ
  let pr := realCoordinatePivot (H := RealWitnessSpace r) k₀
  let Λ' := pr.normalize Λ
  have hzero' : cubicWitnessReadout W P β mask b Λ' Q' = 0 := by
    funext j
    change labelWitnessOffset W P β mask b Q' j ((pr.read Λ)⁻¹ • Λ) = 0
    rw [map_smul,show labelWitnessOffset W P β mask b Q' j Λ = 0 from congrFun hzero j,smul_zero]
  let M := mixedCubicScores W P Q b
  obtain ⟨label,hli,hkeep⟩ := realSquareBasis_on_survivors W P β mask V M
    hmix Λ' (pr.normalize_ne_zero Λ ht)
    p e hgeneral hbudget herase
  have hcomp (i) : ∃ a, Λ' (M (β (label i))) a ≠ 0 := by
    by_contra! h
    exact hkeep i (funext h)
  choose a ha using hcomp
  let k : I := ⟨(k₀,label,a),hli⟩
  let E := scoreCoordinates W P β mask V label hli
  let x := fun l => E (v l)
  let ts : A k := (t,fun j : UnsolvedRealRows a => x j.val.2 j.val.1)
  let w := fun i l => Λ' (M (β (label i))) l
  let c := fun i => cubicWitnessReadout W P β mask b Λ' Q (label i)
  have hw (i l) : pivotWeights W P β mask V b Q k ts i l = w i l := by
    change labelWitnessWeight W P β b Q (label i) l (realWitnessParameter pr t) = _
    rw [hrec] <;> rfl
  have hc (i) : pivotOffsets W P β mask V b Q k ts i = c i := by
    change labelWitnessOffset W P β mask b Q (label i) (realWitnessParameter pr t) = _
    rw [hrec] <;> rfl
  have hU : ts ∈ U k := fun i => (hw i (a i)).trans_ne (ha i)
  have hsum (i) : c i + ∑ l, w i l * x l i = 0 := by
    have eq := congrFun ((cubicWitnessReadout_add_frozen W P β mask X₀ u b Λ' Q v).symm.trans hzero')
      (label i)
    rw [Pi.add_apply,cubicWitnessVariation_apply] at eq
    simpa only [c,w,M,x,E,scoreCoordinates_apply,Pi.zero_apply] using eq
  have hre := solveRealRows_recovers a w c x ha hsum
  have heq : f k ts = realRowCoordinates (Fin r → V) v := by
    apply congrArg (realRowCoordinates (Fin r → V))
    funext l
    apply E.injective
    change E (E.symm (solveRealRows a (pivotWeights W P β mask V b Q k ts)
      (pivotOffsets W P β mask V b Q k ts) ts.2 l)) = x l
    rw [E.apply_symm_apply,show pivotWeights W P β mask V b Q k ts = w from
      funext fun i => funext (hw i),show pivotOffsets W P β mask V b Q k ts = c from funext hc]
    exact congrFun hre l
  exact ⟨k,ts,hU,heq⟩

/-- Every deficient real frame belongs to one of finitely many real smooth
images. The dimension on both sides is over the reals. -/
theorem real_frozen_cubic_bad_finite_charts
    (hschur : Function.Surjective (restrictedCubicSchur W P Q R))
    (p e : ℕ) (hgeneral : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    let b := R ∘ pick
    let V := frozenCubicRows W P X₀ u b
    let I := RealFrozenPivot W P β mask V r
    ∃ (m : I → ℕ) (O : (i : I) → Set (Fin (m i) → ℝ))
      (f : (i : I) → (Fin (m i) → ℝ) → RealRowCoordinates (Fin r → V)),
      (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (f i) (O i) ∧
        m i + finrank ℝ V + 1 = 2*r*r + r*finrank ℝ V) ∧
      ∀ v : Fin r → V,
        span ℝ (range (stressCubicColumn W P β mask b (fun a => Q a + (v a : W)))) ≠ ⊤ →
        ∃ i, realRowCoordinates (Fin r → V) v ∈ f i '' O i := by
  classical
  let b := R ∘ pick
  let V := frozenCubicRows W P X₀ u b
  let I := RealFrozenPivot W P β mask V r
  let A (k : I) := RealPivotSource W P β mask V k
  let N (k : I) := (realRowCoordinates (A k)).symm.toContinuousLinearEquiv
  let U (k : I) := pivotDomain W P β mask V b Q k
  let f (k : I) := pivotLift W P β mask V b Q k
  refine ⟨fun k => finrank ℝ (A k),fun k => N k ⁻¹' U k,fun k => f k ∘ N k,?_,?_⟩
  · intro k
    exact ⟨(isOpen_realPivotDomain W P β mask V b Q k).preimage (N k).continuous,
      (contDiffOn_realPivotLift W P β mask V b Q k).comp (N k).contDiff.contDiffOn (fun _ hx => hx),
      realPivotSource_dim W P β mask V k⟩
  · intro v hv
    exact coveredRow_fixed_image W P β mask V b Q v
      (deficient_sample_in_real_pivot W P β mask X₀ u Q b
        (mixedCubicScores_surjective W P Q R pick hschur) p e hgeneral hbudget herase v hv)

end RealCover

section ActualRealFailure

variable {I J X E : Type*} [Fintype I] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup E] [Module ℝ E]

private theorem full_real_columns_extend (v : J → I → ℝ) (z : J → I → ℂ)
    (he : ∀ j i, z j i = (v j i : ℂ)) (h : span ℝ (range v) = ⊤) :
    span ℂ (range z) = ⊤ := by
  classical
  let V := span ℂ (range z)
  let e : (I → ℝ) →ₗ[ℝ] (I → ℂ) := LinearMap.pi fun i =>
    Complex.ofRealCLM.toLinearMap.comp (LinearMap.proj i)
  have hsub : span ℝ (range v) ≤ (V.restrictScalars ℝ).comap e := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hm : e (v j) = z j := funext fun i => (he j i).symm
    change e (v j) ∈ V
    rw [hm]
    exact subset_span ⟨j,rfl⟩
  rw [h] at hsub
  apply top_unique
  rw [← (Pi.basisFun ℂ I).span_eq]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hp : e (Pi.basisFun ℝ I i) ∈ V := hsub (show Pi.basisFun ℝ I i ∈ ⊤ from mem_top)
  have hpi : e (Pi.basisFun ℝ I i) = Pi.basisFun ℂ I i := by
    funext k
    by_cases heq : i = k <;> simp [e,Pi.basisFun_apply,Pi.single_apply,heq]
  rwa [hpi] at hp

/-- At a real direction the intrinsic all-complex-pairs failure forces
the actual *real* selected table to be deficient. Thus the real chart
cover is applicable to real points of the intrinsic condition. -/
theorem intrinsic_failure_implies_real_stressCubicColumn_bad {r : ℕ}
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (C : W →ₗ[ℝ] E) (u : X)
    (P : Submodule ℝ X) (β : J → P) (mask : J → ℝ)
    (L : Basis (Fin r) ℝ (SignedPencilScratch.leftAt W C u))
    (b : Fin 2 → SignedPencilScratch.rightAt W C u)
    (hb : allPairsCubicFailure W C u (fun j => (β j : X)) mask) :
    span ℝ (range (stressCubicColumn W P β mask (fun ν => (b ν : X))
      (fun a => ((L a : C.ker) : W)))) ≠ ⊤ := by
  intro hfull
  let R := SignedPencilScratch.rightAt W C u
  let Q := fun a => SignedPencilScratch.kernelForm W C (L a : C.ker)
  let z := fun ν => (1 : ℂ) ⊗ₜ[ℝ] b ν
  apply ((not_allPairsCubicFailure_iff_in_left_basis W C u (fun j => (β j : X)) mask L).mpr ?_) hb
  refine ⟨z,full_real_columns_extend _ _ ?_ hfull⟩
  intro j i
  exact complexMaskedCubicColumn_real R Q (fun j => (β j : X)) mask b j i

end ActualRealFailure

section MovingReadings

variable {X J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype J]
    {r n : ℕ} (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (β : J → P) (mask : J → ℝ) (V : Submodule ℝ W) (b : Fin 2 → X)
    (Q : Fin r → W) (D : (Fin n → ℝ) →ₗ[ℝ] (Fin r → W))

private def movingReadout (s : Fin n → ℝ) : Fin r → W := Q + D s

private def mixedReadoutLinear (j : J) : (Fin r → W) →ₗ[ℝ] ((Fin 2 × Fin r) → ℝ) :=
  LinearMap.pi fun t => ((W.subtype.flip (β j : X)).flip (b t.1)).comp (LinearMap.proj t.2)

private theorem moving_mixed_smooth (j : J) :
    ContDiff ℝ ∞ (fun s => mixedCubicScores W P (movingReadout W Q D s) b (β j)) := by
  let M := mixedReadoutLinear W P β b (r := r) j
  have h : (fun s => mixedCubicScores W P (movingReadout W Q D s) b (β j)) =
      fun s => M Q + (M.comp D).toContinuousLinearMap s := by
    funext s
    exact map_add M Q (D s)
  rw [h]
  exact contDiff_const.add (M.comp D).toContinuousLinearMap.contDiff

private theorem moving_square_smooth (j : J) (l : Fin r) :
    ContDiff ℝ ∞ (fun s => heldCubicSquare W P β mask j (movingReadout W Q D s l)) := by
  let H := (heldCubicSquare W P β mask j).comp (LinearMap.proj l : (Fin r → W) →ₗ[ℝ] W)
  have h : (fun s => heldCubicSquare W P β mask j (movingReadout W Q D s l)) =
      fun s => H Q + (H.comp D).toContinuousLinearMap s := funext fun s => map_add H Q (D s)
  rw [h]
  exact contDiff_const.add (H.comp D).toContinuousLinearMap.contDiff

private theorem witness_clm_smooth (p : CubicWitnessPivot (RealWitnessSpace r) ℝ) :
    ContDiff ℝ ∞ (fun t => (realWitnessParameter p t).toContinuousLinearMap) := by
  let S := p.read.ker.subtype.comp (realRowCoordinates p.read.ker).symm.toLinearMap
  let M : RealRowCoordinates p.read.ker →ₗ[ℝ] (((Fin 2 × Fin r) → ℝ) →L[ℝ] (Fin r → ℝ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp S
  have h : (fun t => (realWitnessParameter p t).toContinuousLinearMap) =
      fun t => p.center.toContinuousLinearMap + M.toContinuousLinearMap t := by
    funext t
    apply ContinuousLinearMap.ext
    intro y
    rfl
  rw [h]
  exact contDiff_const.add M.toContinuousLinearMap.contDiff

private abbrev MovingRealPivot (k : RealFrozenPivot W P β mask V r) (n : ℕ) :=
  (Fin n → ℝ) × RealPivotSource W P β mask V k

private theorem moving_weight_smooth (k : RealFrozenPivot W P β mask V r)
    (i : Fin (finrank ℝ V)) (l : Fin r) :
    ContDiff ℝ ∞ (fun z : MovingRealPivot W P β mask V k n =>
      pivotWeights W P β mask V b (movingReadout W Q D z.1) k z.2 i l) := by
  let j := k.val.2.1 i
  let p := realCoordinatePivot (H := RealWitnessSpace r) k.val.1
  have hw : ContDiff ℝ ∞ (fun z : MovingRealPivot W P β mask V k n =>
      (realWitnessParameter p z.2.1).toContinuousLinearMap) :=
    (witness_clm_smooth p).comp (contDiff_fst.comp contDiff_snd)
  have hm : ContDiff ℝ ∞ (fun z : MovingRealPivot W P β mask V k n =>
      mixedCubicScores W P (movingReadout W Q D z.1) b (β j)) :=
    (moving_mixed_smooth W P β b Q D j).comp contDiff_fst
  exact ((ContinuousLinearMap.proj l : (Fin r → ℝ) →L[ℝ] ℝ).contDiff).comp (hw.clm_apply hm)

private theorem moving_offset_smooth (k : RealFrozenPivot W P β mask V r)
    (i : Fin (finrank ℝ V)) :
    ContDiff ℝ ∞ (fun z : MovingRealPivot W P β mask V k n =>
      pivotOffsets W P β mask V b (movingReadout W Q D z.1) k z.2 i) := by
  change ContDiff ℝ ∞ (fun z : MovingRealPivot W P β mask V k n =>
    ∑ l, pivotWeights W P β mask V b (movingReadout W Q D z.1) k z.2 i l *
      heldCubicSquare W P β mask (k.val.2.1 i) (movingReadout W Q D z.1 l))
  exact ContDiff.sum fun l _ => (moving_weight_smooth W P β mask V b Q D k i l).mul
    ((moving_square_smooth W P β mask Q D (k.val.2.1 i) l).comp contDiff_fst)

private def movingRealDomain (k : RealFrozenPivot W P β mask V r) :
    Set (MovingRealPivot W P β mask V k n) :=
  {z | z.2 ∈ pivotDomain W P β mask V b (movingReadout W Q D z.1) k}

private theorem movingRealDomain_open (k : RealFrozenPivot W P β mask V r) :
    IsOpen (movingRealDomain W P β mask V b Q D k) := by
  have h : movingRealDomain W P β mask V b Q D k = ⋂ i, {z : MovingRealPivot W P β mask V k n |
      pivotWeights W P β mask V b (movingReadout W Q D z.1) k z.2 i (k.val.2.2 i) ≠ 0} := by
    ext z
    simp [movingRealDomain,pivotDomain]
  rw [h]
  exact isOpen_iInter_of_finite (fun i => isOpen_compl_singleton.preimage
    (moving_weight_smooth W P β mask V b Q D k i (k.val.2.2 i)).continuous)

/-- The same solved row system remains smooth jointly in the mixed
readings, in the projective witness and in the free square coordinates. -/
private theorem movingRealLift_smooth (k : RealFrozenPivot W P β mask V r) :
    ContDiffOn ℝ ∞ (fun z : MovingRealPivot W P β mask V k n =>
      pivotLift W P β mask V b (movingReadout W Q D z.1) k z.2) (movingRealDomain W P β mask V b Q D k) := by
  classical
  let A := MovingRealPivot W P β mask V k n
  let h (z : A) := pivotWeights W P β mask V b (movingReadout W Q D z.1) k z.2
  let c (z : A) := pivotOffsets W P β mask V b (movingReadout W Q D z.1) k z.2
  let π := k.val.2.2
  let U := movingRealDomain W P β mask V b Q D k
  let x (z : A) := solveRealRows π (h z) (c z) z.2.2
  have hcoord (j : UnsolvedRealRows π) : ContDiff ℝ ∞ (fun z : A => z.2.2 j) := by fun_prop
  have hs : ContDiffOn ℝ ∞ x U := by
    apply contDiffOn_pi.mpr
    intro a
    apply contDiffOn_pi.mpr
    intro i
    by_cases ha : a = π i
    · subst a
      simp only [x,solveRealRows,dif_pos rfl]
      have hsum : ContDiff ℝ ∞ (fun z : A =>
          ∑ l : {l : Fin r // l ≠ π i}, h z i l.val * z.2.2 ⟨(i,l.val),l.property⟩) :=
        ContDiff.sum fun l _ => (moving_weight_smooth W P β mask V b Q D k i l.val).mul
          (hcoord ⟨(i,l.val),l.property⟩)
      exact ((moving_offset_smooth W P β mask V b Q D k i).add hsum).neg.contDiffOn.div
        (moving_weight_smooth W P β mask V b Q D k i (π i)).contDiffOn (fun z hz => hz i)
    · simp only [x,solveRealRows,dif_neg ha]
      exact (hcoord ⟨(i,a),ha⟩).contDiffOn
  let E := scoreCoordinates W P β mask V k.val.2.1 k.property
  let write : (Fin r → Fin (finrank ℝ V) → ℝ) →L[ℝ] RealRowCoordinates (Fin r → V) :=
    ((realRowCoordinates (Fin r → V)).toLinearMap.comp
      (LinearEquiv.piCongrRight (fun _ : Fin r => E.symm)).toLinearMap).toContinuousLinearMap
  exact write.contDiff.comp_contDiffOn hs

private theorem moving_chart_properties (k : RealFrozenPivot W P β mask V r) :
    let A := MovingRealPivot W P β mask V k n
    let N := (realRowCoordinates A).symm.toContinuousLinearEquiv
    let U := movingRealDomain W P β mask V b Q D k
    let f := fun z : A => (z.1,pivotLift W P β mask V b (Q+D z.1) k z.2)
    IsOpen (N ⁻¹' U) ∧ ContDiffOn ℝ ∞ (f ∘ N) (N ⁻¹' U) ∧
      finrank ℝ A + finrank ℝ V + 1 = n + 2*r*r + r*finrank ℝ V := by
  let A := MovingRealPivot W P β mask V k n
  let N := (realRowCoordinates A).symm.toContinuousLinearEquiv
  let U := movingRealDomain W P β mask V b Q D k
  have hs := movingRealLift_smooth W P β mask V b Q D k
  have hpair : ContDiffOn ℝ ∞
      (fun z : A => (z.1,pivotLift W P β mask V b (Q+D z.1) k z.2)) U :=
    contDiff_fst.contDiffOn.prodMk hs
  refine ⟨(movingRealDomain_open W P β mask V b Q D k).preimage N.continuous,
    hpair.comp N.contDiff.contDiffOn (fun _ hx => hx),?_⟩
  change finrank ℝ ((Fin n → ℝ) × RealPivotSource W P β mask V k) + _ + _ = _
  rw [Module.finrank_prod,Module.finrank_fin_fun]
  have hdim := realPivotSource_dim W P β mask V k
  omega

private theorem coveredRow_moving_image (s : Fin n → ℝ) (v : Fin r → V)
    (h : pivotCoversRow W P β mask V b (Q+D s) v) :
    let A (k : RealFrozenPivot W P β mask V r) := MovingRealPivot W P β mask V k n
    let N (k : RealFrozenPivot W P β mask V r) := (realRowCoordinates (A k)).symm.toContinuousLinearEquiv
    let f (k : RealFrozenPivot W P β mask V r) (z : A k) :=
      (z.1,pivotLift W P β mask V b (Q+D z.1) k z.2)
    ∃ k, (s,realRowCoordinates (Fin r → V) v) ∈ (f k ∘ N k) ''
      (N k ⁻¹' movingRealDomain W P β mask V b Q D k) := by
  let N (k : RealFrozenPivot W P β mask V r) :=
    (realRowCoordinates (MovingRealPivot W P β mask V k n)).symm.toContinuousLinearEquiv
  obtain ⟨k,t,hU,ht⟩ := h
  let z : MovingRealPivot W P β mask V k n := (s,t)
  refine ⟨k,(N k).symm z,?_,?_⟩
  · change N k ((N k).symm z) ∈ movingRealDomain W P β mask V b Q D k
    rw [(N k).apply_symm_apply]
    exact hU
  · let lift (w : MovingRealPivot W P β mask V k n) :=
      (w.1,pivotLift W P β mask V b (Q+D w.1) k w.2)
    change lift (N k ((N k).symm z)) = _
    rw [(N k).apply_symm_apply]
    exact Prod.ext rfl ht

end MovingReadings

section MovingCover

variable {X J : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype J]
    {r n : ℕ} (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (P : Submodule ℝ X)
    (β : J → P) (mask : J → ℝ) (X₀ : Submodule ℝ W) (u : X) (b : Fin 2 → X)
    (Q : Fin r → W) (D : (Fin n → ℝ) →ₗ[ℝ] (Fin r → W))

/-- The mixed readings may vary in the actual affine row system. Every
deficient full-mixed-rank sample is covered by one of the finite
charts, jointly in its true base and frozen coordinates. -/
theorem real_moving_reading_bad_finite_charts (p e : ℕ)
    (hgeneral : ∀ T : Finset J, T.card = p → span ℝ (β '' (T : Set J)) = ⊤)
    (hbudget : e+p ≤ (Finset.univ.filter (fun j => mask j ≠ 0)).card+1)
    (herase : ∀ T : Finset J, T.card = e → (∀ j ∈ T, mask j ≠ 0) →
      span ℝ (heldCubicSquare W P β mask '' (T : Set J)) = ⊤) :
    let V := frozenCubicRows W P X₀ u b
    let I := RealFrozenPivot W P β mask V r
    ∃ (m : I → ℕ) (O : (i : I) → Set (Fin (m i) → ℝ))
      (f : (i : I) → (Fin (m i) → ℝ) → ((Fin n → ℝ) × RealRowCoordinates (Fin r → V))),
      (∀ i, IsOpen (O i) ∧ ContDiffOn ℝ ∞ (f i) (O i) ∧
        m i + finrank ℝ V + 1 = n + 2*r*r + r*finrank ℝ V) ∧
      ∀ (s : Fin n → ℝ) (v : Fin r → V),
        Function.Surjective (mixedCubicScores W P (Q+D s) b) →
        span ℝ (range (stressCubicColumn W P β mask b (fun a => (Q+D s) a + (v a : W)))) ≠ ⊤ →
        ∃ i, (s,realRowCoordinates (Fin r → V) v) ∈ f i '' O i := by
  classical
  let V := frozenCubicRows W P X₀ u b
  let I := RealFrozenPivot W P β mask V r
  let A (k : I) := MovingRealPivot W P β mask V k n
  let N (k : I) := (realRowCoordinates (A k)).symm.toContinuousLinearEquiv
  let U (k : I) := movingRealDomain W P β mask V b Q D k
  let f (k : I) (z : A k) := (z.1,pivotLift W P β mask V b (Q+D z.1) k z.2)
  refine ⟨fun k => finrank ℝ (A k),fun k => N k ⁻¹' U k,fun k => f k ∘ N k,?_,?_⟩
  · exact fun k => moving_chart_properties W P β mask V b Q D k
  · intro s v hmix hbad
    exact coveredRow_moving_image W P β mask V b Q D s v
      (deficient_sample_in_real_pivot W P β mask X₀ u (Q+D s) b hmix
        p e hgeneral hbudget herase v hbad)

end MovingCover

end CriticalEmbedding.SignedPencils.P03
