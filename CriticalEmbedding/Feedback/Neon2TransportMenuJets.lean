import CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds

/-!
# Smooth Parameter-Space Jets of Normalized Transport Histories (`Neon2TransportMenuJets`)

Upgrades the pointwise `C^0` bounds of `Neon2NormalizedHistoryBounds` to arbitrary-order
`WeightedJetBound K w Z` parameter-space derivatives `(z, θ) ↦ polyCutVec (3 * S) ((vs (z, θ)).get t a)`
with **strictly linear** spectral-floor growth `(1 + gap⁻¹)^j` at each transport step `j ≤ S`
(zero `gap^{-(K+1)}` derivative blowup!):

1. **Section 1 — Cut-Space Bilinear & Polynomial Jet Combinators**:
   `polyCutVec`, `cutEmbed`, `polyMulBilin`, `polyPderivCLM`, `complexSmulBilin`, and `JetBudget`
   wrappers for arbitrary-norm bilinear maps and finite sums.
2. **Section 2 — Quantitative `(twoColumnGram U)⁻¹`, `dualMat`, and `cartesianPrimitive` Jets**:
   Applies `iteratedFDeriv_resolvent_bound` directly to `gram2CutOp ∘ U` on arbitrary normed space
   `E_dom` (no `IsCompact` or `E n` restriction!), obtaining `exists_dualMat_jet_bound` and
   `exists_cartesianPrimitive_jet_bound`.
3. **Section 3 — `transportPair` and `normalizedCoefficients` Parameter-Space Jets**:
   Combines `originalCurlInverse_resolvent_jet` with Section 2 to prove `exists_transportPair_jet_bound`
   and inductively `exists_normalizedCoefficients_jet_bound`, delivering a pure Stage-A constant
   `C_histJet ≥ 1` with `w^k * ‖D^k (polyCutVec (3 * S) ((vs x).get t a))‖ ≤ C_histJet * (1 + gap⁻¹)^S`
   for ALL `k ≤ K`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096

open Set Function Filter Metric MvPolynomial Matrix
open scoped BigOperators Classical ContDiff Topology RealInnerProductSpace ComplexConjugate
open scoped ComplexOrder MatrixOrder

namespace CriticalEmbedding.Feedback.Neon2TransportMenuJets

open CriticalEmbedding CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.NewBatch06
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private abbrev tmjMapSeminorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : SeminormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toSeminormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev tmjMapNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedAddCommGroup (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev tmjMapSpace (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : NormedSpace ℝ (A →L[ℝ] B) :=
  ContinuousLinearMap.toNormedSpace (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ) (E := A) (F := B)

attribute [local instance 2300] tmjMapNorm tmjMapSeminorm tmjMapSpace

private abbrev tmjMapOpNorm (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : Norm (A →L[ℝ] B) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ) (E := A) (F := B)

private abbrev tmjMapTopology (A B : Type*) [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] : TopologicalSpace (A →L[ℝ] B) := by
  letI : NormedAddCommGroup (A →L[ℝ] B) := tmjMapNorm A B
  infer_instance

attribute [local instance 2300] tmjMapOpNorm tmjMapTopology

/-! ## Section 1: Cut-Space Polynomial Vectors & `JetBudget` Combinators -/

section CutSpaceJets

variable {n : ℕ}

/-- Coefficient vector in `CutSpace n dDeg` associated to any multivariate polynomial `p`. -/
def polyCutVec (dDeg : ℕ) (p : MvPolynomial (Fin n) ℂ) : CutSpace n dDeg :=
  WithLp.toLp 2 (fun e : CutExp n dDeg => p.coeff (cutExpToFinsupp e))

@[simp] theorem polyCutVec_apply (dDeg : ℕ) (p : MvPolynomial (Fin n) ℂ) (e : CutExp n dDeg) :
    polyCutVec dDeg p e = p.coeff (cutExpToFinsupp e) := rfl

theorem norm_polyCutVec (dDeg : ℕ) (p : MvPolynomial (Fin n) ℂ) :
    ‖polyCutVec dDeg p‖ = polyCutNorm dDeg p := rfl

theorem cutSpaceEquiv_polyCutVec {dDeg : ℕ} {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ dDeg) :
    (cutSpaceEquiv n dDeg (polyCutVec dDeg p)).val = p := by
  have hMem : p ∈ restrictTotalDegree (Fin n) ℂ dDeg := (mem_restrictTotalDegree _ _ _).mpr hp
  have hEq : polyCutVec dDeg p = (cutSpaceEquiv n dDeg).symm ⟨p, hMem⟩ := rfl
  rw [hEq, LinearEquiv.apply_symm_apply]

theorem polyCutVec_cutSpaceEquiv (dDeg : ℕ) (v : CutSpace n dDeg) :
    polyCutVec dDeg (cutSpaceEquiv n dDeg v).val = v :=
  (cutSpaceEquiv n dDeg).symm_apply_apply v

theorem polyCutVec_zero (dDeg : ℕ) : polyCutVec (n := n) dDeg 0 = 0 := by
  ext e; simp [polyCutVec]

theorem polyCutVec_add (dDeg : ℕ) (p q : MvPolynomial (Fin n) ℂ) :
    polyCutVec dDeg (p + q) = polyCutVec dDeg p + polyCutVec dDeg q := by
  ext e; simp [polyCutVec, AddMonoidAlgebra.coeff_add]

theorem polyCutVec_sub (dDeg : ℕ) (p q : MvPolynomial (Fin n) ℂ) :
    polyCutVec dDeg (p - q) = polyCutVec dDeg p - polyCutVec dDeg q := by
  ext e; simp [polyCutVec, AddMonoidAlgebra.coeff_sub]

theorem polyCutVec_smul_complex (dDeg : ℕ) (c : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    polyCutVec dDeg (c • p) = c • polyCutVec dDeg p := by
  ext e; simp [polyCutVec, AddMonoidAlgebra.coeff_smul]

theorem polyCutVec_smul_real (dDeg : ℕ) (c : ℝ) (p : MvPolynomial (Fin n) ℂ) :
    polyCutVec dDeg (c • p) = c • polyCutVec dDeg p := by
  rw [← Complex.coe_smul c p, polyCutVec_smul_complex, Complex.coe_smul]

theorem polyCutVec_C_mul (dDeg : ℕ) (c : ℂ) (p : MvPolynomial (Fin n) ℂ) :
    polyCutVec dDeg (C c * p) = c • polyCutVec dDeg p := by
  rw [← smul_eq_C_mul]; exact polyCutVec_smul_complex dDeg c p

theorem polyCutVec_sum {«ι» : Type*} (s : Finset «ι») (dDeg : ℕ) (f : «ι» → MvPolynomial (Fin n) ℂ) :
    polyCutVec dDeg (∑ i ∈ s, f i) = ∑ i ∈ s, polyCutVec dDeg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyCutVec_zero]
  | insert a s ha ih => simp [Finset.sum_insert ha, polyCutVec_add, ih]

/-- Natural degree-inclusion CLM `CutSpace n D₁ →L[ℝ] CutSpace n D₂` for `D₁ ≤ D₂`. -/
def cutEmbed {D₁ D₂ : ℕ} (_hD : D₁ ≤ D₂) : CutSpace n D₁ →L[ℝ] CutSpace n D₂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => polyCutVec D₂ (cutSpaceEquiv n D₁ v).val
      map_add' := fun u v => by rw [map_add, Submodule.coe_add, polyCutVec_add]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← Complex.coe_smul c v, map_smul, Submodule.coe_smul_of_tower,
          polyCutVec_smul_complex, Complex.coe_smul] }

theorem cutEmbed_apply {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) (v : CutSpace n D₁) :
    (cutSpaceEquiv n D₂ (cutEmbed hD v)).val = (cutSpaceEquiv n D₁ v).val := by
  simp only [cutEmbed, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  exact cutSpaceEquiv_polyCutVec (((mem_restrictTotalDegree _ _ _).mp (cutSpaceEquiv n D₁ v).property).trans hD)

theorem cutEmbed_polyCutVec {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) {p : MvPolynomial (Fin n) ℂ} (hp : p.totalDegree ≤ D₁) :
    cutEmbed hD (polyCutVec D₁ p) = polyCutVec D₂ p := by
  simp only [cutEmbed, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    cutSpaceEquiv_polyCutVec hp]

theorem norm_cutEmbed_le_one {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂) : ‖cutEmbed (n := n) hD‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  have hSq : ‖cutEmbed hD v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let lift : CutExp n D₁ → CutExp n D₂ := fun e =>
      ⟨fun i => ⟨(e.val i).val, Nat.lt_succ_of_le ((Nat.lt_succ_iff.mp (e.val i).isLt).trans hD)⟩,
        e.property.trans hD⟩
    have hLiftInj : Function.Injective lift := by
      intro e₁ e₂ heq; apply Subtype.ext; funext i; apply Fin.ext
      exact congrArg (fun e : CutExp n D₂ => (e.val i).val) heq
    have hSupp : ∀ e : CutExp n D₂, e ∉ Finset.univ.image lift → ‖cutEmbed hD v e‖ ^ 2 = 0 := by
      intro e he
      have hCoeff0 : (cutSpaceEquiv n D₁ v).val.coeff (cutExpToFinsupp e) = 0 := by
        by_contra hne
        have hdeg : (cutExpToFinsupp e).sum (fun _ k => k) ≤ D₁ :=
          (le_totalDegree (mem_support_iff.mpr hne)).trans
            ((mem_restrictTotalDegree _ _ _).mp (cutSpaceEquiv n D₁ v).property)
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hdeg
        let e₁ : CutExp n D₁ :=
          ⟨fun i => ⟨(e.val i).val, Nat.lt_succ_of_le ((Finset.single_le_sum
            (fun l _ => Nat.zero_le (e.val l).val) (Finset.mem_univ i)).trans hdeg)⟩, hdeg⟩
        exact he (Finset.mem_image.mpr ⟨e₁, Finset.mem_univ e₁, by apply Subtype.ext; funext i; apply Fin.ext; rfl⟩)
      change ‖(cutSpaceEquiv n D₁ v).val.coeff (cutExpToFinsupp e)‖ ^ 2 = 0
      rw [hCoeff0, norm_zero, sq, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift)) (fun e _ he => hSupp e he)]
    rw [Finset.sum_image (fun a _ b _ hab => hLiftInj hab)]
    refine le_of_eq (Finset.sum_congr rfl fun e _ => ?_)
    have hExpEq : cutExpToFinsupp (lift e) = cutExpToFinsupp e := by ext i; rfl
    have hBack : (cutSpaceEquiv n D₁ v).val.coeff (cutExpToFinsupp e) = v e :=
      congrArg (fun u : CutSpace n D₁ => u e) ((cutSpaceEquiv n D₁).symm_apply_apply v)
    change ‖(cutSpaceEquiv n D₁ v).val.coeff (cutExpToFinsupp (lift e))‖ ^ 2 = ‖v e‖ ^ 2
    rw [hExpEq, hBack]
  nlinarith [norm_nonneg (cutEmbed hD v), norm_nonneg v]

/-- Polynomial multiplication as a real bilinear CLM `CutSpace n D₁ →L[ℝ] CutSpace n D₂ →L[ℝ] CutSpace n (D₁ + D₂)`. -/
def polyMulBilin (D₁ D₂ : ℕ) : CutSpace n D₁ →L[ℝ] CutSpace n D₂ →L[ℝ] CutSpace n (D₁ + D₂) :=
  let mulRight (u : CutSpace n D₁) : CutSpace n D₂ →L[ℝ] CutSpace n (D₁ + D₂) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => polyCutVec (D₁ + D₂) ((cutSpaceEquiv n D₁ u).val * (cutSpaceEquiv n D₂ v).val)
        map_add' := fun v₁ v₂ => by
          rw [map_add, Submodule.coe_add, mul_add, polyCutVec_add]
        map_smul' := fun c v => by
          rw [RingHom.id_apply, ← Complex.coe_smul c v, map_smul, Submodule.coe_smul_of_tower,
            mul_smul_comm, polyCutVec_smul_complex, Complex.coe_smul] }
  LinearMap.toContinuousLinearMap
    { toFun := mulRight
      map_add' := fun u₁ u₂ => by
        apply ContinuousLinearMap.ext; intro v
        simp only [_root_.add_apply, mulRight, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, map_add, Submodule.coe_add, add_mul, polyCutVec_add]
      map_smul' := fun c u => by
        apply ContinuousLinearMap.ext; intro v
        simp only [RingHom.id_apply, _root_.smul_apply, mulRight, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [← Complex.coe_smul c u, map_smul, Submodule.coe_smul_of_tower,
          smul_mul_assoc, polyCutVec_smul_complex, Complex.coe_smul] }

theorem polyMulBilin_apply (D₁ D₂ : ℕ) (u : CutSpace n D₁) (v : CutSpace n D₂) :
    (cutSpaceEquiv n (D₁ + D₂) (polyMulBilin D₁ D₂ u v)).val =
      (cutSpaceEquiv n D₁ u).val * (cutSpaceEquiv n D₂ v).val := by
  simp only [polyMulBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  exact cutSpaceEquiv_polyCutVec ((totalDegree_mul _ _).trans (Nat.add_le_add
    ((mem_restrictTotalDegree _ _ _).mp (cutSpaceEquiv n D₁ u).property)
    ((mem_restrictTotalDegree _ _ _).mp (cutSpaceEquiv n D₂ v).property)))

private lemma totalDegree_pderiv_le' {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (i : Fin n) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  apply Finset.sup_le
  intro e he
  have hnz := mem_support_iff.mp he
  rw [coeff_pderiv] at hnz
  have hnz' : p.coeff (e + Finsupp.single i 1) ≠ 0 := fun h => hnz (by rw [h, zero_mul])
  have h := le_totalDegree (mem_support_iff.mpr hnz')
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h ⊢
  have hShift : (∑ j : Fin n, (e + Finsupp.single i 1 : Fin n →₀ ℕ) j) = (∑ j, e j) + 1 := by
    simp [Finset.sum_add_distrib, Finsupp.single_apply]
  omega

/-- Partial derivative `pderiv i` as a real CLM `CutSpace n (dDeg + 1) →L[ℝ] CutSpace n dDeg`. -/
def polyPderivCLM (dDeg : ℕ) (i : Fin n) : CutSpace n (dDeg + 1) →L[ℝ] CutSpace n dDeg :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => polyCutVec dDeg (pderiv i (cutSpaceEquiv n (dDeg + 1) v).val)
      map_add' := fun u v => by rw [map_add, Submodule.coe_add, map_add, polyCutVec_add]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← Complex.coe_smul c v, map_smul, Submodule.coe_smul_of_tower,
          smul_eq_C_mul, pderiv_C_mul, ← smul_eq_C_mul, polyCutVec_smul_complex, Complex.coe_smul] }

theorem polyPderivCLM_apply (dDeg : ℕ) (i : Fin n) (v : CutSpace n (dDeg + 1)) :
    (cutSpaceEquiv n dDeg (polyPderivCLM dDeg i v)).val = pderiv i (cutSpaceEquiv n (dDeg + 1) v).val := by
  simp only [polyPderivCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  have hDeg : (pderiv i (cutSpaceEquiv n (dDeg + 1) v).val).totalDegree ≤ dDeg := by
    have h1 := totalDegree_pderiv_le' (cutSpaceEquiv n (dDeg + 1) v).val i
    have h2 := (mem_restrictTotalDegree _ _ _).mp (cutSpaceEquiv n (dDeg + 1) v).property
    omega
  exact cutSpaceEquiv_polyCutVec hDeg

/-- Complex scalar multiplication `(c, v) ↦ c • v` as an `ℝ`-bilinear CLM of norm `≤ 1`. -/
def complexSmulBilin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    ℂ →L[ℝ] V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c : ℂ =>
        ContinuousLinearMap.restrictScalars ℝ (ContinuousLinearMap.lsmul ℂ ℂ (E := V) c)
      map_add' := fun c₁ c₂ => by
        apply ContinuousLinearMap.ext; intro v
        simp only [_root_.add_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.lsmul_apply, add_smul]
      map_smul' := fun r c => by
        apply ContinuousLinearMap.ext; intro v
        simp only [RingHom.id_apply, _root_.smul_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.lsmul_apply, smul_assoc] }

theorem complexSmulBilin_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (c : ℂ) (v : V) :
    complexSmulBilin c v = c • v := rfl

theorem norm_complexSmulBilin_le_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] :
    ‖(complexSmulBilin : ℂ →L[ℝ] V →L[ℝ] V)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => ?_
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun v => ?_
  rw [complexSmulBilin_apply, norm_smul]

/-- Operator norm of an `ℝ`-bilinear continuous linear map `B : V₁ →L[ℝ] V₂ →L[ℝ] W`, bypassing
nested-CLM `Norm` typeclass synthesis at call sites. -/
def bilinOpNorm {V₁ V₂ W : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : V₁ →L[ℝ] V₂ →L[ℝ] W) : ℝ := ‖B‖

theorem bilinOpNorm_nonneg {V₁ V₂ W : Type*}
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (B : V₁ →L[ℝ] V₂ →L[ℝ] W) : 0 ≤ bilinOpNorm B := norm_nonneg B

/-- Wrapper for `JetBudget.bilinear` allowing an arbitrary bilinear CLM `B` (scaling by `(bilinOpNorm B + 1)⁻¹`). -/
theorem jetBudget_bilinear_any {E_dom V₁ V₂ W : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : ℕ} {w : {r : ℝ // 0 < r}} {Ω Z : Set E_dom}
    (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    (B : V₁ →L[ℝ] V₂ →L[ℝ] W)
    {f : E_dom → V₁} {g : E_dom → V₂} {M₁ M₂ : ℝ}
    (hf : JetBudget K w Ω Z f M₁) (hg : JetBudget K w Ω Z g M₂) :
    JetBudget K w Ω Z (fun x => B (f x) (g x)) ((bilinOpNorm B + 1) * ((2 : ℝ) ^ K * M₁ * M₂)) := by
  let S_n : ℝ := bilinOpNorm B + 1
  have hSnPos : 0 < S_n := by
    have := bilinOpNorm_nonneg B
    dsimp only [S_n]; positivity
  have hBunit : ‖S_n⁻¹ • B‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v₁ => ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v₁) fun v₂ => ?_
    change ‖S_n⁻¹ • (B v₁ v₂)‖ ≤ ‖v₁‖ * ‖v₂‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hSnPos.le)]
    have hB12 : ‖B v₁ v₂‖ ≤ bilinOpNorm B * ‖v₁‖ * ‖v₂‖ :=
      ((B v₁).le_opNorm v₂).trans (mul_le_mul_of_nonneg_right (B.le_opNorm v₁) (norm_nonneg v₂))
    have hRatio : S_n⁻¹ * bilinOpNorm B ≤ 1 := (inv_mul_le_iff₀ hSnPos).mpr (by dsimp only [S_n]; linarith)
    calc
      S_n⁻¹ * ‖B v₁ v₂‖ ≤ S_n⁻¹ * (bilinOpNorm B * ‖v₁‖ * ‖v₂‖) :=
        mul_le_mul_of_nonneg_left hB12 (inv_nonneg.mpr hSnPos.le)
      _ = (S_n⁻¹ * bilinOpNorm B) * (‖v₁‖ * ‖v₂‖) := by ring
      _ ≤ 1 * (‖v₁‖ * ‖v₂‖) := mul_le_mul_of_nonneg_right hRatio (mul_nonneg (norm_nonneg v₁) (norm_nonneg v₂))
      _ = ‖v₁‖ * ‖v₂‖ := one_mul _
  have hBil := JetBudget.bilinear opΩ hZΩ (S_n⁻¹ • B) hBunit hf hg
  have hEq : (fun x => B (f x) (g x)) = fun x => S_n • ((S_n⁻¹ • B) (f x) (g x)) := by
    funext x
    simp only [_root_.smul_apply, smul_smul, mul_inv_cancel₀ hSnPos.ne', one_smul]
  refine ⟨by rw [hEq]; exact hBil.1.const_smul S_n, mul_nonneg hSnPos.le hBil.2.1, ?_⟩
  intro j hj x hx
  rw [hEq]
  have hSM := iteratedFDeriv_const_smul_apply' (a := S_n)
    ((hBil.1.contDiffAt (opΩ.mem_nhds (hZΩ hx))).of_le (by exact_mod_cast hj))
  rw [hSM, norm_smul, Real.norm_of_nonneg hSnPos.le]
  calc
    (w : ℝ) ^ j * (S_n * ‖iteratedFDeriv ℝ j (fun y => (S_n⁻¹ • B) (f y) (g y)) x‖)
      = S_n * ((w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (fun y => (S_n⁻¹ • B) (f y) (g y)) x‖) := by ring
    _ ≤ S_n * ((2 : ℝ) ^ K * M₁ * M₂) := mul_le_mul_of_nonneg_left (hBil.2.2 j hj x hx) hSnPos.le

theorem jetBudget_const {E_dom V : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : ℕ) (w : {r : ℝ // 0 < r}) (Ω Z : Set E_dom) (c : V) :
    JetBudget K w Ω Z (fun _ => c) ‖c‖ := by
  refine ⟨contDiffOn_const, norm_nonneg c, fun j _ x _ => ?_⟩
  cases j with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ j => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, norm_zero, mul_zero]; exact norm_nonneg c

theorem jetBudget_increase {E_dom V : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} {w : {r : ℝ // 0 < r}} {Ω Z : Set E_dom} {f : E_dom → V} {M₁ M₂ : ℝ}
    (hf : JetBudget K w Ω Z f M₁) (hM : M₁ ≤ M₂) :
    JetBudget K w Ω Z f M₂ :=
  ⟨hf.1, hf.2.1.trans hM, fun j hj x hx => (hf.2.2 j hj x hx).trans hM⟩

theorem jetBudget_add {E_dom V : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} {w : {r : ℝ // 0 < r}} {Ω Z : Set E_dom}
    (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    {f g : E_dom → V} {M₁ M₂ : ℝ}
    (hf : JetBudget K w Ω Z f M₁) (hg : JetBudget K w Ω Z g M₂) :
    JetBudget K w Ω Z (fun x => f x + g x) (M₁ + M₂) := by
  refine ⟨hf.1.add hg.1, add_nonneg hf.2.1 hg.2.1, fun j hj x hx => ?_⟩
  have hAdd := iteratedFDeriv_add_apply
    ((hf.1.contDiffAt (opΩ.mem_nhds (hZΩ hx))).of_le (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ K))
    ((hg.1.contDiffAt (opΩ.mem_nhds (hZΩ hx))).of_le (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ K))
  calc
    (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (fun y => f y + g y) x‖
      = (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j f x + iteratedFDeriv ℝ j g x‖ := by
          change (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (f + g) x‖ = _; rw [hAdd]
    _ ≤ (w : ℝ) ^ j * (‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j g x‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg w.property.le _)
    _ = (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j f x‖ + (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j g x‖ := by ring
    _ ≤ M₁ + M₂ := add_le_add (hf.2.2 j hj x hx) (hg.2.2 j hj x hx)

theorem jetBudget_sub {E_dom V : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} {w : {r : ℝ // 0 < r}} {Ω Z : Set E_dom}
    (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    {f g : E_dom → V} {M₁ M₂ : ℝ}
    (hf : JetBudget K w Ω Z f M₁) (hg : JetBudget K w Ω Z g M₂) :
    JetBudget K w Ω Z (fun x => f x - g x) (M₁ + M₂) := by
  refine ⟨hf.1.sub hg.1, add_nonneg hf.2.1 hg.2.1, fun j hj x hx => ?_⟩
  have hSub := iteratedFDeriv_sub_apply
    ((hf.1.contDiffAt (opΩ.mem_nhds (hZΩ hx))).of_le (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ K))
    ((hg.1.contDiffAt (opΩ.mem_nhds (hZΩ hx))).of_le (by exact_mod_cast hj : (j : WithTop ℕ∞) ≤ K))
  calc
    (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (fun y => f y - g y) x‖
      = (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g x‖ := by
          change (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (f - g) x‖ = _; rw [hSub]
    _ ≤ (w : ℝ) ^ j * (‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j g x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg w.property.le _)
    _ = (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j f x‖ + (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j g x‖ := by ring
    _ ≤ M₁ + M₂ := add_le_add (hf.2.2 j hj x hx) (hg.2.2 j hj x hx)

theorem jetBudget_clm {E_dom V W : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : ℕ} {w : {r : ℝ // 0 < r}} {Ω Z : Set E_dom}
    (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    (L : V →L[ℝ] W) {f : E_dom → V} {M : ℝ}
    (hf : JetBudget K w Ω Z f M) :
    JetBudget K w Ω Z (fun x => L (f x)) (‖L‖ * M) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, mul_nonneg (norm_nonneg L) hf.2.1, fun j hj x hx => ?_⟩
  have hComp := L.norm_iteratedFDeriv_comp_left
    ((hf.1.contDiffAt (opΩ.mem_nhds (hZΩ hx))).of_le (by exact_mod_cast hj)) le_rfl
  calc
    (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j (L ∘ f) x‖
      ≤ (w : ℝ) ^ j * (‖L‖ * ‖iteratedFDeriv ℝ j f x‖) :=
        mul_le_mul_of_nonneg_left hComp (pow_nonneg w.property.le _)
    _ = ‖L‖ * ((w : ℝ) ^ j * ‖iteratedFDeriv ℝ j f x‖) := by ring
    _ ≤ ‖L‖ * M := mul_le_mul_of_nonneg_left (hf.2.2 j hj x hx) (norm_nonneg L)

theorem jetBudget_sum {E_dom V «ι» : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} {w : {r : ℝ // 0 < r}} {Ω Z : Set E_dom}
    (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    (s : Finset «ι») (f : «ι» → E_dom → V) (M : «ι» → ℝ)
    (hf : ∀ i ∈ s, JetBudget K w Ω Z (f i) (M i)) :
    JetBudget K w Ω Z (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      jetBudget_increase (jetBudget_const K w Ω Z (0 : V)) (by rw [norm_zero])
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact jetBudget_add opΩ hZΩ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem jetBudget_prodMk {E_dom V₁ V₂ : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    {K : ℕ} {w : {r : ℝ // 0 < r}} {Ω Z : Set E_dom}
    (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    {f : E_dom → V₁} {g : E_dom → V₂} {M : ℝ}
    (hf : JetBudget K w Ω Z f M) (hg : JetBudget K w Ω Z g M) :
    JetBudget K w Ω Z (fun x => (f x, g x)) (2 * M) := by
  have h1 := jetBudget_clm opΩ hZΩ (ContinuousLinearMap.inl ℝ V₁ V₂) hf
  have h2 := jetBudget_clm opΩ hZΩ (ContinuousLinearMap.inr ℝ V₁ V₂) hg
  have hInl : ‖ContinuousLinearMap.inl ℝ V₁ V₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simp [Prod.norm_def, norm_nonneg v]
  have hInr : ‖ContinuousLinearMap.inr ℝ V₁ V₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simp [Prod.norm_def, norm_nonneg v]
  have hSum := jetBudget_add opΩ hZΩ
    (jetBudget_increase h1 ((mul_le_mul_of_nonneg_right hInl hf.2.1).trans_eq (one_mul M)))
    (jetBudget_increase h2 ((mul_le_mul_of_nonneg_right hInr hg.2.1).trans_eq (one_mul M)))
  have hEq : (fun x => (f x, g x)) = fun x =>
      ContinuousLinearMap.inl ℝ V₁ V₂ (f x) + ContinuousLinearMap.inr ℝ V₁ V₂ (g x) := by
    funext x; ext <;> simp
  rw [hEq]
  exact jetBudget_increase hSum (by linarith)

theorem jetBudget_pi {E_dom : Type*} {«ι» : Type*} [Fintype «ι»] {V : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} {w : {r : ℝ // 0 < r}} {Ω Z : Set E_dom}
    (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    (f : «ι» → E_dom → V) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ i : «ι», JetBudget K w Ω Z (f i) M) :
    JetBudget K w Ω Z (fun x i => f i x) ((Fintype.card «ι» : ℝ) * M) := by
  classical
  let inj (i : «ι») : V →L[ℝ] («ι» → V) := ContinuousLinearMap.single ℝ (fun _ : «ι» => V) i
  have hInjNorm (i : «ι») : ‖inj i‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro j
    dsimp only [inj, ContinuousLinearMap.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji, norm_nonneg]
  have hSum := jetBudget_sum opΩ hZΩ Finset.univ (fun i x => inj i (f i x)) (fun _ => M) fun i _ =>
    jetBudget_increase (jetBudget_clm opΩ hZΩ (inj i) (hf i))
      ((mul_le_mul_of_nonneg_right (hInjNorm i) hM).trans_eq (one_mul M))
  have hEq : (fun x i => f i x) = fun x => ∑ i : «ι», inj i (f i x) := by
    funext x i
    simp [inj, Finset.sum_apply, Pi.single_apply]
  rw [hEq]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hSum

theorem jetBudget_congr {E_dom V : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : ℕ} {w : {r : ℝ // 0 < r}} {Ω Z : Set E_dom}
    (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    {f g : E_dom → V} {M : ℝ}
    (hf : JetBudget K w Ω Z f M) (heq : EqOn f g Ω) :
    JetBudget K w Ω Z g M := by
  refine ⟨hf.1.congr heq.symm, hf.2.1, fun j hj x hx => ?_⟩
  have hEv : f =ᶠ[𝓝 x] g := heq.eventuallyEq_of_mem (opΩ.mem_nhds (hZΩ hx))
  rw [← (hEv.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hf.2.2 j hj x hx

theorem jetBudget_clm_apply {E_dom V W : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : ℕ} {w : {r : ℝ // 0 < r}} {Ω Z : Set E_dom}
    (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    {L : E_dom → V →L[ℝ] W} {f : E_dom → V} {M_L M_f : ℝ}
    (hL : JetBudget K w Ω Z L M_L) (hf : JetBudget K w Ω Z f M_f) :
    JetBudget K w Ω Z (fun x => L x (f x)) ((2 : ℝ) ^ K * M_L * M_f) :=
  JetBudget.bilinear opΩ hZΩ (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
    ContinuousLinearMap.norm_id_le hL hf

end CutSpaceJets

/-! ## Section 2: Quantitative `dualMat` & `cartesianPrimitive` Parameter-Space Jets -/

section GramAndPrimitiveJets

variable {n : ℕ}

/-- Real CLM representing `twoColumnGram (mat2OfVec u)` on `EuclideanSpace ℂ (Fin 2)`. -/
def gram2CutOp (u : Mat2Vec n) : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (twoColumnGram (mat2OfVec u) *ᵥ (fun i => v i))
      map_add' := fun v₁ v₂ => by
        ext i
        simp only [Matrix.mulVec, dotProduct, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        ext i
        simp only [Matrix.mulVec, dotProduct, PiLp.smul_apply, Complex.real_smul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }

private def gram2CutBilin (n : ℕ) :
    Mat2Vec n →L[ℝ] Mat2Vec n →L[ℝ] (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2)) :=
  let form (u₁ u₂ : Mat2Vec n) : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 (fun i => ∑ j : Fin 2, (∑ k : Fin n, conj (u₁ (k, i)) * u₂ (k, j)) * v j)
        map_add' := fun v₁ v₂ => by ext i; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          ext i
          simp only [PiLp.smul_apply, Complex.real_smul, RingHom.id_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
  let linR (u₁ : Mat2Vec n) : Mat2Vec n →L[ℝ] (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2)) :=
    LinearMap.toContinuousLinearMap
      { toFun := form u₁
        map_add' := fun v₁ v₂ => by
          apply ContinuousLinearMap.ext; intro w; ext i
          simp only [_root_.add_apply, form, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
            AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          apply ContinuousLinearMap.ext; intro w; ext i
          simp only [form, RingHom.id_apply, _root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.smul_apply, Complex.real_smul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← mul_assoc]; congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring }
  LinearMap.toContinuousLinearMap
    { toFun := linR
      map_add' := fun u₁ u₂ => by
        apply ContinuousLinearMap.ext; intro v
        apply ContinuousLinearMap.ext; intro w; ext i
        simp only [linR, form, _root_.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        apply ContinuousLinearMap.ext; intro v
        apply ContinuousLinearMap.ext; intro w; ext i
        simp only [linR, form, RingHom.id_apply, _root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, PiLp.smul_apply, Complex.real_smul,
          map_mul, Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← mul_assoc]; congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }

private lemma gram2CutOp_eq_bilin (u : Mat2Vec n) :
    gram2CutOp u = gram2CutBilin n u u := by
  apply ContinuousLinearMap.ext; intro v; ext i
  simp only [gram2CutOp, gram2CutBilin, twoColumnGram, mat2OfVec, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]

private lemma gram2CutOp_inv_entry {u : Mat2Vec n} {c_U : ℝ} (hcU : 0 < c_U)
    (hLow : ∀ v : EuclideanSpace ℂ (Fin 2),
      c_U * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec u) *ᵥ (fun j => v j)).re) :
    (gram2CutOp u).IsInvertible ∧ ‖(gram2CutOp u).inverse‖ ≤ c_U⁻¹ ∧
    ∀ i k : Fin 2, (twoColumnGram (mat2OfVec u))⁻¹ i k =
      ((gram2CutOp u).inverse (EuclideanSpace.single k (1 : ℂ))) i := by
  have hCoerc (v : EuclideanSpace ℂ (Fin 2)) : c_U * ‖v‖ ≤ ‖gram2CutOp u v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    · have hvPos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hInn : (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec u) *ᵥ (fun j => v j)).re ≤
          ‖v‖ * ‖gram2CutOp u v‖ := by
        have hEq : inner ℂ v (gram2CutOp u v) =
            star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec u) *ᵥ (fun j => v j) := by
          simp only [PiLp.inner_apply, gram2CutOp, dotProduct, Pi.star_apply, RCLike.inner_apply,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        calc
          (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec u) *ᵥ (fun j => v j)).re
            = (inner ℂ v (gram2CutOp u v)).re := by rw [hEq]
          _ ≤ ‖inner ℂ v (gram2CutOp u v)‖ := Complex.re_le_norm _
          _ ≤ ‖v‖ * ‖gram2CutOp u v‖ := norm_inner_le_norm v (gram2CutOp u v)
      have hSq := (hLow v).trans hInn
      exact le_of_mul_le_mul_right (by calc
        c_U * ‖v‖ * ‖v‖ = c_U * ‖v‖ ^ 2 := by ring
        _ ≤ ‖v‖ * ‖gram2CutOp u v‖ := hSq
        _ = ‖gram2CutOp u v‖ * ‖v‖ := mul_comm _ _) hvPos
  have hInj : Function.Injective (gram2CutOp u) := by
    intro v₁ v₂ h
    have hSub : gram2CutOp u (v₁ - v₂) = 0 := by rw [map_sub, h, sub_self]
    have h0 := hCoerc (v₁ - v₂)
    rw [hSub, norm_zero] at h0
    have hLe0 : ‖v₁ - v₂‖ ≤ 0 := nonpos_of_mul_nonpos_right h0 hcU
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hLe0 (norm_nonneg _)))
  have hSurj : Function.Surjective (gram2CutOp u).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hInj
  let eLin : EuclideanSpace ℂ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin 2) :=
    LinearEquiv.ofBijective (gram2CutOp u).toLinearMap ⟨hInj, hSurj⟩
  let R_inv : EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    eLin.symm.toLinearMap.toContinuousLinearMap
  have hTR : (gram2CutOp u).comp R_inv = ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 2)) := by
    apply ContinuousLinearMap.ext; intro w
    change eLin (eLin.symm w) = w
    exact eLin.apply_symm_apply w
  have hRT : R_inv.comp (gram2CutOp u) = ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin 2)) := by
    apply ContinuousLinearMap.ext; intro w
    change eLin.symm (eLin w) = w
    exact eLin.symm_apply_apply w
  have hInv : (gram2CutOp u).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse hTR hRT
  have hNorm : ‖(gram2CutOp u).inverse‖ ≤ c_U⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hcU.le) fun w => ?_
    have h1 := hCoerc ((gram2CutOp u).inverse w)
    rw [hInv.self_apply_inverse] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hcU.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hcU.ne', one_mul] at h2
  have hDetNe : (twoColumnGram (mat2OfVec u)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hvNe, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    let w : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 v
    have hw0 : gram2CutOp u w = 0 := by ext i; exact congrFun hv0 i
    have hEq0 : w = 0 := by
      have := congrArg (gram2CutOp u).inverse hw0
      rw [hInv.inverse_apply_self, map_zero] at this
      exact this
    exact hvNe (funext fun i => congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z i) hEq0)
  have hMulInv : twoColumnGram (mat2OfVec u) * (twoColumnGram (mat2OfVec u))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDetNe)
  refine ⟨hInv, hNorm, fun i k => ?_⟩
  let colK : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun j => (twoColumnGram (mat2OfVec u))⁻¹ j k)
  have hApply : gram2CutOp u colK = EuclideanSpace.single k (1 : ℂ) := by
    ext j
    have hEntry := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M j k) hMulInv
    change (twoColumnGram (mat2OfVec u) *ᵥ (fun l => (twoColumnGram (mat2OfVec u))⁻¹ l k)) j =
      Pi.single (M := fun _ : Fin 2 => ℂ) k (1 : ℂ) j
    rw [Pi.single_apply]
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, eq_comm] using hEntry
  have hBack : colK = (gram2CutOp u).inverse (EuclideanSpace.single k (1 : ℂ)) := by
    rw [← hApply, hInv.inverse_apply_self]
  exact congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z i) hBack

/-- **Quantitative Parameter-Space Jet Bound for `dualMat = (twoColumnGram U)⁻¹ * Uᴴ`**:
Works on ANY normed space `E_dom`, with zero compactness arguments! -/
theorem exists_dualMat_jet_bound {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    (n K : ℕ) (M_U c_U : ℝ) (hMU : 0 ≤ M_U) (hcU : 0 < c_U) :
    ∃ C_dual : ℝ, 0 < C_dual ∧
      ∀ {Ω Z : Set E_dom}, IsOpen Ω → Z ⊆ Ω →
      ∀ (w : {r : ℝ // 0 < r}) (U : E_dom → Mat2Vec n),
        ContDiffOn ℝ ∞ U Ω → WeightedJetBound K w Z U M_U →
        (∀ x ∈ Ω, ∀ v : EuclideanSpace ℂ (Fin 2),
          c_U * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec (U x)) *ᵥ (fun j => v j)).re) →
        ∀ (i : Fin 2) (j : Fin n),
          JetBudget K w Ω Z (fun x => ((twoColumnGram (mat2OfVec (U x)))⁻¹ * (mat2OfVec (U x))ᴴ) i j) C_dual := by
  let B := gram2CutBilin n
  let M_G : ℝ := (bilinOpNorm B + 1) * ((2 : ℝ) ^ K * M_U * M_U)
  let M_T : ℝ := M_G * c_U⁻¹
  let M_inv : ℝ := resolventJetCoeff M_T K * c_U⁻¹
  let C_dual : ℝ := (2 : ℝ) * ((2 : ℝ) ^ K * M_inv * M_U) + 1
  have hBGnn : 0 ≤ bilinOpNorm B := bilinOpNorm_nonneg B
  have hMGnn : 0 ≤ M_G := by dsimp only [M_G]; positivity
  have hMTnn : 0 ≤ M_T := by dsimp only [M_T]; positivity
  have hCdualPos : 0 < C_dual := by
    have : 0 ≤ M_inv := mul_nonneg (zero_le_one.trans (resolventJetCoeff_ge_one M_T K)) (inv_nonneg.mpr hcU.le)
    dsimp only [C_dual]; positivity
  refine ⟨C_dual, hCdualPos, ?_⟩
  intro Ω Z opΩ hZΩ w U hUsm hUjet hLow i j
  have hUbud : JetBudget K w Ω Z U M_U := ⟨hUsm.of_le (by simp), hUjet⟩
  have hGbud : JetBudget K w Ω Z (fun x => gram2CutOp (U x)) M_G := by
    have hB := jetBudget_bilinear_any opΩ hZΩ B hUbud hUbud
    refine jetBudget_congr opΩ hZΩ hB fun x _ => (gram2CutOp_eq_bilin (U x)).symm
  have hGsm : ContDiffOn ℝ ∞ (fun x => gram2CutOp (U x)) Ω := by
    have hEq : (fun x => gram2CutOp (U x)) = fun x => B (U x) (U x) := funext fun x => gram2CutOp_eq_bilin (U x)
    rw [hEq]
    exact (B.contDiff.comp_contDiffOn hUsm).clm_apply hUsm
  have hRes := iteratedFDeriv_resolvent_bound opΩ hZΩ
    (fun x => gram2CutOp (U x)) (fun x => (gram2CutOp (U x)).inverse) hGsm
    (fun x hx => (gram2CutOp_inv_entry hcU (hLow x hx)).1.self_comp_inverse)
    (fun x hx => (gram2CutOp_inv_entry hcU (hLow x hx)).1.inverse_comp_self)
    w K (inv_pos.mpr hcU) hMTnn
    (fun x hx => (gram2CutOp_inv_entry hcU (hLow x (hZΩ hx))).2.1)
    (fun k _ hk x hx => by
      have hStep := hGbud.2.2 k hk x hx
      have hDiv : M_T / c_U⁻¹ = M_G := by dsimp only [M_T]; field_simp [hcU.ne']
      rwa [hDiv])
  have hInvBud : JetBudget K w Ω Z (fun x => (gram2CutOp (U x)).inverse) M_inv :=
    ⟨hRes.1.of_le (by simp), hRes.2⟩
  have hTerm (k : Fin 2) :
      JetBudget K w Ω Z
        (fun x => (twoColumnGram (mat2OfVec (U x)))⁻¹ i k * conj (U x (j, k)))
        ((2 : ℝ) ^ K * M_inv * M_U) := by
    let evalIK : (EuclideanSpace ℂ (Fin 2) →L[ℝ] EuclideanSpace ℂ (Fin 2)) →L[ℝ] ℂ :=
      ((EuclideanSpace.proj (𝕜 := ℂ) i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace.single k (1 : ℂ)))
    have hSingleNorm : ‖EuclideanSpace.single k (1 : ℂ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hSq : ∑ j : Fin 2, ‖(EuclideanSpace.single k (1 : ℂ)).ofLp j‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single k]
        · change ‖Pi.single (M := fun _ : Fin 2 => ℂ) k (1 : ℂ) k‖ ^ 2 = 1
          simp [Pi.single_eq_same]
        · intro j _ hjk
          change ‖Pi.single (M := fun _ : Fin 2 => ℂ) k (1 : ℂ) j‖ ^ 2 = 0
          simp [Pi.single_eq_of_ne hjk]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      rw [hSq, Real.sqrt_one]
    have hEvalNorm : ‖evalIK‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
      rw [one_mul]
      calc
        ‖L (EuclideanSpace.single k (1 : ℂ)) i‖ ≤ ‖L (EuclideanSpace.single k (1 : ℂ))‖ :=
          PiLp.norm_apply_le _ i
        _ ≤ ‖L‖ * ‖EuclideanSpace.single k (1 : ℂ)‖ := L.le_opNorm _
        _ = ‖L‖ := by rw [hSingleNorm, mul_one]
    have hInvEntryRaw := jetBudget_clm opΩ hZΩ evalIK hInvBud
    have hInvEntry : JetBudget K w Ω Z (fun x => (twoColumnGram (mat2OfVec (U x)))⁻¹ i k) M_inv := by
      refine jetBudget_congr opΩ hZΩ (jetBudget_increase hInvEntryRaw
        ((mul_le_mul_of_nonneg_right hEvalNorm hInvBud.2.1).trans_eq (one_mul _))) fun x hx => ?_
      exact ((gram2CutOp_inv_entry hcU (hLow x hx)).2.2 i k).symm
    let conjProj : Mat2Vec n →L[ℝ] ℂ :=
      Complex.conjCLE.toContinuousLinearMap.comp
        ((EuclideanSpace.proj (𝕜 := ℂ) (j, k) : Mat2Vec n →L[ℂ] ℂ).restrictScalars ℝ)
    have hConjNorm : ‖conjProj‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
      rw [one_mul]
      change ‖conj (u (j, k))‖ ≤ ‖u‖
      rw [Complex.norm_conj]
      exact PiLp.norm_apply_le u (j, k)
    have hConjBud : JetBudget K w Ω Z (fun x => conj (U x (j, k))) M_U :=
      jetBudget_increase (jetBudget_clm opΩ hZΩ conjProj hUbud)
        ((mul_le_mul_of_nonneg_right hConjNorm hMU).trans_eq (one_mul _))
    exact JetBudget.bilinear opΩ hZΩ (complexSmulBilin (V := ℂ)) norm_complexSmulBilin_le_one hInvEntry hConjBud
  have hSum := jetBudget_sum opΩ hZΩ Finset.univ
    (fun k x => (twoColumnGram (mat2OfVec (U x)))⁻¹ i k * conj (U x (j, k)))
    (fun _ => (2 : ℝ) ^ K * M_inv * M_U) (fun k _ => hTerm k)
  have hEq : EqOn (fun x => ∑ k : Fin 2, (twoColumnGram (mat2OfVec (U x)))⁻¹ i k * conj (U x (j, k)))
      (fun x => ((twoColumnGram (mat2OfVec (U x)))⁻¹ * (mat2OfVec (U x))ᴴ) i j) Ω := by
    intro x _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, mat2OfVec]
  refine jetBudget_congr opΩ hZΩ (jetBudget_increase hSum ?_) hEq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  dsimp only [C_dual]; linarith

private lemma cartesianPrimitive_part1_deg {n : ℕ} (D₀ : ℕ)
    (U : Matrix (Fin n) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin n) ℂ)
    (j : Fin 2) (f : MvPolynomial (Fin n) ℂ) (hf : f.totalDegree ≤ D₀ + 1) :
    (slicePrimitive (gaussianPolynomialDerivative 1 (U.col j)) (sliceCoordinate 1 V j) (D₀ + 2) 0 f).totalDegree ≤
      D₀ + 2 := by
  have hSliceDeg : ∀ N k (g : MvPolynomial (Fin n) ℂ), g.totalDegree ≤ D₀ + 1 - k → k + N ≤ D₀ + 2 →
      (slicePrimitive (gaussianPolynomialDerivative 1 (U.col j)) (sliceCoordinate 1 V j) N k g).totalDegree ≤
        D₀ + 2 := by
    intro N; induction N with
    | zero => intro _ _ _ _; simp [slicePrimitive]
    | succ N ih =>
      intro k g hg hkN
      have hCoordDeg : (sliceCoordinate 1 V j).totalDegree ≤ 1 := by
        dsimp only [sliceCoordinate]; rw [smul_eq_C_mul]
        refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
        exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add, totalDegree_X])
      dsimp only [slicePrimitive]; rw [smul_eq_C_mul]
      refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        have hP := (totalDegree_pow _ (k + 1)).trans (Nat.mul_le_mul_left (k + 1) hCoordDeg)
        omega
      · by_cases hkD : k ≤ D₀
        · have hG' : g.totalDegree ≤ (D₀ + 1 - (k + 1)) + 1 := by omega
          have hDer := (mem_restrictTotalDegree _ _ _).mp
            (gaussian_derivative_mem _ 1 (U.col j) ((mem_restrictTotalDegree _ _ _).mpr hG'))
          exact ih (k + 1) _ hDer (by omega)
        · have hDeg0 : g.totalDegree = 0 := Nat.eq_zero_of_le_zero (by omega)
          have h0 : gaussianPolynomialDerivative 1 (U.col j) g = 0 := by
            rw [totalDegree_eq_zero_iff_eq_C.mp hDeg0]
            change ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i, C ((U.col j) i) * pderiv i (C (g.coeff 0)) = 0
            simp
          rw [h0]; exact ih (k + 1) 0 (by simp) (by omega)
  exact hSliceDeg (D₀ + 2) 0 f (by simpa using hf) (by omega)

private lemma cartesianPrimitive_deg_le {n : ℕ} (D₀ : ℕ)
    (U : Matrix (Fin n) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin n) ℂ)
    {f₁ f₂ : MvPolynomial (Fin n) ℂ} (hf₁ : f₁.totalDegree ≤ D₀ + 1) (hf₂ : f₂.totalDegree ≤ D₀ + 1) :
    (cartesianPrimitive (D₀ + 1) 1 U V f₁ f₂).totalDegree ≤ D₀ + 2 := by
  dsimp only [cartesianPrimitive]
  have hP1 := cartesianPrimitive_part1_deg D₀ U V 0 f₁ hf₁
  have hSub : (f₂ - gaussianPolynomialDerivative 1 (U.col 1)
      (slicePrimitive (gaussianPolynomialDerivative 1 (U.col 0)) (sliceCoordinate 1 V 0) (D₀ + 2) 0 f₁)).totalDegree ≤
      D₀ + 1 :=
    (totalDegree_sub _ _).trans (max_le hf₂
      ((mem_restrictTotalDegree _ _ _).mp (gaussian_derivative_mem (D₀ + 1) 1 _ ((mem_restrictTotalDegree _ _ _).mpr hP1))))
  have hP2 := cartesianPrimitive_part1_deg D₀ U V 1 _ hSub
  exact (totalDegree_add _ _).trans (max_le hP1 hP2)

private def cpNormX (n : ℕ) : ℝ :=
  ∑ i : Fin n, ‖polyCutVec 1 (X i : MvPolynomial (Fin n) ℂ)‖

private def cpCoordConst (n K : ℕ) (C_dual : ℝ) : ℝ :=
  (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ K * C_dual * cpNormX n) + 1

private lemma cpCoordConst_pos (n K : ℕ) {C_dual : ℝ} (hC : 0 ≤ C_dual) :
    0 < cpCoordConst n K C_dual := by
  dsimp only [cpCoordConst, cpNormX]; positivity

private def cpPderNorm (n d : ℕ) : ℝ :=
  ∑ i : Fin n, ‖polyPderivCLM (n := n) d i‖

private def cpGderConst (n K : ℕ) (M_U : ℝ) (d : ℕ) : ℝ :=
  Real.sqrt 2 * ((2 : ℝ) ^ K * M_U * cpPderNorm n d) + 1

private lemma cpGderConst_pos (n K : ℕ) {M_U : ℝ} (hM : 0 ≤ M_U) (d : ℕ) :
    0 < cpGderConst n K M_U d := by
  dsimp only [cpGderConst, cpPderNorm]; positivity

private def cpBmul (n d₁ d₂ : ℕ) : ℝ :=
  bilinOpNorm (polyMulBilin (n := n) d₁ d₂) + 1

private def cpCoordPowCap (n K : ℕ) (C_coord : ℝ) : ℕ → ℝ
  | 0 => ‖polyCutVec (n := n) 0 (1 : MvPolynomial (Fin n) ℂ)‖ + 1
  | r + 1 => cpBmul n r 1 * ((2 : ℝ) ^ K * cpCoordPowCap n K C_coord r * C_coord)

private lemma cpCoordPowCap_pos (n K : ℕ) {C_coord : ℝ} (hC : 0 < C_coord) :
    ∀ r, 0 < cpCoordPowCap n K C_coord r
  | 0 => by dsimp only [cpCoordPowCap]; positivity
  | r + 1 => by
    have ih := cpCoordPowCap_pos n K hC r
    have hB := bilinOpNorm_nonneg (polyMulBilin (n := n) r 1)
    dsimp only [cpCoordPowCap, cpBmul]; positivity

private def cpSliceFactor (n D₀ K : ℕ) (C_coord M_U : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | N + 1, k =>
    let d_rem := D₀ + 1 - k
    let m1 := cpBmul n (k + 1) d_rem * ((2 : ℝ) ^ K * cpCoordPowCap n K C_coord (k + 1))
    let e1 : ℝ := if hLe : (k + 1) + d_rem ≤ D₀ + 2 then ‖cutEmbed (n := n) hLe‖ + 1 else 1
    let m2 := cpSliceFactor n D₀ K C_coord M_U N (k + 1) * cpGderConst n K M_U (d_rem - 1)
    e1 * m1 + m2 + 1

private lemma cpSliceFactor_pos (n D₀ K : ℕ) {C_coord M_U : ℝ} (hC : 0 < C_coord) (hMU : 0 ≤ M_U) :
    ∀ N k, 0 < cpSliceFactor n D₀ K C_coord M_U N k
  | 0, _ => zero_lt_one
  | N + 1, k => by
    have h1 := cpCoordPowCap_pos n K hC (k + 1)
    have h2 := cpSliceFactor_pos n D₀ K hC hMU N (k + 1)
    have h3 := cpGderConst_pos n K hMU (D₀ + 1 - k - 1)
    have h4 := bilinOpNorm_nonneg (polyMulBilin (n := n) (k + 1) (D₀ + 1 - k))
    dsimp only [cpSliceFactor, cpBmul]
    split_ifs <;> positivity

private lemma cp_sliceCoordinate_deg {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℂ) (j : Fin 2) :
    (sliceCoordinate 1 M j).totalDegree ≤ 1 := by
  dsimp only [sliceCoordinate]; rw [smul_eq_C_mul]
  refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add, totalDegree_X])

private lemma cp_sliceCoordinate_jet {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    {n K : ℕ} {Ω Z : Set E_dom} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    {w : {r : ℝ // 0 < r}} {C_dual : ℝ} (hCdual : 0 ≤ C_dual)
    {dualM : E_dom → Matrix (Fin 2) (Fin n) ℂ}
    (hDual : ∀ j i, JetBudget K w Ω Z (fun x => dualM x j i) C_dual) (j : Fin 2) :
    JetBudget K w Ω Z (fun x => polyCutVec 1 (sliceCoordinate 1 (dualM x) j)) (cpCoordConst n K C_dual) := by
  have hTerm (i : Fin n) :
      JetBudget K w Ω Z (fun x => (dualM x j i) • polyCutVec 1 (X i : MvPolynomial (Fin n) ℂ))
        ((2 : ℝ) ^ K * C_dual * ‖polyCutVec 1 (X i : MvPolynomial (Fin n) ℂ)‖) :=
    JetBudget.bilinear opΩ hZΩ (complexSmulBilin (V := CutSpace n 1)) norm_complexSmulBilin_le_one
      (hDual j i) (jetBudget_const K w Ω Z _)
  have hSum := jetBudget_sum opΩ hZΩ Finset.univ
    (fun i x => (dualM x j i) • polyCutVec 1 (X i : MvPolynomial (Fin n) ℂ))
    (fun i => (2 : ℝ) ^ K * C_dual * ‖polyCutVec 1 (X i : MvPolynomial (Fin n) ℂ)‖)
    (fun i _ => hTerm i)
  have hSumEq : ∑ i : Fin n, (2 : ℝ) ^ K * C_dual * ‖polyCutVec 1 (X i : MvPolynomial (Fin n) ℂ)‖ =
      (2 : ℝ) ^ K * C_dual * cpNormX n := by
    dsimp only [cpNormX]; rw [← Finset.mul_sum]
  rw [hSumEq] at hSum
  let scCLM : CutSpace n 1 →L[ℝ] CutSpace n 1 :=
    complexSmulBilin (((Real.sqrt (2 * 1) : ℝ) : ℂ)⁻¹)
  have hScNorm : ‖scCLM‖ ≤ (Real.sqrt 2)⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [show scCLM v = (((Real.sqrt (2 * 1) : ℝ) : ℂ)⁻¹) • v from rfl, norm_smul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one]
  have hScaled := jetBudget_increase (jetBudget_clm opΩ hZΩ scCLM hSum) (by
    calc
      ‖scCLM‖ * ((2 : ℝ) ^ K * C_dual * cpNormX n)
        ≤ (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ K * C_dual * cpNormX n) :=
          mul_le_mul_of_nonneg_right hScNorm (by dsimp only [cpNormX]; positivity)
      _ ≤ cpCoordConst n K C_dual := by dsimp only [cpCoordConst]; linarith)
  refine jetBudget_congr opΩ hZΩ hScaled fun x _ => ?_
  change (((Real.sqrt (2 * 1) : ℝ) : ℂ)⁻¹) • ∑ i : Fin n, dualM x j i • polyCutVec 1 (X i) =
    polyCutVec 1 (sliceCoordinate 1 (dualM x) j)
  have hEqSC : sliceCoordinate 1 (dualM x) j =
      (((Real.sqrt (2 * 1) : ℝ) : ℂ)⁻¹) • ∑ i : Fin n, C (dualM x j i) * X i := rfl
  rw [hEqSC, polyCutVec_smul_complex, polyCutVec_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (polyCutVec_C_mul 1 (dualM x j i) (X i)).symm

private lemma cp_sliceCoordinate_pow_jet {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    {n K : ℕ} {Ω Z : Set E_dom} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    {w : {r : ℝ // 0 < r}} {C_coord : ℝ}
    {dualM : E_dom → Matrix (Fin 2) (Fin n) ℂ}
    (hCoord : ∀ j, JetBudget K w Ω Z (fun x => polyCutVec 1 (sliceCoordinate 1 (dualM x) j)) C_coord)
    (j : Fin 2) :
    ∀ r : ℕ, JetBudget K w Ω Z (fun x => polyCutVec r ((sliceCoordinate 1 (dualM x) j) ^ r))
      (cpCoordPowCap n K C_coord r)
  | 0 => by
    simpa only [pow_zero] using
      jetBudget_increase (jetBudget_const K w Ω Z (polyCutVec (n := n) 0 (1 : MvPolynomial (Fin n) ℂ)))
        (by dsimp only [cpCoordPowCap]; linarith)
  | r + 1 => by
    have ih := cp_sliceCoordinate_pow_jet opΩ hZΩ hCoord j r
    have hBil := jetBudget_bilinear_any opΩ hZΩ (polyMulBilin (n := n) r 1) ih (hCoord j)
    refine jetBudget_congr opΩ hZΩ hBil fun x _ => ?_
    have hDeg1 := cp_sliceCoordinate_deg (dualM x) j
    have hDegR : ((sliceCoordinate 1 (dualM x) j) ^ r).totalDegree ≤ r := by
      simpa only [mul_one] using (totalDegree_pow _ r).trans (Nat.mul_le_mul_left r hDeg1)
    have hDegR1 : ((sliceCoordinate 1 (dualM x) j) ^ (r + 1)).totalDegree ≤ r + 1 := by
      simpa only [mul_one] using (totalDegree_pow _ (r + 1)).trans (Nat.mul_le_mul_left (r + 1) hDeg1)
    apply (cutSpaceEquiv n (r + 1)).injective; apply Subtype.ext
    rw [polyMulBilin_apply, cutSpaceEquiv_polyCutVec hDegR, cutSpaceEquiv_polyCutVec hDeg1,
      ← pow_succ, cutSpaceEquiv_polyCutVec hDegR1]

private lemma cp_gaussianPolyDeriv_jet {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    {n K : ℕ} {Ω Z : Set E_dom} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    {w : {r : ℝ // 0 < r}} {U : E_dom → Mat2Vec n} {M_U : ℝ} (hMU : 0 ≤ M_U)
    (hUbud : JetBudget K w Ω Z U M_U)
    (j : Fin 2) (d : ℕ) (f : E_dom → MvPolynomial (Fin n) ℂ) (M_f : ℝ) (hMf : 0 ≤ M_f)
    (hDegF : ∀ x ∈ Ω, (f x).totalDegree ≤ d + 1)
    (hfBud : JetBudget K w Ω Z (fun x => polyCutVec (d + 1) (f x)) M_f) :
    JetBudget K w Ω Z
      (fun x => polyCutVec d (gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col j) (f x)))
      (cpGderConst n K M_U d * M_f) := by
  have hTerm (i : Fin n) :
      JetBudget K w Ω Z
        (fun x => U x (i, j) • polyPderivCLM d i (polyCutVec (d + 1) (f x)))
        ((2 : ℝ) ^ K * M_U * (‖polyPderivCLM (n := n) d i‖ * M_f)) := by
    have hUi : JetBudget K w Ω Z (fun x => U x (i, j)) M_U :=
      jetBudget_increase (jetBudget_clm opΩ hZΩ
        ((EuclideanSpace.proj (𝕜 := ℂ) (i, j) : Mat2Vec n →L[ℂ] ℂ).restrictScalars ℝ) hUbud) (by
        have hP : ‖((EuclideanSpace.proj (𝕜 := ℂ) (i, j) : Mat2Vec n →L[ℂ] ℂ).restrictScalars ℝ)‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
            rw [one_mul]; exact PiLp.norm_apply_le u (i, j)
        exact (mul_le_mul_of_nonneg_right hP hMU).trans_eq (one_mul _))
    exact JetBudget.bilinear opΩ hZΩ (complexSmulBilin (V := CutSpace n d)) norm_complexSmulBilin_le_one
      hUi (jetBudget_clm opΩ hZΩ (polyPderivCLM d i) hfBud)
  have hSum := jetBudget_sum opΩ hZΩ Finset.univ
    (fun i x => U x (i, j) • polyPderivCLM d i (polyCutVec (d + 1) (f x)))
    (fun i => (2 : ℝ) ^ K * M_U * (‖polyPderivCLM (n := n) d i‖ * M_f))
    (fun i _ => hTerm i)
  have hSumEq : ∑ i : Fin n, (2 : ℝ) ^ K * M_U * (‖polyPderivCLM (n := n) d i‖ * M_f) =
      ((2 : ℝ) ^ K * M_U * cpPderNorm n d) * M_f := by
    dsimp only [cpPderNorm]; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hSumEq] at hSum
  let scCLM : CutSpace n d →L[ℝ] CutSpace n d := complexSmulBilin ((Real.sqrt (2 * 1) : ℝ) : ℂ)
  have hScNorm : ‖scCLM‖ ≤ Real.sqrt 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
    rw [show scCLM v = ((Real.sqrt (2 * 1) : ℝ) : ℂ) • v from rfl, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one]
  have hScaled := jetBudget_increase (jetBudget_clm opΩ hZΩ scCLM hSum) (by
    have h1 : Real.sqrt 2 * ((2 : ℝ) ^ K * M_U * cpPderNorm n d) ≤ cpGderConst n K M_U d := by
      dsimp only [cpGderConst]; linarith
    calc
      ‖scCLM‖ * (((2 : ℝ) ^ K * M_U * cpPderNorm n d) * M_f)
        ≤ Real.sqrt 2 * (((2 : ℝ) ^ K * M_U * cpPderNorm n d) * M_f) :=
          mul_le_mul_of_nonneg_right hScNorm (by dsimp only [cpPderNorm]; positivity)
      _ = (Real.sqrt 2 * ((2 : ℝ) ^ K * M_U * cpPderNorm n d)) * M_f := by ring
      _ ≤ cpGderConst n K M_U d * M_f := mul_le_mul_of_nonneg_right h1 hMf)
  refine jetBudget_congr opΩ hZΩ hScaled fun x hx => ?_
  have hEqP (i : Fin n) : polyPderivCLM d i (polyCutVec (d + 1) (f x)) = polyCutVec d (pderiv i (f x)) := by
    simp only [polyPderivCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      cutSpaceEquiv_polyCutVec (hDegF x hx)]
  change ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, U x (i, j) • polyPderivCLM d i (polyCutVec (d + 1) (f x)) = _
  simp_rw [hEqP]
  have hEqGD : gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col j) (f x) =
      ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (U x (i, j)) * pderiv i (f x) := rfl
  rw [hEqGD, polyCutVec_smul_complex, polyCutVec_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (polyCutVec_C_mul d (U x (i, j)) (pderiv i (f x))).symm

private lemma cp_slicePrimitive_zero {n : ℕ} (D_op : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ)
    (coord : MvPolynomial (Fin n) ℂ) :
    ∀ M_n k_n, slicePrimitive D_op coord M_n k_n 0 = 0
  | 0, _ => rfl
  | M_n + 1, k_n => by simp [slicePrimitive, map_zero, cp_slicePrimitive_zero D_op coord M_n]

private lemma cp_slicePrimitive_jet {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    {n D₀ K : ℕ} {Ω Z : Set E_dom} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    {w : {r : ℝ // 0 < r}} {U : E_dom → Mat2Vec n} {dualM : E_dom → Matrix (Fin 2) (Fin n) ℂ}
    {C_coord M_U : ℝ} (hCcoord : 0 < C_coord) (hMU : 0 ≤ M_U)
    (hUbud : JetBudget K w Ω Z U M_U)
    (hCoord : ∀ j, JetBudget K w Ω Z (fun x => polyCutVec 1 (sliceCoordinate 1 (dualM x) j)) C_coord) :
    ∀ (N : ℕ) (j : Fin 2) (k : ℕ) (f : E_dom → MvPolynomial (Fin n) ℂ) (M_f : ℝ),
      0 ≤ M_f →
      (∀ x ∈ Ω, (f x).totalDegree ≤ D₀ + 1 - k) →
      JetBudget K w Ω Z (fun x => polyCutVec (D₀ + 1 - k) (f x)) M_f →
      (k + N ≤ D₀ + 2) →
      JetBudget K w Ω Z (fun x =>
        polyCutVec (D₀ + 2) (slicePrimitive (gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col j))
          (sliceCoordinate 1 (dualM x) j) N k (f x)))
        (cpSliceFactor n D₀ K C_coord M_U N k * M_f)
  | 0, j, k, f, M_f, hMf, _, _, _ => by
    simp only [slicePrimitive, cpSliceFactor, one_mul]
    simpa only [polyCutVec_zero] using
      jetBudget_increase (jetBudget_const K w Ω Z (0 : CutSpace n (D₀ + 2))) (by rw [norm_zero]; exact hMf)
  | N + 1, j, k, f, M_f, hMf, hDegF, hfBud, hkN => by
    let d_rem := D₀ + 1 - k
    have hLeD2 : (k + 1) + d_rem ≤ D₀ + 2 := by dsimp only [d_rem]; omega
    have hMul := jetBudget_bilinear_any opΩ hZΩ (polyMulBilin (n := n) (k + 1) d_rem)
      (cp_sliceCoordinate_pow_jet opΩ hZΩ hCoord j (k + 1)) hfBud
    have hEmb1 := jetBudget_clm opΩ hZΩ (cutEmbed (n := n) hLeD2) hMul
    have hTerm1Eq : EqOn (fun x => cutEmbed hLeD2
          (polyMulBilin (k + 1) d_rem (polyCutVec (k + 1) ((sliceCoordinate 1 (dualM x) j) ^ (k + 1)))
            (polyCutVec d_rem (f x))))
        (fun x => polyCutVec (D₀ + 2) ((sliceCoordinate 1 (dualM x) j) ^ (k + 1) * f x)) Ω := by
      intro x hx
      have hDeg1 := cp_sliceCoordinate_deg (dualM x) j
      have hDegK1 : ((sliceCoordinate 1 (dualM x) j) ^ (k + 1)).totalDegree ≤ k + 1 := by
        simpa only [mul_one] using (totalDegree_pow _ (k + 1)).trans (Nat.mul_le_mul_left (k + 1) hDeg1)
      have hDegProd : ((sliceCoordinate 1 (dualM x) j) ^ (k + 1) * f x).totalDegree ≤ (k + 1) + d_rem :=
        (totalDegree_mul _ _).trans (Nat.add_le_add hDegK1 (hDegF x hx))
      apply (cutSpaceEquiv n (D₀ + 2)).injective; apply Subtype.ext
      rw [cutEmbed_apply, polyMulBilin_apply, cutSpaceEquiv_polyCutVec hDegK1,
        cutSpaceEquiv_polyCutVec (hDegF x hx), cutSpaceEquiv_polyCutVec (hDegProd.trans hLeD2)]
    have hTerm1 := jetBudget_congr opΩ hZΩ hEmb1 hTerm1Eq
    have hTerm2 : JetBudget K w Ω Z (fun x =>
        polyCutVec (D₀ + 2) (slicePrimitive (gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col j))
          (sliceCoordinate 1 (dualM x) j) N (k + 1)
          (gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col j) (f x))))
        (cpSliceFactor n D₀ K C_coord M_U N (k + 1) * cpGderConst n K M_U (d_rem - 1) * M_f) := by
      by_cases hkLim : k ≤ D₀
      · have hdEq : D₀ + 1 - k = (D₀ + 1 - (k + 1)) + 1 := by omega
        have hdSub : d_rem - 1 = D₀ + 1 - (k + 1) := by dsimp only [d_rem]; omega
        have hDegF' : ∀ x ∈ Ω, (f x).totalDegree ≤ (D₀ + 1 - (k + 1)) + 1 := fun x hx => by
          rw [← hdEq]; exact hDegF x hx
        have hfBud' : JetBudget K w Ω Z (fun x => polyCutVec ((D₀ + 1 - (k + 1)) + 1) (f x)) M_f := by
          rw [← hdEq]; exact hfBud
        have hDer := cp_gaussianPolyDeriv_jet opΩ hZΩ hMU hUbud j (D₀ + 1 - (k + 1)) f M_f hMf hDegF' hfBud'
        have hDegDer : ∀ x ∈ Ω, (gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col j) (f x)).totalDegree ≤
            D₀ + 1 - (k + 1) := fun x hx =>
          (mem_restrictTotalDegree _ _ _).mp
            (gaussian_derivative_mem _ 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hDegF' x hx)))
        have hRec := cp_slicePrimitive_jet opΩ hZΩ hCcoord hMU hUbud hCoord N j (k + 1) _
          (cpGderConst n K M_U (D₀ + 1 - (k + 1)) * M_f)
          (mul_nonneg (cpGderConst_pos n K hMU _).le hMf) hDegDer hDer (by omega)
        rw [hdSub]
        exact jetBudget_increase hRec (by rw [mul_assoc])
      · have hd0 : D₀ + 1 - k = 0 := by omega
        have hZeroDer (x : E_dom) (hx : x ∈ Ω) :
            gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col j) (f x) = 0 := by
          have hDeg0 : (f x).totalDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hDegF x hx)
          rw [totalDegree_eq_zero_iff_eq_C.mp hDeg0]
          change ((Real.sqrt (2 * 1) : ℝ) : ℂ) •
            ∑ i, C (((mat2OfVec (U x)).col j) i) * pderiv i (C ((f x).coeff 0)) = 0
          simp
        refine jetBudget_congr opΩ hZΩ (jetBudget_increase (jetBudget_const K w Ω Z (0 : CutSpace n (D₀ + 2)))
          (by rw [norm_zero]
              exact mul_nonneg (mul_nonneg (cpSliceFactor_pos n D₀ K hCcoord hMU N (k + 1)).le
                (cpGderConst_pos n K hMU _).le) hMf)) ?_
        intro x hx
        change (0 : CutSpace n (D₀ + 2)) = polyCutVec (D₀ + 2) _
        rw [hZeroDer x hx, cp_slicePrimitive_zero, polyCutVec_zero]
    have hDiff := jetBudget_sub opΩ hZΩ hTerm1 hTerm2
    let invK : CutSpace n (D₀ + 2) →L[ℝ] CutSpace n (D₀ + 2) :=
      complexSmulBilin ((((k + 1 : ℕ) : ℂ))⁻¹)
    have hInvKNorm : ‖invK‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [show invK v = ((((k + 1 : ℕ) : ℂ))⁻¹) • v from rfl, norm_smul, norm_inv,
        Complex.norm_natCast, one_mul]
      have hGe1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
      exact mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ hGe1)
    have hFinal := jetBudget_clm opΩ hZΩ invK hDiff
    have hBd : ‖invK‖ * (‖cutEmbed (n := n) hLeD2‖ *
          ((bilinOpNorm (polyMulBilin (n := n) (k + 1) d_rem) + 1) * ((2 : ℝ) ^ K * cpCoordPowCap n K C_coord (k + 1) * M_f)) +
          cpSliceFactor n D₀ K C_coord M_U N (k + 1) * cpGderConst n K M_U (d_rem - 1) * M_f) ≤
        cpSliceFactor n D₀ K C_coord M_U (N + 1) k * M_f := by
      let m1 := cpBmul n (k + 1) d_rem * ((2 : ℝ) ^ K * cpCoordPowCap n K C_coord (k + 1))
      let m2 := cpSliceFactor n D₀ K C_coord M_U N (k + 1) * cpGderConst n K M_U (d_rem - 1)
      have hm1NN : 0 ≤ m1 := by
        have hB := bilinOpNorm_nonneg (polyMulBilin (n := n) (k + 1) d_rem)
        dsimp only [m1, cpBmul]
        have := cpCoordPowCap_pos n K hCcoord (k + 1); positivity
      have hm2NN : 0 ≤ m2 :=
        mul_nonneg (cpSliceFactor_pos n D₀ K hCcoord hMU N (k + 1)).le (cpGderConst_pos n K hMU _).le
      have hRewrite : ‖cutEmbed (n := n) hLeD2‖ *
          ((bilinOpNorm (polyMulBilin (n := n) (k + 1) d_rem) + 1) * ((2 : ℝ) ^ K * cpCoordPowCap n K C_coord (k + 1) * M_f)) +
          cpSliceFactor n D₀ K C_coord M_U N (k + 1) * cpGderConst n K M_U (d_rem - 1) * M_f =
          (‖cutEmbed (n := n) hLeD2‖ * m1 + m2) * M_f := by
        dsimp only [m1, m2, cpBmul]; ring
      have hStepEq : cpSliceFactor n D₀ K C_coord M_U (N + 1) k =
          (‖cutEmbed (n := n) hLeD2‖ + 1) * m1 + m2 + 1 := by
        have hLe' : (k + 1) + (D₀ + 1 - k) ≤ D₀ + 2 := hLeD2
        unfold cpSliceFactor
        dsimp only [m1, m2, d_rem]
        simp only [hLe', ↓reduceDIte]
      rw [hRewrite, hStepEq]
      have hCoeLe : ‖cutEmbed (n := n) hLeD2‖ * m1 + m2 ≤ (‖cutEmbed (n := n) hLeD2‖ + 1) * m1 + m2 + 1 := by
        linarith only [hm1NN]
      have hProdNN : 0 ≤ (‖cutEmbed (n := n) hLeD2‖ * m1 + m2) * M_f :=
        mul_nonneg (add_nonneg (mul_nonneg (norm_nonneg _) hm1NN) hm2NN) hMf
      calc
        ‖invK‖ * ((‖cutEmbed (n := n) hLeD2‖ * m1 + m2) * M_f)
          ≤ 1 * ((‖cutEmbed (n := n) hLeD2‖ * m1 + m2) * M_f) :=
            mul_le_mul_of_nonneg_right hInvKNorm hProdNN
        _ = (‖cutEmbed (n := n) hLeD2‖ * m1 + m2) * M_f := one_mul _
        _ ≤ ((‖cutEmbed (n := n) hLeD2‖ + 1) * m1 + m2 + 1) * M_f :=
            mul_le_mul_of_nonneg_right hCoeLe hMf
    refine jetBudget_congr opΩ hZΩ (jetBudget_increase hFinal hBd) fun x _ => ?_
    dsimp only [slicePrimitive, invK, complexSmulBilin, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.lsmul_apply]
    rw [← polyCutVec_sub, ← polyCutVec_smul_complex, Nat.cast_add, Nat.cast_one]

/-- **Quantitative Parameter-Space Jet Bound for `cartesianPrimitive`**:
If `U` satisfies `WeightedJetBound K w Z U M_U` and uniform Gram coercivity `c_U`, and `g₁, g₂`
satisfy `JetBudget K w Ω Z` bounded by `M_g`, then `cartesianPrimitive` satisfies `JetBudget K w Ω Z`
bounded by `C_prim * M_g` with pure Stage-A constant `C_prim`! -/
theorem exists_cartesianPrimitive_jet_bound {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    (n D₀ K : ℕ) (M_U c_U : ℝ) (hMU : 0 ≤ M_U) (hcU : 0 < c_U) :
    ∃ C_prim : ℝ, 0 < C_prim ∧
      ∀ {Ω Z : Set E_dom}, IsOpen Ω → Z ⊆ Ω →
      ∀ (w : {r : ℝ // 0 < r}) (U : E_dom → Mat2Vec n),
        ContDiffOn ℝ ∞ U Ω → WeightedJetBound K w Z U M_U →
        (∀ x ∈ Ω, ∀ v : EuclideanSpace ℂ (Fin 2),
          c_U * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec (U x)) *ᵥ (fun j => v j)).re) →
      ∀ (g₁ g₂ : E_dom → MvPolynomial (Fin n) ℂ) (M_g : ℝ), 0 ≤ M_g →
        (∀ x ∈ Ω, (g₁ x).totalDegree ≤ D₀ + 1 ∧ (g₂ x).totalDegree ≤ D₀ + 1) →
        JetBudget K w Ω Z (fun x => polyCutVec (D₀ + 1) (g₁ x)) M_g →
        JetBudget K w Ω Z (fun x => polyCutVec (D₀ + 1) (g₂ x)) M_g →
        JetBudget K w Ω Z (fun x =>
          polyCutVec (D₀ + 2) (cartesianPrimitive (D₀ + 1) 1 (mat2OfVec (U x))
            ((twoColumnGram (mat2OfVec (U x)))⁻¹ * (mat2OfVec (U x))ᴴ) (g₁ x) (g₂ x))) (C_prim * M_g) := by
  classical
  obtain ⟨C_dual, hCdual, hDualJet⟩ := exists_dualMat_jet_bound (E_dom := E_dom) n K M_U c_U hMU hcU
  let C_coord := cpCoordConst n K C_dual
  have hCcoordPos : 0 < C_coord := cpCoordConst_pos n K hCdual.le
  let S_fac := cpSliceFactor n D₀ K C_coord M_U (D₀ + 2) 0
  have hSfacPos : 0 < S_fac := cpSliceFactor_pos n D₀ K hCcoordPos hMU (D₀ + 2) 0
  have hGderPos : 0 < cpGderConst n K M_U (D₀ + 1) := cpGderConst_pos n K hMU (D₀ + 1)
  let C_sub : ℝ := 1 + cpGderConst n K M_U (D₀ + 1) * S_fac
  have hCsubPos : 0 < C_sub := by dsimp only [C_sub]; positivity
  let C_prim : ℝ := S_fac + S_fac * C_sub + 1
  have hCprimPos : 0 < C_prim := by dsimp only [C_prim]; positivity
  refine ⟨C_prim, hCprimPos, ?_⟩
  intro Ω Z opΩ hZΩ w U hUsm hUjet hLow g₁ g₂ M_g hMg hDeg hg₁ hg₂
  have hUbud : JetBudget K w Ω Z U M_U := ⟨hUsm.of_le (by simp), hUjet⟩
  let dualM (x : E_dom) : Matrix (Fin 2) (Fin n) ℂ :=
    (twoColumnGram (mat2OfVec (U x)))⁻¹ * (mat2OfVec (U x))ᴴ
  have hCoordBud (j : Fin 2) :
      JetBudget K w Ω Z (fun x => polyCutVec 1 (sliceCoordinate 1 (dualM x) j)) C_coord :=
    cp_sliceCoordinate_jet opΩ hZΩ hCdual.le (fun j' i' => hDualJet opΩ hZΩ w U hUsm hUjet hLow j' i') j
  have hPart1 := cp_slicePrimitive_jet opΩ hZΩ hCcoordPos hMU hUbud hCoordBud
    (D₀ + 2) 0 0 g₁ M_g hMg (fun x hx => by simpa using (hDeg x hx).1)
    (by simpa using hg₁) (by omega)
  have hDegPart1 : ∀ x ∈ Ω, (slicePrimitive (gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col 0))
      (sliceCoordinate 1 (dualM x) 0) (D₀ + 2) 0 (g₁ x)).totalDegree ≤ D₀ + 2 :=
    fun x hx => cartesianPrimitive_part1_deg D₀ (mat2OfVec (U x)) (dualM x) 0 (g₁ x) (hDeg x hx).1
  have hDerP1 := cp_gaussianPolyDeriv_jet opΩ hZΩ hMU hUbud 1 (D₀ + 1) _ (S_fac * M_g)
    (mul_nonneg hSfacPos.le hMg) hDegPart1 hPart1
  have hSub := jetBudget_sub opΩ hZΩ hg₂ hDerP1
  have hSubEq : M_g + cpGderConst n K M_U (D₀ + 1) * (S_fac * M_g) = C_sub * M_g := by
    dsimp only [C_sub]; ring
  have hSub' : JetBudget K w Ω Z (fun x => polyCutVec (D₀ + 1)
      (g₂ x - gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col 1)
        (slicePrimitive (gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col 0))
          (sliceCoordinate 1 (dualM x) 0) (D₀ + 2) 0 (g₁ x)))) (C_sub * M_g) :=
    jetBudget_congr opΩ hZΩ (jetBudget_increase hSub (le_of_eq hSubEq)) fun x _ => (polyCutVec_sub _ _ _).symm
  have hDegSub : ∀ x ∈ Ω, (g₂ x - gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col 1)
      (slicePrimitive (gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col 0))
        (sliceCoordinate 1 (dualM x) 0) (D₀ + 2) 0 (g₁ x))).totalDegree ≤ D₀ + 1 := by
    intro x hx
    refine (totalDegree_sub _ _).trans (max_le (hDeg x hx).2 ?_)
    exact (mem_restrictTotalDegree _ _ _).mp
      (gaussian_derivative_mem (D₀ + 1) 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hDegPart1 x hx)))
  have hPart2 := cp_slicePrimitive_jet opΩ hZΩ hCcoordPos hMU hUbud hCoordBud
    (D₀ + 2) 1 0 _ (C_sub * M_g) (mul_nonneg hCsubPos.le hMg)
    (fun x hx => by simpa using hDegSub x hx) (by simpa using hSub') (by omega)
  have hTot := jetBudget_add opΩ hZΩ hPart1 hPart2
  have hTotBd : S_fac * M_g + S_fac * (C_sub * M_g) ≤ C_prim * M_g := by
    have hEq : S_fac * M_g + S_fac * (C_sub * M_g) = (S_fac + S_fac * C_sub) * M_g := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_right (by dsimp only [C_prim]; linarith) hMg
  refine jetBudget_congr opΩ hZΩ (jetBudget_increase hTot hTotBd) fun x _ => ?_
  exact (polyCutVec_add _ _ _).symm

end GramAndPrimitiveJets

/-! ## Section 3: `transportPair` and `normalizedCoefficients` Parameter-Space Jets -/

section TransportHistoryJets

variable {n : ℕ}

private lemma tmj_gDer_add_col {n : ℕ} (u₁ u₂ : Mat2Vec n) (j : Fin 2) (f : MvPolynomial (Fin n) ℂ) :
    gaussianPolynomialDerivative 1 ((mat2OfVec (u₁ + u₂)).col j) f =
      gaussianPolynomialDerivative 1 ((mat2OfVec u₁).col j) f +
      gaussianPolynomialDerivative 1 ((mat2OfVec u₂).col j) f := by
  change ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (u₁ (i, j) + u₂ (i, j)) * pderiv i f =
    ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (u₁ (i, j)) * pderiv i f +
    ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (u₂ (i, j)) * pderiv i f
  simp only [map_add, add_mul, Finset.sum_add_distrib, smul_add]

private lemma tmj_gDer_smul_col {n : ℕ} (c : ℝ) (u : Mat2Vec n) (j : Fin 2) (f : MvPolynomial (Fin n) ℂ) :
    gaussianPolynomialDerivative 1 ((mat2OfVec (c • u)).col j) f =
      ((c : ℝ) : ℂ) • gaussianPolynomialDerivative 1 ((mat2OfVec u).col j) f := by
  change ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C ((c : ℂ) * u (i, j)) * pderiv i f =
    (c : ℂ) • (((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (u (i, j)) * pderiv i f)
  simp only [map_mul, mul_assoc]
  simp only [← smul_eq_C_mul, ← Finset.smul_sum]
  rw [smul_comm]

private lemma tmj_gAdj_add_col {n : ℕ} (u₁ u₂ : Mat2Vec n) (j : Fin 2) (f : MvPolynomial (Fin n) ℂ) :
    gaussianPolynomialAdjoint 1 ((mat2OfVec (u₁ + u₂)).col j) f =
      gaussianPolynomialAdjoint 1 ((mat2OfVec u₁).col j) f +
      gaussianPolynomialAdjoint 1 ((mat2OfVec u₂).col j) f := by
  change ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (conj (u₁ (i, j) + u₂ (i, j))) * polynomialCreation i f =
    ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (conj (u₁ (i, j))) * polynomialCreation i f +
    ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (conj (u₂ (i, j))) * polynomialCreation i f
  simp only [map_add, add_mul, Finset.sum_add_distrib, smul_add]

private lemma tmj_gAdj_smul_col {n : ℕ} (c : ℝ) (u : Mat2Vec n) (j : Fin 2) (f : MvPolynomial (Fin n) ℂ) :
    gaussianPolynomialAdjoint 1 ((mat2OfVec (c • u)).col j) f =
      ((c : ℝ) : ℂ) • gaussianPolynomialAdjoint 1 ((mat2OfVec u).col j) f := by
  change ((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (conj ((c : ℂ) * u (i, j))) * polynomialCreation i f =
    (c : ℂ) • (((Real.sqrt (2 * 1) : ℝ) : ℂ) • ∑ i : Fin n, C (conj (u (i, j))) * polynomialCreation i f)
  simp only [map_mul, Complex.conj_ofReal, mul_assoc]
  simp only [← smul_eq_C_mul, ← Finset.smul_sum]
  rw [smul_comm]

/-- Bilinear derivative-curl RHS operator `(u, (g₁, g₂)) ↦ gD(col 0) g₂ - gD(col 1) g₁` on `CutSpace`. -/
def derCutBilin (D₀ : ℕ) :
    Mat2Vec n →L[ℝ] (CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) →L[ℝ] CutSpace n D₀ :=
  let op (u : Mat2Vec n) (p : CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) : CutSpace n D₀ :=
    polyCutVec D₀
      (gaussianPolynomialDerivative 1 ((mat2OfVec u).col 0) (cutSpaceEquiv n (D₀ + 1) p.2).val -
       gaussianPolynomialDerivative 1 ((mat2OfVec u).col 1) (cutSpaceEquiv n (D₀ + 1) p.1).val)
  let right (u : Mat2Vec n) : (CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) →L[ℝ] CutSpace n D₀ :=
    LinearMap.toContinuousLinearMap
      { toFun := op u
        map_add' := fun p q => by
          dsimp only [op]
          simp only [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, polyCutVec_sub, polyCutVec_add]
          abel
        map_smul' := fun c p => by
          dsimp only [op, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
          rw [← Complex.coe_smul c p.1, ← Complex.coe_smul c p.2,
            map_smul, map_smul, Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
            map_smul, map_smul, ← smul_sub, polyCutVec_smul_complex, Complex.coe_smul] }
  LinearMap.toContinuousLinearMap
    { toFun := right
      map_add' := fun u₁ u₂ => by
        apply ContinuousLinearMap.ext; intro p
        simp only [right, op, _root_.add_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
          AddHom.coe_mk, tmj_gDer_add_col, polyCutVec_sub, polyCutVec_add]
        abel
      map_smul' := fun c u => by
        apply ContinuousLinearMap.ext; intro p
        simp only [right, op, RingHom.id_apply, _root_.smul_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, tmj_gDer_smul_col, ← smul_sub, Complex.coe_smul,
          polyCutVec_smul_real] }

/-- Bilinear adjoint operator `(u, y) ↦ (gA(col 0) y, gA(col 1) y)` on `CutSpace`. -/
def adjCutBilin (D₀ : ℕ) :
    Mat2Vec n →L[ℝ] CutSpace n D₀ →L[ℝ] (CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) :=
  let op (u : Mat2Vec n) (y : CutSpace n D₀) : CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1) :=
    (polyCutVec (D₀ + 1) (gaussianPolynomialAdjoint 1 ((mat2OfVec u).col 0) (cutSpaceEquiv n D₀ y).val),
     polyCutVec (D₀ + 1) (gaussianPolynomialAdjoint 1 ((mat2OfVec u).col 1) (cutSpaceEquiv n D₀ y).val))
  let right (u : Mat2Vec n) : CutSpace n D₀ →L[ℝ] (CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) :=
    LinearMap.toContinuousLinearMap
      { toFun := op u
        map_add' := fun y₁ y₂ => by
          apply Prod.ext
          · simp only [op, map_add, Submodule.coe_add, polyCutVec_add, Prod.fst_add]
          · simp only [op, map_add, Submodule.coe_add, polyCutVec_add, Prod.snd_add]
        map_smul' := fun c y => by
          apply Prod.ext
          · dsimp only [op, RingHom.id_apply, Prod.smul_fst]
            rw [← Complex.coe_smul c y, map_smul, Submodule.coe_smul_of_tower, map_smul,
              polyCutVec_smul_complex, Complex.coe_smul]
          · dsimp only [op, RingHom.id_apply, Prod.smul_snd]
            rw [← Complex.coe_smul c y, map_smul, Submodule.coe_smul_of_tower, map_smul,
              polyCutVec_smul_complex, Complex.coe_smul] }
  LinearMap.toContinuousLinearMap
    { toFun := right
      map_add' := fun u₁ u₂ => by
        apply ContinuousLinearMap.ext; intro y
        apply Prod.ext
        · simp only [right, op, _root_.add_apply, Prod.fst_add, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, tmj_gAdj_add_col, polyCutVec_add]
        · simp only [right, op, _root_.add_apply, Prod.snd_add, LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, tmj_gAdj_add_col, polyCutVec_add]
      map_smul' := fun c u => by
        apply ContinuousLinearMap.ext; intro y
        apply Prod.ext
        · simp only [right, op, RingHom.id_apply, _root_.smul_apply, Prod.smul_fst,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            tmj_gAdj_smul_col, Complex.coe_smul, polyCutVec_smul_real]
        · simp only [right, op, RingHom.id_apply, _root_.smul_apply, Prod.smul_snd,
            LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
            tmj_gAdj_smul_col, Complex.coe_smul, polyCutVec_smul_real] }

private lemma derCutBilin_apply {n : ℕ} (D₀ : ℕ) (u : Mat2Vec n)
    (p : CutSpace n (D₀ + 1) × CutSpace n (D₀ + 1)) :
    derCutBilin D₀ u p = polyCutVec D₀
      (gaussianPolynomialDerivative 1 ((mat2OfVec u).col 0) (cutSpaceEquiv n (D₀ + 1) p.2).val -
       gaussianPolynomialDerivative 1 ((mat2OfVec u).col 1) (cutSpaceEquiv n (D₀ + 1) p.1).val) := rfl

private lemma adjCutBilin_apply {n : ℕ} (D₀ : ℕ) (u : Mat2Vec n) (y : CutSpace n D₀) :
    adjCutBilin D₀ u y =
      (polyCutVec (D₀ + 1) (gaussianPolynomialAdjoint 1 ((mat2OfVec u).col 0) (cutSpaceEquiv n D₀ y).val),
       polyCutVec (D₀ + 1) (gaussianPolynomialAdjoint 1 ((mat2OfVec u).col 1) (cutSpaceEquiv n D₀ y).val)) := rfl

/-- **Quantitative Parameter-Space Jet Bound for `transportPair`** (strictly **linear** in `1 + gap⁻¹`
across ALL derivative orders `k ≤ K`!). -/
theorem exists_transportPair_jet_bound {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    (n D₀ K : ℕ) (M_U M_dU c_U : ℝ) (hMU : 0 ≤ M_U) (hMdU : 0 ≤ M_dU) (hcU : 0 < c_U) :
    ∃ C_pairJet : ℝ, 0 < C_pairJet ∧
      ∀ {Ω Z : Set E_dom}, IsOpen Ω → Z ⊆ Ω →
      ∀ (w : {r : ℝ // 0 < r}) (gap : ℝ), 0 < gap → gap ≤ 1 →
      ∀ (U : E_dom → Mat2Vec n), ContDiffOn ℝ ∞ U Ω →
        (∀ x ∈ Ω, (twoColumnGram (mat2OfVec (U x))).PosDef) →
        (∀ x ∈ Ω, ∀ v : EuclideanSpace ℂ (Fin 2),
          c_U * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec (U x)) *ᵥ (fun j => v j)).re) →
        (∀ x ∈ Ω, ∀ u ≤ D₀ + n, ∀ v ≤ D₀ + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross (mat2OfVec (U x))) (gramDet (mat2OfVec (U x))) +
            ((v : ℝ) + 1) * spectralMinus (gramCross (mat2OfVec (U x))) (gramDet (mat2OfVec (U x)))|) →
        (∀ x ∈ Z, ‖U x‖ ≤ M_U) →
        (∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ Z, (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j U x‖ ≤ M_dU * gap) →
      ∀ (g₁ g₂ : E_dom → MvPolynomial (Fin n) ℂ) (M_g : ℝ), 0 ≤ M_g →
        (∀ x ∈ Ω, (g₁ x).totalDegree ≤ D₀ + 1 ∧ (g₂ x).totalDegree ≤ D₀ + 1) →
        JetBudget K w Ω Z (fun x => polyCutVec (D₀ + 1) (g₁ x)) M_g →
        JetBudget K w Ω Z (fun x => polyCutVec (D₀ + 1) (g₂ x)) M_g →
        let sol := fun x => transportPair D₀ 1 (mat2OfVec (U x)) (g₁ x) (g₂ x)
        JetBudget K w Ω Z (fun x => polyCutVec D₀ (sol x).2) (C_pairJet * (1 + gap⁻¹) * M_g) ∧
        JetBudget K w Ω Z (fun x => polyCutVec (D₀ + 2) (sol x).1) (C_pairJet * (1 + gap⁻¹) * M_g) := by
  let M_Utot : ℝ := max M_U M_dU
  have hMUtot : 0 ≤ M_Utot := hMU.trans (le_max_left _ _)
  obtain ⟨C_curl, hCcurl, hCurlJet⟩ := originalCurlInverse_resolvent_jet (E_dom := E_dom) n D₀ K M_U M_dU hMU hMdU
  obtain ⟨C_prim, hCprim, hPrimJet⟩ := exists_cartesianPrimitive_jet_bound (E_dom := E_dom) n D₀ K M_Utot c_U hMUtot hcU
  let B_der : ℝ := (bilinOpNorm (derCutBilin (n := n) D₀) + 1) * ((2 : ℝ) ^ K * M_Utot * 2)
  let K_y : ℝ := (2 : ℝ) ^ K * C_curl * B_der
  let B_adj : ℝ := (bilinOpNorm (adjCutBilin (n := n) D₀) + 1) * ((2 : ℝ) ^ K * M_Utot * K_y)
  let C_pairJet : ℝ := max K_y (C_prim * (1 + B_adj)) + 1
  have hBderNN : 0 ≤ B_der := by
    have := bilinOpNorm_nonneg (derCutBilin (n := n) D₀); dsimp only [B_der]; positivity
  have hKyNN : 0 ≤ K_y := by dsimp only [K_y]; positivity
  have hBadjNN : 0 ≤ B_adj := by
    have := bilinOpNorm_nonneg (adjCutBilin (n := n) D₀); dsimp only [B_adj]; positivity
  have hCpairPos : 0 < C_pairJet := by dsimp only [C_pairJet]; positivity
  refine ⟨C_pairJet, hCpairPos, ?_⟩
  intro Ω Z opΩ hZΩ w gap hgap hgap1 U hUsm hGram hLow hFloor hU0 hUd g₁ g₂ M_g hMg hDeg hg₁ hg₂ sol
  have hUjetAll : WeightedJetBound K w Z U M_Utot := by
    refine ⟨hMUtot, fun j hj x hx => ?_⟩
    cases j with
    | zero =>
      rw [pow_zero, one_mul, norm_iteratedFDeriv_zero]
      exact (hU0 x hx).trans (le_max_left _ _)
    | succ j =>
      exact ((hUd (j + 1) (Nat.succ_pos _) hj x hx).trans
        (mul_le_of_le_one_right hMdU hgap1)).trans (le_max_right _ _)
  have hUbud : JetBudget K w Ω Z U M_Utot := ⟨hUsm.of_le (by simp), hUjetAll⟩
  have hCurl := hCurlJet opΩ hZΩ w 1 gap zero_lt_one hgap hgap1 U hUsm hGram hFloor hU0 hUd
  rw [one_mul] at hCurl
  have hCurlBud : JetBudget K w Ω Z (fun x => curlCutInvOp D₀ 1 zero_le_one (mat2OfVec (U x))) (C_curl / gap) :=
    ⟨hCurl.1.of_le (by simp), hCurl.2⟩
  have hPairBud := jetBudget_prodMk opΩ hZΩ hg₁ hg₂
  have hDerBud := jetBudget_bilinear_any opΩ hZΩ (derCutBilin (n := n) D₀) hUbud hPairBud
  have hYraw := jetBudget_clm_apply opΩ hZΩ hCurlBud hDerBud
  have hYeq : EqOn (fun x => curlCutInvOp D₀ 1 zero_le_one (mat2OfVec (U x))
        (derCutBilin D₀ (U x) (polyCutVec (D₀ + 1) (g₁ x), polyCutVec (D₀ + 1) (g₂ x))))
      (fun x => polyCutVec D₀ (sol x).2) Ω := by
    intro x hx
    have hDerVal : (cutSpaceEquiv n D₀ (derCutBilin D₀ (U x)
        (polyCutVec (D₀ + 1) (g₁ x), polyCutVec (D₀ + 1) (g₂ x)))).val =
        gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col 0) (g₂ x) -
        gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col 1) (g₁ x) := by
      have hSub : (gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col 0) (g₂ x) -
          gaussianPolynomialDerivative 1 ((mat2OfVec (U x)).col 1) (g₁ x)).totalDegree ≤ D₀ :=
        (mem_restrictTotalDegree _ _ _).mp (Submodule.sub_mem _
          (gaussian_derivative_mem D₀ 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hDeg x hx).2))
          (gaussian_derivative_mem D₀ 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hDeg x hx).1)))
      rw [derCutBilin_apply, cutSpaceEquiv_polyCutVec (hDeg x hx).1,
        cutSpaceEquiv_polyCutVec (hDeg x hx).2, cutSpaceEquiv_polyCutVec hSub]
    have hSol2Deg : ((sol x).2).totalDegree ≤ D₀ :=
      (mem_restrictTotalDegree _ _ _).mp (inverseAtPoles_preserves _ _ (physicalRowCurl_cut 1 zero_le_one _ D₀) _
        (Submodule.sub_mem _
          (gaussian_derivative_mem D₀ 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hDeg x hx).2))
          (gaussian_derivative_mem D₀ 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hDeg x hx).1))))
    apply (cutSpaceEquiv n D₀).injective; apply Subtype.ext
    rw [cutSpaceEquiv_polyCutVec hSol2Deg]
    simp only [curlCutInvOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_restrictScalars,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.restrict_apply, hDerVal]
    rfl
  have hYbud_gap : JetBudget K w Ω Z (fun x => polyCutVec D₀ (sol x).2) (K_y * gap⁻¹ * M_g) := by
    refine jetBudget_congr opΩ hZΩ (jetBudget_increase hYraw ?_) hYeq
    dsimp only [K_y, B_der]; rw [div_eq_mul_inv]; ring_nf; exact le_rfl
  have hAdj := jetBudget_bilinear_any opΩ hZΩ (adjCutBilin (n := n) D₀) hUbud hYbud_gap
  have hAdj1 := jetBudget_clm opΩ hZΩ (ContinuousLinearMap.fst ℝ (CutSpace n (D₀ + 1)) (CutSpace n (D₀ + 1))) hAdj
  have hAdj2 := jetBudget_clm opΩ hZΩ (ContinuousLinearMap.snd ℝ (CutSpace n (D₀ + 1)) (CutSpace n (D₀ + 1))) hAdj
  have hFstNorm : ‖ContinuousLinearMap.fst ℝ (CutSpace n (D₀ + 1)) (CutSpace n (D₀ + 1))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by rw [one_mul]; exact le_max_left _ _
  have hSndNorm : ‖ContinuousLinearMap.snd ℝ (CutSpace n (D₀ + 1)) (CutSpace n (D₀ + 1))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by rw [one_mul]; exact le_max_right _ _
  have hAdj1' : JetBudget K w Ω Z (fun x => (adjCutBilin D₀ (U x) (polyCutVec D₀ (sol x).2)).1)
      (B_adj * gap⁻¹ * M_g) :=
    jetBudget_increase hAdj1 (by
      have h1 := (mul_le_mul_of_nonneg_right hFstNorm hAdj.2.1).trans_eq (one_mul _)
      refine h1.trans (le_of_eq ?_); dsimp only [B_adj]; ring)
  have hAdj2' : JetBudget K w Ω Z (fun x => (adjCutBilin D₀ (U x) (polyCutVec D₀ (sol x).2)).2)
      (B_adj * gap⁻¹ * M_g) :=
    jetBudget_increase hAdj2 (by
      have h1 := (mul_le_mul_of_nonneg_right hSndNorm hAdj.2.1).trans_eq (one_mul _)
      refine h1.trans (le_of_eq ?_); dsimp only [B_adj]; ring)
  have hRhs1 := jetBudget_add opΩ hZΩ hg₁ hAdj1'
  have hRhs2 := jetBudget_add opΩ hZΩ hg₂ hAdj2'
  have hRhs1Eq : EqOn (fun x => polyCutVec (D₀ + 1) (g₁ x) + (adjCutBilin D₀ (U x) (polyCutVec D₀ (sol x).2)).1)
      (fun x => polyCutVec (D₀ + 1) (g₁ x + gaussianPolynomialAdjoint 1 ((mat2OfVec (U x)).col 0) (sol x).2)) Ω := by
    intro x hx
    have hSol2Deg : ((sol x).2).totalDegree ≤ D₀ :=
      (mem_restrictTotalDegree _ _ _).mp (inverseAtPoles_preserves _ _ (physicalRowCurl_cut 1 zero_le_one _ D₀) _
        (Submodule.sub_mem _
          (gaussian_derivative_mem D₀ 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hDeg x hx).2))
          (gaussian_derivative_mem D₀ 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hDeg x hx).1))))
    dsimp only
    rw [adjCutBilin_apply, cutSpaceEquiv_polyCutVec hSol2Deg, polyCutVec_add]
  have hRhs2Eq : EqOn (fun x => polyCutVec (D₀ + 1) (g₂ x) + (adjCutBilin D₀ (U x) (polyCutVec D₀ (sol x).2)).2)
      (fun x => polyCutVec (D₀ + 1) (g₂ x + gaussianPolynomialAdjoint 1 ((mat2OfVec (U x)).col 1) (sol x).2)) Ω := by
    intro x hx
    have hSol2Deg : ((sol x).2).totalDegree ≤ D₀ :=
      (mem_restrictTotalDegree _ _ _).mp (inverseAtPoles_preserves _ _ (physicalRowCurl_cut 1 zero_le_one _ D₀) _
        (Submodule.sub_mem _
          (gaussian_derivative_mem D₀ 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hDeg x hx).2))
          (gaussian_derivative_mem D₀ 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hDeg x hx).1))))
    dsimp only
    rw [adjCutBilin_apply, cutSpaceEquiv_polyCutVec hSol2Deg, polyCutVec_add]
  have hRhsCap : M_g + B_adj * gap⁻¹ * M_g ≤ (1 + B_adj) * (1 + gap⁻¹) * M_g := by
    have hInvPos : 0 < gap⁻¹ := inv_pos.mpr hgap
    have hCoe : 1 + B_adj * gap⁻¹ ≤ (1 + B_adj) * (1 + gap⁻¹) := by
      have : (1 + B_adj) * (1 + gap⁻¹) - (1 + B_adj * gap⁻¹) = B_adj + gap⁻¹ := by ring
      linarith only [this, hBadjNN, hInvPos]
    calc
      M_g + B_adj * gap⁻¹ * M_g = (1 + B_adj * gap⁻¹) * M_g := by ring
      _ ≤ (1 + B_adj) * (1 + gap⁻¹) * M_g := mul_le_mul_of_nonneg_right hCoe hMg
  have hDegRhs : ∀ x ∈ Ω,
      (g₁ x + gaussianPolynomialAdjoint 1 ((mat2OfVec (U x)).col 0) (sol x).2).totalDegree ≤ D₀ + 1 ∧
      (g₂ x + gaussianPolynomialAdjoint 1 ((mat2OfVec (U x)).col 1) (sol x).2).totalDegree ≤ D₀ + 1 := by
    intro x hx
    have hSol2Deg : ((sol x).2).totalDegree ≤ D₀ :=
      (mem_restrictTotalDegree _ _ _).mp (inverseAtPoles_preserves _ _ (physicalRowCurl_cut 1 zero_le_one _ D₀) _
        (Submodule.sub_mem _
          (gaussian_derivative_mem D₀ 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hDeg x hx).2))
          (gaussian_derivative_mem D₀ 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hDeg x hx).1))))
    exact ⟨(totalDegree_add _ _).trans (max_le (hDeg x hx).1
        ((mem_restrictTotalDegree _ _ _).mp (gaussian_adjoint_mem D₀ 1 _ ((mem_restrictTotalDegree _ _ _).mpr hSol2Deg)))),
      (totalDegree_add _ _).trans (max_le (hDeg x hx).2
        ((mem_restrictTotalDegree _ _ _).mp (gaussian_adjoint_mem D₀ 1 _ ((mem_restrictTotalDegree _ _ _).mpr hSol2Deg))))⟩
  have hSol1Raw := hPrimJet opΩ hZΩ w U hUsm hUjetAll hLow _ _ ((1 + B_adj) * (1 + gap⁻¹) * M_g)
    (by positivity)
    hDegRhs
    (jetBudget_congr opΩ hZΩ (jetBudget_increase hRhs1 hRhsCap) hRhs1Eq)
    (jetBudget_congr opΩ hZΩ (jetBudget_increase hRhs2 hRhsCap) hRhs2Eq)
  refine ⟨jetBudget_increase hYbud_gap ?_, jetBudget_increase hSol1Raw ?_⟩
  · have hLe : K_y ≤ C_pairJet := (le_max_left _ _).trans (by dsimp only [C_pairJet]; linarith)
    have hGapLe : gap⁻¹ ≤ 1 + gap⁻¹ := by linarith
    calc
      K_y * gap⁻¹ * M_g ≤ K_y * (1 + gap⁻¹) * M_g :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGapLe hKyNN) hMg
      _ ≤ C_pairJet * (1 + gap⁻¹) * M_g :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLe (by positivity)) hMg
  · have hLe : C_prim * (1 + B_adj) ≤ C_pairJet := (le_max_right _ _).trans (by dsimp only [C_pairJet]; linarith)
    calc
      C_prim * ((1 + B_adj) * (1 + gap⁻¹) * M_g)
        = (C_prim * (1 + B_adj)) * (1 + gap⁻¹) * M_g := by ring
      _ ≤ C_pairJet * (1 + gap⁻¹) * M_g :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLe (by positivity)) hMg

private lemma gradedCoefficients_get_deg {n : ℕ} :
    ∀ (vs : List (Fin n → MvPolynomial (Fin n) ℂ)), GradedCoefficients vs →
      ∀ (t : Fin vs.length), RowDegree (3 * (vs.length - 1 - t.val)) (vs.get t)
  | [], _, t => Fin.elim0 t
  | v :: vs, ⟨hv, hvs⟩, t => by
    cases ht : t.val with
    | zero =>
      have h0 : t = ⟨0, by simp⟩ := Fin.ext ht
      rw [h0]
      simpa using hv
    | succ t' =>
      have hLt : t' < vs.length := by have := t.isLt; simp at this; omega
      have hEq : (v :: vs).get t = vs.get ⟨t', hLt⟩ := by
        simp only [List.get_eq_getElem, ht, List.getElem_cons_succ]
      have hSub : vs.length - (t' + 1) = vs.length - 1 - t' := by omega
      rw [hEq, List.length_cons, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, hSub]
      exact gradedCoefficients_get_deg vs hvs ⟨t', hLt⟩

private lemma coefficientRow_eq_sum {n : ℕ} {κ : Type*}
    (P : ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → (κ → MvPolynomial (Fin n) ℂ)) :
    ∀ (s : ℕ) (vs : List (Fin n → MvPolynomial (Fin n) ℂ)) (a : κ),
      coefficientRow P s vs a = ∑ t : Fin vs.length, P (s + t.val) (vs.get t) a
  | _, [], a => by simp [coefficientRow]
  | s, v :: vs, a => by
    simp only [coefficientRow, Pi.add_apply, List.length_cons, Fin.sum_univ_succ,
      List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero,
      Nat.add_zero, Fin.val_succ]
    congr 1
    refine (coefficientRow_eq_sum P (s + 1) vs a).trans (Finset.sum_congr rfl fun t _ => ?_)
    rw [show s + 1 + t.val = s + (t.val + 1) by omega]
    rfl

private lemma nc_coeffRow_deg {n : ℕ} {κ : Type*} {S j : ℕ} (hjS : j + 1 ≤ S)
    {E_dom : Type*} {Ω : Set E_dom}
    {Q : E_dom → ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → (κ → MvPolynomial (Fin n) ℂ)}
    {prev : E_dom → List (Fin n → MvPolynomial (Fin n) ℂ)}
    (hPrevLen : ∀ x, (prev x).length = j + 1)
    (hPrevGr : ∀ x ∈ Ω, GradedCoefficients (prev x))
    (hQdeg : ∀ k, 1 ≤ k → k ≤ S + 2 → ∀ d ≤ 3 * S,
      ∀ x ∈ Ω, ∀ f : Fin n → MvPolynomial (Fin n) ℂ, RowDegree d f → RowDegree (k + d) (Q x k f))
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (x : E_dom) (hx : x ∈ Ω) :
    RowDegree (3 * j + s) (coefficientRow (Q x) s (prev x)) := by
  intro a
  rw [coefficientRow_eq_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun t _ => ?_)
  have htLt : t.val < j + 1 := hPrevLen x ▸ t.isLt
  have hPrevD : RowDegree (3 * (j - t.val)) ((prev x).get t) := by
    have hG := gradedCoefficients_get_deg (prev x) (hPrevGr x hx) t
    have hEqDeg : 3 * ((prev x).length - 1 - t.val) = 3 * (j - t.val) := by
      have hL := hPrevLen x; omega
    rwa [hEqDeg] at hG
  have hQt := hQdeg (s + t.val) (by omega) (by omega) (3 * (j - t.val)) (by omega) x hx ((prev x).get t) hPrevD
  exact (hQt a).trans (by omega)

private lemma nc_coeffRow_jet {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    {n : ℕ} {κ : Type*} [Fintype κ] {S K j : ℕ} (hjS : j + 1 ≤ S)
    {M_Q K_row M_prev : ℝ} (hMQ : 0 ≤ M_Q) (hMprev : 0 ≤ M_prev)
    (hKrow : K_row = ((S : ℝ) + 1) * ((2 : ℝ) ^ K * M_Q * (n : ℝ)))
    {Ω Z : Set E_dom} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω) {w : {r : ℝ // 0 < r}}
    {Q : E_dom → ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → (κ → MvPolynomial (Fin n) ℂ)}
    {Q_cut : ∀ (k d : ℕ), E_dom → (Fin n → CutSpace n d) →L[ℝ] (κ → CutSpace n (k + d))}
    {prev : E_dom → List (Fin n → MvPolynomial (Fin n) ℂ)}
    (hPrevLen : ∀ x, (prev x).length = j + 1)
    (hPrevGr : ∀ x ∈ Ω, GradedCoefficients (prev x))
    (hQ : ∀ k, 1 ≤ k → k ≤ S + 2 → ∀ d ≤ 3 * S,
      JetBudget K w Ω Z (Q_cut k d) M_Q ∧
      ∀ x ∈ Ω, ∀ f : Fin n → MvPolynomial (Fin n) ℂ, RowDegree d f →
        RowDegree (k + d) (Q x k f) ∧
        ∀ a : κ, Q_cut k d x (fun l => polyCutVec d (f l)) a = polyCutVec (k + d) (Q x k f a))
    (hPrevJet : ∀ t : Fin (j + 1), ∀ a : Fin n,
      JetBudget K w Ω Z
        (fun x => polyCutVec (3 * (j - t.val)) (((prev x).get ⟨t.val, by rw [hPrevLen x]; exact t.isLt⟩) a))
        M_prev)
    (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (a : κ) :
    JetBudget K w Ω Z (fun x => polyCutVec (3 * j + s) (coefficientRow (Q x) s (prev x) a))
      (K_row * M_prev) := by
  have hEach (t : Fin (j + 1)) :
      JetBudget K w Ω Z
        (fun x => polyCutVec (3 * j + s)
          (Q x (s + t.val) ((prev x).get ⟨t.val, by rw [hPrevLen x]; exact t.isLt⟩) a))
        ((2 : ℝ) ^ K * M_Q * ((n : ℝ) * M_prev)) := by
    let d_t := 3 * (j - t.val)
    have hPi := jetBudget_pi opΩ hZΩ
      (fun l x => polyCutVec d_t ((prev x).get ⟨t.val, by rw [hPrevLen x]; exact t.isLt⟩ l))
      M_prev hMprev (fun l => hPrevJet t l)
    have hQSpec := hQ (s + t.val) (by omega) (by omega) d_t (by omega)
    have hApp := jetBudget_clm_apply opΩ hZΩ hQSpec.1 hPi
    let projA : (κ → CutSpace n ((s + t.val) + d_t)) →L[ℝ] CutSpace n ((s + t.val) + d_t) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => CutSpace n ((s + t.val) + d_t)) a
    have hProjNorm : ‖projA‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact norm_le_pi_norm v a
    have hAtA := jetBudget_increase (jetBudget_clm opΩ hZΩ projA hApp)
      ((mul_le_mul_of_nonneg_right hProjNorm hApp.2.1).trans_eq (one_mul _))
    have hEmb := jetBudget_increase
      (jetBudget_clm opΩ hZΩ
        (cutEmbed (n := n) (show (s + t.val) + d_t ≤ 3 * j + s by dsimp only [d_t]; omega)) hAtA)
      ((mul_le_mul_of_nonneg_right (norm_cutEmbed_le_one _) hAtA.2.1).trans_eq (one_mul _))
    rw [Fintype.card_fin] at hEmb
    refine jetBudget_congr opΩ hZΩ hEmb fun x hx => ?_
    have hPrevD : RowDegree d_t ((prev x).get ⟨t.val, by rw [hPrevLen x]; exact t.isLt⟩) := by
      have hG := gradedCoefficients_get_deg (prev x) (hPrevGr x hx) ⟨t.val, by rw [hPrevLen x]; exact t.isLt⟩
      have hEqDeg : 3 * ((prev x).length - 1 - t.val) = d_t := by dsimp only [d_t]; rw [hPrevLen x]; omega
      rwa [hEqDeg] at hG
    have hQeq := (hQSpec.2 x hx _ hPrevD).2 a
    have hQdeg := (hQSpec.2 x hx _ hPrevD).1 a
    change cutEmbed _ (Q_cut (s + t.val) d_t x _ a) = _
    rw [hQeq, cutEmbed_polyCutVec _ hQdeg]
  have hSum := jetBudget_sum opΩ hZΩ Finset.univ
    (fun t : Fin (j + 1) => fun x => polyCutVec (3 * j + s)
      (Q x (s + t.val) ((prev x).get ⟨t.val, by rw [hPrevLen x]; exact t.isLt⟩) a))
    (fun _ => (2 : ℝ) ^ K * M_Q * ((n : ℝ) * M_prev)) (fun t _ => hEach t)
  have hSumBd : ∑ _t : Fin (j + 1), (2 : ℝ) ^ K * M_Q * ((n : ℝ) * M_prev) ≤ K_row * M_prev := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hJle : ((j + 1 : ℕ) : ℝ) ≤ (S : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (Nat.le_of_succ_le hjS) 1
    have hNN : 0 ≤ (2 : ℝ) ^ K * M_Q * ((n : ℝ) * M_prev) := by positivity
    calc
      ((j + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ K * M_Q * ((n : ℝ) * M_prev))
        ≤ ((S : ℝ) + 1) * ((2 : ℝ) ^ K * M_Q * ((n : ℝ) * M_prev)) :=
          mul_le_mul_of_nonneg_right hJle hNN
      _ = K_row * M_prev := by rw [hKrow]; ring
  refine jetBudget_congr opΩ hZΩ (jetBudget_increase hSum hSumBd) fun x _ => ?_
  rw [← polyCutVec_sum, coefficientRow_eq_sum]
  congr 1
  exact Fintype.sum_equiv (finCongr (hPrevLen x).symm) _ _ (fun _ => rfl)

private lemma nc_imFn_jet {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    {n : ℕ} {κ : Type*} [Fintype κ] {K j : ℕ}
    {M_R K_row K_im M_prev : ℝ} (hKim : K_im = (Fintype.card κ : ℝ) * ((2 : ℝ) ^ K * M_R * K_row))
    {Ω Z : Set E_dom} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω) {w : {r : ℝ // 0 < r}}
    {R : E_dom → Matrix (Fin n) κ ℂ} {row1 : E_dom → κ → MvPolynomial (Fin n) ℂ}
    (hR : ∀ a l, JetBudget K w Ω Z (fun x => R x a l) M_R)
    (hRow1 : ∀ l, JetBudget K w Ω Z (fun x => polyCutVec (3 * j + 1) (row1 x l)) (K_row * M_prev))
    (a : Fin n) :
    JetBudget K w Ω Z
      (fun x => polyCutVec (3 * j + 1) ((-(polyApply (constMatrix (R x)) (row1 x))) a))
      (K_im * M_prev) := by
  have hTerm (l : κ) :
      JetBudget K w Ω Z
        (fun x => R x a l • polyCutVec (3 * j + 1) (row1 x l))
        ((2 : ℝ) ^ K * M_R * (K_row * M_prev)) :=
    JetBudget.bilinear opΩ hZΩ (complexSmulBilin (V := CutSpace n (3 * j + 1))) norm_complexSmulBilin_le_one
      (hR a l) (hRow1 l)
  have hSum := jetBudget_sum opΩ hZΩ Finset.univ
    (fun l x => R x a l • polyCutVec (3 * j + 1) (row1 x l))
    (fun _ => (2 : ℝ) ^ K * M_R * (K_row * M_prev)) (fun l _ => hTerm l)
  have hNeg := jetBudget_clm opΩ hZΩ (-ContinuousLinearMap.id ℝ (CutSpace n (3 * j + 1))) hSum
  have hNegNorm : ‖-ContinuousLinearMap.id ℝ (CutSpace n (3 * j + 1))‖ ≤ 1 := by
    rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
  have hNeg' : JetBudget K w Ω Z
      (fun x => (-ContinuousLinearMap.id ℝ (CutSpace n (3 * j + 1)))
        (∑ l : κ, R x a l • polyCutVec (3 * j + 1) (row1 x l)))
      (K_im * M_prev) :=
    jetBudget_increase hNeg (by
      have h1 := (mul_le_mul_of_nonneg_right hNegNorm hSum.2.1).trans_eq (one_mul _)
      refine h1.trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hKim]; ring)
  refine jetBudget_congr opΩ hZΩ hNeg' fun x _ => ?_
  change -(∑ l : κ, R x a l • polyCutVec (3 * j + 1) (row1 x l)) =
    polyCutVec (3 * j + 1) (-(∑ l : κ, C (R x a l) * row1 x l))
  simp_rw [← polyCutVec_C_mul]
  rw [← polyCutVec_sum]
  ext e; simp [polyCutVec]

private lemma nc_rhsG_jet {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    {n : ℕ} {κ : Type*} [Fintype κ] {S K j : ℕ} (hjS : j + 1 ≤ S)
    {M_Q M_L K_row K_im K_qim K_g M_prev : ℝ}
    (hKimNN : 0 ≤ K_im) (hMprevNN : 0 ≤ M_prev)
    (hKqim : K_qim = (2 : ℝ) ^ K * M_Q * ((n : ℝ) * K_im))
    (hKg : K_g = (Fintype.card κ : ℝ) * ((2 : ℝ) ^ K * M_L * (K_qim + K_row)))
    {Ω Z : Set E_dom} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω) {w : {r : ℝ // 0 < r}}
    {b : ℂ} (hb1 : ‖b‖ ≤ 1)
    {Q : E_dom → ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → (κ → MvPolynomial (Fin n) ℂ)}
    {Q_cut : ∀ (k d : ℕ), E_dom → (Fin n → CutSpace n d) →L[ℝ] (κ → CutSpace n (k + d))}
    {L : E_dom → Matrix (Fin 2) κ ℂ}
    {imFn : E_dom → Fin n → MvPolynomial (Fin n) ℂ}
    {row2 : E_dom → κ → MvPolynomial (Fin n) ℂ}
    (hQ : ∀ k, 1 ≤ k → k ≤ S + 2 → ∀ d ≤ 3 * S,
      JetBudget K w Ω Z (Q_cut k d) M_Q ∧
      ∀ x ∈ Ω, ∀ f : Fin n → MvPolynomial (Fin n) ℂ, RowDegree d f →
        RowDegree (k + d) (Q x k f) ∧
        ∀ a : κ, Q_cut k d x (fun l => polyCutVec d (f l)) a = polyCutVec (k + d) (Q x k f a))
    (hL : ∀ a l, JetBudget K w Ω Z (fun x => L x a l) M_L)
    (hImDeg : ∀ x ∈ Ω, RowDegree (3 * j + 1) (imFn x))
    (hImJet : ∀ a, JetBudget K w Ω Z (fun x => polyCutVec (3 * j + 1) (imFn x a)) (K_im * M_prev))
    (hRow2 : ∀ a, JetBudget K w Ω Z (fun x => polyCutVec (3 * j + 2) (row2 x a)) (K_row * M_prev))
    (i : Fin 2) :
    JetBudget K w Ω Z
      (fun x => polyCutVec (3 * j + 2) (-(polyApply (constMatrix (L x)) (b • Q x 1 (imFn x) + row2 x) i)))
      (K_g * M_prev) := by
  have hQimJet (a : κ) :
      JetBudget K w Ω Z (fun x => polyCutVec (3 * j + 2) (b • Q x 1 (imFn x) a)) (K_qim * M_prev) := by
    have hPi := jetBudget_pi opΩ hZΩ (fun l x => polyCutVec (3 * j + 1) (imFn x l))
      (K_im * M_prev) (mul_nonneg hKimNN hMprevNN) hImJet
    have hQ1Spec := hQ 1 le_rfl (by omega) (3 * j + 1) (by omega)
    have hApp := jetBudget_clm_apply opΩ hZΩ hQ1Spec.1 hPi
    let projA : (κ → CutSpace n (1 + (3 * j + 1))) →L[ℝ] CutSpace n (1 + (3 * j + 1)) :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => CutSpace n (1 + (3 * j + 1))) a
    have hProjNorm : ‖projA‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact norm_le_pi_norm v a
    have hAtA : JetBudget K w Ω Z
        (fun x => projA (Q_cut 1 (3 * j + 1) x (fun l => polyCutVec (3 * j + 1) (imFn x l))))
        (K_qim * M_prev) :=
      jetBudget_increase (jetBudget_clm opΩ hZΩ projA hApp) (by
        have h1 := (mul_le_mul_of_nonneg_right hProjNorm hApp.2.1).trans_eq (one_mul _)
        refine h1.trans (le_of_eq ?_)
        rw [Fintype.card_fin, hKqim]; ring)
    have hCast : 1 + (3 * j + 1) = 3 * j + 2 := by omega
    have hAtA' : JetBudget K w Ω Z (fun x => polyCutVec (3 * j + 2) (Q x 1 (imFn x) a)) (K_qim * M_prev) := by
      have hAtA1 : JetBudget K w Ω Z (fun x => polyCutVec (1 + (3 * j + 1)) (Q x 1 (imFn x) a)) (K_qim * M_prev) :=
        jetBudget_congr opΩ hZΩ hAtA fun x hx => (hQ1Spec.2 x hx (imFn x) (hImDeg x hx)).2 a
      rw [hCast] at hAtA1
      exact hAtA1
    let bCLM : CutSpace n (3 * j + 2) →L[ℝ] CutSpace n (3 * j + 2) := complexSmulBilin b
    have hBnorm : ‖bCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [show bCLM v = b • v from rfl, norm_smul, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg v) hb1
    refine jetBudget_congr opΩ hZΩ (jetBudget_increase (jetBudget_clm opΩ hZΩ bCLM hAtA')
      ((mul_le_mul_of_nonneg_right hBnorm hAtA'.2.1).trans_eq (one_mul _))) fun x _ => ?_
    exact (polyCutVec_smul_complex (3 * j + 2) b _).symm
  have hCombJet (a : κ) :
      JetBudget K w Ω Z
        (fun x => polyCutVec (3 * j + 2) (b • Q x 1 (imFn x) a + row2 x a))
        ((K_qim + K_row) * M_prev) := by
    have hAdd := jetBudget_add opΩ hZΩ (hQimJet a) (hRow2 a)
    refine jetBudget_congr opΩ hZΩ (jetBudget_increase hAdd (le_of_eq (by ring))) fun x _ => ?_
    exact (polyCutVec_add _ _ _).symm
  have hTerm (a : κ) :
      JetBudget K w Ω Z
        (fun x => L x i a • polyCutVec (3 * j + 2) (b • Q x 1 (imFn x) a + row2 x a))
        ((2 : ℝ) ^ K * M_L * ((K_qim + K_row) * M_prev)) :=
    JetBudget.bilinear opΩ hZΩ (complexSmulBilin (V := CutSpace n (3 * j + 2))) norm_complexSmulBilin_le_one
      (hL i a) (hCombJet a)
  have hSum := jetBudget_sum opΩ hZΩ Finset.univ
    (fun a x => L x i a • polyCutVec (3 * j + 2) (b • Q x 1 (imFn x) a + row2 x a))
    (fun _ => (2 : ℝ) ^ K * M_L * ((K_qim + K_row) * M_prev)) (fun a _ => hTerm a)
  have hNeg := jetBudget_clm opΩ hZΩ (-ContinuousLinearMap.id ℝ (CutSpace n (3 * j + 2))) hSum
  have hNegNorm : ‖-ContinuousLinearMap.id ℝ (CutSpace n (3 * j + 2))‖ ≤ 1 := by
    rw [norm_neg]; exact ContinuousLinearMap.norm_id_le
  have hNeg' : JetBudget K w Ω Z
      (fun x => (-ContinuousLinearMap.id ℝ (CutSpace n (3 * j + 2)))
        (∑ a : κ, L x i a • polyCutVec (3 * j + 2) (b • Q x 1 (imFn x) a + row2 x a)))
      (K_g * M_prev) :=
    jetBudget_increase hNeg (by
      have h1 := (mul_le_mul_of_nonneg_right hNegNorm hSum.2.1).trans_eq (one_mul _)
      refine h1.trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hKg]; ring)
  refine jetBudget_congr opΩ hZΩ hNeg' fun x _ => ?_
  dsimp only [polyApply, constMatrix, Matrix.mulVec, dotProduct, Pi.neg_apply,
    _root_.neg_apply, ContinuousLinearMap.id_apply]
  simp_rw [← polyCutVec_C_mul]
  rw [← polyCutVec_sum]
  ext e; simp [polyCutVec]

private lemma nc_head_jet {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    {n K j : ℕ}
    {M_B C_pair C_p_j K_im K_g G_step M_prev gap : ℝ}
    (hMB : 0 ≤ M_B) (hKimNN : 0 ≤ K_im) (hKgNN : 0 ≤ K_g) (hMprev : 0 < M_prev)
    (hgap : 0 < gap) (hCpLe : C_p_j ≤ C_pair)
    (hGstep : K_im + 2 * ((2 : ℝ) ^ K * M_B * (C_pair * K_g)) ≤ G_step)
    {Ω Z : Set E_dom} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω) {w : {r : ℝ // 0 < r}}
    {b : ℂ} (hb1 : ‖b‖ ≤ 1)
    {B : E_dom → Fin n → ℂ} {imFn : E_dom → Fin n → MvPolynomial (Fin n) ℂ}
    {sol1 sol2 : E_dom → MvPolynomial (Fin n) ℂ}
    (hB : ∀ l, JetBudget K w Ω Z (fun x => B x l) M_B)
    (hImDeg : ∀ x ∈ Ω, ∀ a, (imFn x a).totalDegree ≤ 3 * j + 1)
    (hSol1Deg : ∀ x ∈ Ω, (sol1 x).totalDegree ≤ 3 * j + 3)
    (hSol2Deg : ∀ x ∈ Ω, (sol2 x).totalDegree ≤ 3 * j + 1)
    (hImJet : ∀ a, JetBudget K w Ω Z (fun x => polyCutVec (3 * j + 1) (imFn x a)) (K_im * M_prev))
    (hSol1Jet : JetBudget K w Ω Z (fun x => polyCutVec (3 * j + 3) (sol1 x)) (C_p_j * (1 + gap⁻¹) * (K_g * M_prev)))
    (hSol2Jet : JetBudget K w Ω Z (fun x => polyCutVec (3 * j + 1) (sol2 x)) (C_p_j * (1 + gap⁻¹) * (K_g * M_prev)))
    (a : Fin n) :
    JetBudget K w Ω Z
      (fun x => polyCutVec (3 * (j + 1)) (b • imFn x a + (C (B x a) * sol1 x + C (conj (B x a)) * sol2 x)))
      (G_step * ((1 + gap⁻¹) * M_prev)) := by
  have hGap1 : 1 ≤ 1 + gap⁻¹ := by linarith [inv_pos.mpr hgap]
  have hImEmb := jetBudget_increase
    (jetBudget_clm opΩ hZΩ (cutEmbed (n := n) (show 3 * j + 1 ≤ 3 * (j + 1) by omega)) (hImJet a))
    ((mul_le_mul_of_nonneg_right (norm_cutEmbed_le_one _) (hImJet a).2.1).trans_eq (one_mul _))
  let bCLM : CutSpace n (3 * (j + 1)) →L[ℝ] CutSpace n (3 * (j + 1)) := complexSmulBilin b
  have hBnorm : ‖bCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [show bCLM v = b • v from rfl, norm_smul, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg v) hb1
  have hBIm := jetBudget_increase (jetBudget_clm opΩ hZΩ bCLM hImEmb)
    ((mul_le_mul_of_nonneg_right hBnorm hImEmb.2.1).trans_eq (one_mul _))
  have hSol2Emb := jetBudget_increase
    (jetBudget_clm opΩ hZΩ (cutEmbed (n := n) (show 3 * j + 1 ≤ 3 * (j + 1) by omega)) hSol2Jet)
    ((mul_le_mul_of_nonneg_right (norm_cutEmbed_le_one _) hSol2Jet.2.1).trans_eq (one_mul _))
  have hSol1Emb := jetBudget_increase
    (jetBudget_clm opΩ hZΩ (cutEmbed (n := n) (show 3 * j + 3 ≤ 3 * (j + 1) by omega)) hSol1Jet)
    ((mul_le_mul_of_nonneg_right (norm_cutEmbed_le_one _) hSol1Jet.2.1).trans_eq (one_mul _))
  have hBconj : JetBudget K w Ω Z (fun x => conj (B x a)) M_B := by
    have hCN : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c => by simp
    exact jetBudget_increase (jetBudget_clm opΩ hZΩ Complex.conjCLE.toContinuousLinearMap (hB a))
      ((mul_le_mul_of_nonneg_right hCN hMB).trans_eq (one_mul _))
  have hBsol1 := JetBudget.bilinear opΩ hZΩ (complexSmulBilin (V := CutSpace n (3 * (j + 1))))
    norm_complexSmulBilin_le_one (hB a) hSol1Emb
  have hBsol2 := JetBudget.bilinear opΩ hZΩ (complexSmulBilin (V := CutSpace n (3 * (j + 1))))
    norm_complexSmulBilin_le_one hBconj hSol2Emb
  have hHeadSum := jetBudget_add opΩ hZΩ hBIm (jetBudget_add opΩ hZΩ hBsol1 hBsol2)
  have hHeadBd :
      K_im * M_prev +
        ((2 : ℝ) ^ K * M_B * (C_p_j * (1 + gap⁻¹) * (K_g * M_prev)) +
          (2 : ℝ) ^ K * M_B * (C_p_j * (1 + gap⁻¹) * (K_g * M_prev))) ≤
        G_step * ((1 + gap⁻¹) * M_prev) := by
    have hProdPos : 0 < (1 + gap⁻¹) * M_prev := mul_pos (zero_lt_one.trans_le hGap1) hMprev
    have hT1 : K_im * M_prev ≤ K_im * ((1 + gap⁻¹) * M_prev) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hMprev.le hGap1) hKimNN
    have hT2 : (2 : ℝ) ^ K * M_B * (C_p_j * (1 + gap⁻¹) * (K_g * M_prev)) ≤
        (2 : ℝ) ^ K * M_B * (C_pair * K_g) * ((1 + gap⁻¹) * M_prev) := by
      have hA : C_p_j * (1 + gap⁻¹) * (K_g * M_prev) ≤ C_pair * (1 + gap⁻¹) * (K_g * M_prev) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCpLe (show 0 ≤ 1 + gap⁻¹ by positivity))
          (mul_nonneg hKgNN hMprev.le)
      calc
        (2 : ℝ) ^ K * M_B * (C_p_j * (1 + gap⁻¹) * (K_g * M_prev))
          ≤ (2 : ℝ) ^ K * M_B * (C_pair * (1 + gap⁻¹) * (K_g * M_prev)) :=
            mul_le_mul_of_nonneg_left hA (by positivity)
        _ = (2 : ℝ) ^ K * M_B * (C_pair * K_g) * ((1 + gap⁻¹) * M_prev) := by ring
    have hSumLe : K_im * ((1 + gap⁻¹) * M_prev) +
        ((2 : ℝ) ^ K * M_B * (C_pair * K_g) * ((1 + gap⁻¹) * M_prev) +
          (2 : ℝ) ^ K * M_B * (C_pair * K_g) * ((1 + gap⁻¹) * M_prev)) =
        (K_im + 2 * ((2 : ℝ) ^ K * M_B * (C_pair * K_g))) * ((1 + gap⁻¹) * M_prev) := by ring
    calc
      K_im * M_prev + _
        ≤ K_im * ((1 + gap⁻¹) * M_prev) +
            ((2 : ℝ) ^ K * M_B * (C_pair * K_g) * ((1 + gap⁻¹) * M_prev) +
              (2 : ℝ) ^ K * M_B * (C_pair * K_g) * ((1 + gap⁻¹) * M_prev)) :=
          add_le_add hT1 (add_le_add hT2 hT2)
      _ = (K_im + 2 * ((2 : ℝ) ^ K * M_B * (C_pair * K_g))) * ((1 + gap⁻¹) * M_prev) := hSumLe
      _ ≤ G_step * ((1 + gap⁻¹) * M_prev) := mul_le_mul_of_nonneg_right hGstep hProdPos.le
  refine jetBudget_congr opΩ hZΩ (jetBudget_increase hHeadSum hHeadBd) fun x hx => ?_
  dsimp only [bCLM, complexSmulBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.lsmul_apply,
    Complex.conjCLE_apply]
  rw [cutEmbed_polyCutVec _ (hImDeg x hx a), cutEmbed_polyCutVec _ (hSol1Deg x hx),
    cutEmbed_polyCutVec _ (hSol2Deg x hx), ← polyCutVec_smul_complex,
    ← polyCutVec_C_mul, ← polyCutVec_C_mul, ← polyCutVec_add, ← polyCutVec_add]

private lemma normalizedCoefficients_succ_jet {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    {n : ℕ} {κ : Type*} [Fintype κ] {S K j : ℕ} (hjS : j + 1 ≤ S)
    {M_Q M_R M_L M_B C_pair K_row K_im K_qim K_g G_step B₀ : ℝ}
    (hMQ : 0 ≤ M_Q) (hMR : 0 ≤ M_R) (hML : 0 ≤ M_L) (hMB : 0 ≤ M_B)
    (hGstep1 : 1 ≤ G_step) (hB01 : 1 ≤ B₀)
    (hKrow : K_row = ((S : ℝ) + 1) * ((2 : ℝ) ^ K * M_Q * (n : ℝ)))
    (hKim : K_im = (Fintype.card κ : ℝ) * ((2 : ℝ) ^ K * M_R * K_row))
    (hKqim : K_qim = (2 : ℝ) ^ K * M_Q * ((n : ℝ) * K_im))
    (hKg : K_g = (Fintype.card κ : ℝ) * ((2 : ℝ) ^ K * M_L * (K_qim + K_row)))
    (hGstep : K_im + 2 * ((2 : ℝ) ^ K * M_B * (C_pair * K_g)) ≤ G_step)
    {C_p_j : ℝ} (hCpLe : C_p_j ≤ C_pair)
    {Ω Z : Set E_dom} (opΩ : IsOpen Ω) (hZΩ : Z ⊆ Ω)
    {w : {r : ℝ // 0 < r}} {b : ℂ} {gap : ℝ} (hb1 : ‖b‖ ≤ 1) (hgap : 0 < gap)
    {Q : E_dom → ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → (κ → MvPolynomial (Fin n) ℂ)}
    {Q_cut : ∀ (k d : ℕ), E_dom → (Fin n → CutSpace n d) →L[ℝ] (κ → CutSpace n (k + d))}
    {R : E_dom → Matrix (Fin n) κ ℂ} {L : E_dom → Matrix (Fin 2) κ ℂ}
    {B : E_dom → Fin n → ℂ} {U : E_dom → Mat2Vec n}
    (hQ : ∀ k, 1 ≤ k → k ≤ S + 2 → ∀ d ≤ 3 * S,
      JetBudget K w Ω Z (Q_cut k d) M_Q ∧
      ∀ x ∈ Ω, ∀ f : Fin n → MvPolynomial (Fin n) ℂ, RowDegree d f →
        RowDegree (k + d) (Q x k f) ∧
        ∀ a : κ, Q_cut k d x (fun l => polyCutVec d (f l)) a = polyCutVec (k + d) (Q x k f a))
    (hR : ∀ a l, JetBudget K w Ω Z (fun x => R x a l) M_R)
    (hL : ∀ a l, JetBudget K w Ω Z (fun x => L x a l) M_L)
    (hB : ∀ l, JetBudget K w Ω Z (fun x => B x l) M_B)
    (hPairSpec :
      ∀ (g₁ g₂ : E_dom → MvPolynomial (Fin n) ℂ) (M_g : ℝ), 0 ≤ M_g →
        (∀ x ∈ Ω, (g₁ x).totalDegree ≤ (3 * j + 1) + 1 ∧ (g₂ x).totalDegree ≤ (3 * j + 1) + 1) →
        JetBudget K w Ω Z (fun x => polyCutVec ((3 * j + 1) + 1) (g₁ x)) M_g →
        JetBudget K w Ω Z (fun x => polyCutVec ((3 * j + 1) + 1) (g₂ x)) M_g →
        let sol := fun x => transportPair (3 * j + 1) 1 (mat2OfVec (U x)) (g₁ x) (g₂ x)
        JetBudget K w Ω Z (fun x => polyCutVec (3 * j + 1) (sol x).2) (C_p_j * (1 + gap⁻¹) * M_g) ∧
        JetBudget K w Ω Z (fun x => polyCutVec ((3 * j + 1) + 2) (sol x).1) (C_p_j * (1 + gap⁻¹) * M_g))
    (hPrevGr : ∀ x ∈ Ω, GradedCoefficients (normalizedCoefficients (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b j))
    (hPrevJet : ∀ t : Fin (j + 1), ∀ a : Fin n,
      JetBudget K w Ω Z
        (fun x => polyCutVec (3 * (j - t.val))
          (((normalizedCoefficients (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b j).get
            ⟨t.val, by rw [normalizedCoefficients_length]; exact t.isLt⟩) a))
        (B₀ * G_step ^ j * (1 + gap⁻¹) ^ j)) :
    let vs := fun x => normalizedCoefficients (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b (j + 1)
    (∀ x ∈ Ω, GradedCoefficients (vs x)) ∧
    ∀ t : Fin (j + 2), ∀ a : Fin n,
      JetBudget K w Ω Z
        (fun x => polyCutVec (3 * (j + 1 - t.val))
          (((vs x).get ⟨t.val, by rw [normalizedCoefficients_length]; exact t.isLt⟩) a))
        (B₀ * G_step ^ (j + 1) * (1 + gap⁻¹) ^ (j + 1)) := by
  classical
  intro vs
  have hGap1 : 1 ≤ 1 + gap⁻¹ := by linarith [inv_pos.mpr hgap]
  have hKrowNN : 0 ≤ K_row := by rw [hKrow]; positivity
  have hKimNN : 0 ≤ K_im := by rw [hKim]; positivity
  have hKqimNN : 0 ≤ K_qim := by rw [hKqim]; positivity
  have hKgNN : 0 ≤ K_g := by rw [hKg]; positivity
  let prev := fun x => normalizedCoefficients (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b j
  have hPrevLen (x : E_dom) : (prev x).length = j + 1 :=
    normalizedCoefficients_length (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b j
  let M_prev : ℝ := B₀ * G_step ^ j * (1 + gap⁻¹) ^ j
  have hMprevPos : 0 < M_prev := by dsimp only [M_prev]; positivity
  have hCoeffRowDeg (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (x : E_dom) (hx : x ∈ Ω) :
      RowDegree (3 * j + s) (coefficientRow (Q x) s (prev x)) :=
    nc_coeffRow_deg hjS hPrevLen hPrevGr (fun k hk1 hk2 d hd x hx f hf => ((hQ k hk1 hk2 d hd).2 x hx f hf).1)
      s hs1 hs2 x hx
  have hCoeffRowJet (s : ℕ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) (a : κ) :=
    nc_coeffRow_jet hjS hMQ hMprevPos.le hKrow opΩ hZΩ hPrevLen hPrevGr hQ hPrevJet s hs1 hs2 a
  let imFn (x : E_dom) : Fin n → MvPolynomial (Fin n) ℂ :=
    -(polyApply (constMatrix (R x)) (coefficientRow (Q x) 1 (prev x)))
  have hImDeg (x : E_dom) (hx : x ∈ Ω) : RowDegree (3 * j + 1) (imFn x) := by
    intro a
    change (-(∑ l : κ, C (R x a l) * coefficientRow (Q x) 1 (prev x) l)).totalDegree ≤ 3 * j + 1
    rw [totalDegree_neg]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun l _ => ?_)
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hCoeffRowDeg 1 le_rfl (by omega) x hx l)
  have hImJet (a : Fin n) := nc_imFn_jet hKim opΩ hZΩ hR (hCoeffRowJet 1 le_rfl (by omega)) a
  let rhsG (x : E_dom) (i : Fin 2) : MvPolynomial (Fin n) ℂ :=
    -(polyApply (constMatrix (L x)) (b • Q x 1 (imFn x) + coefficientRow (Q x) 2 (prev x)) i)
  have hGdeg (x : E_dom) (hx : x ∈ Ω) (i : Fin 2) : (rhsG x i).totalDegree ≤ 3 * j + 2 := by
    change (-(∑ a : κ, C (L x i a) * (b • Q x 1 (imFn x) a + coefficientRow (Q x) 2 (prev x) a))).totalDegree ≤ _
    rw [totalDegree_neg]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [smul_eq_C_mul]
      refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add]
      have h1 := ((hQ 1 le_rfl (by omega) (3 * j + 1) (by omega)).2 x hx (imFn x) (hImDeg x hx)).1 a
      omega
    · exact hCoeffRowDeg 2 (by omega) le_rfl x hx a
  have hGjet (i : Fin 2) :=
    nc_rhsG_jet hjS hKimNN hMprevPos.le hKqim hKg opΩ hZΩ hb1 hQ hL hImDeg hImJet
      (hCoeffRowJet 2 (by omega) le_rfl) i
  have hPair := hPairSpec (fun x => rhsG x 0) (fun x => rhsG x 1) (K_g * M_prev)
    (mul_nonneg hKgNN hMprevPos.le) (fun x hx => ⟨hGdeg x hx 0, hGdeg x hx 1⟩) (hGjet 0) (hGjet 1)
  let sol (x : E_dom) := transportPair (3 * j + 1) 1 (mat2OfVec (U x)) (rhsG x 0) (rhsG x 1)
  have hSolDeg (x : E_dom) (hx : x ∈ Ω) :
      ((sol x).2).totalDegree ≤ 3 * j + 1 ∧ ((sol x).1).totalDegree ≤ 3 * j + 3 := by
    have hSol2 : ((sol x).2).totalDegree ≤ 3 * j + 1 :=
      (mem_restrictTotalDegree _ _ _).mp (inverseAtPoles_preserves _ _ (physicalRowCurl_cut 1 zero_le_one _ (3 * j + 1)) _
        (Submodule.sub_mem _
          (gaussian_derivative_mem (3 * j + 1) 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hGdeg x hx 1)))
          (gaussian_derivative_mem (3 * j + 1) 1 _ ((mem_restrictTotalDegree _ _ _).mpr (hGdeg x hx 0)))))
    have hSol1 : ((sol x).1).totalDegree ≤ 3 * j + 3 := by
      have hRhsD1 : (rhsG x 0 + gaussianPolynomialAdjoint 1 ((mat2OfVec (U x)).col 0) (sol x).2).totalDegree ≤ 3 * j + 2 :=
        (totalDegree_add _ _).trans (max_le (hGdeg x hx 0)
          ((mem_restrictTotalDegree _ _ _).mp (gaussian_adjoint_mem (3 * j + 1) 1 _ ((mem_restrictTotalDegree _ _ _).mpr hSol2))))
      have hRhsD2 : (rhsG x 1 + gaussianPolynomialAdjoint 1 ((mat2OfVec (U x)).col 1) (sol x).2).totalDegree ≤ 3 * j + 2 :=
        (totalDegree_add _ _).trans (max_le (hGdeg x hx 1)
          ((mem_restrictTotalDegree _ _ _).mp (gaussian_adjoint_mem (3 * j + 1) 1 _ ((mem_restrictTotalDegree _ _ _).mpr hSol2))))
      exact cartesianPrimitive_deg_le (3 * j + 1) (mat2OfVec (U x)) _ hRhsD1 hRhsD2
    exact ⟨hSol2, hSol1⟩
  have hHeadEq (x : E_dom) (a : Fin n) :
      (normalizedParts (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b (prev x)).2 a =
        b • imFn x a + (C (B x a) * (sol x).1 + C (conj (B x a)) * (sol x).2) := by
    have hLenEq : 3 * (prev x).length - 2 = 3 * j + 1 := by rw [hPrevLen x]; omega
    dsimp only [normalizedParts, imFn, sol, rhsG, rankOne, Pi.add_apply, Pi.smul_apply, Pi.neg_apply]
    rw [hLenEq]
  have hHeadDeg (x : E_dom) (hx : x ∈ Ω) :
      RowDegree (3 * (prev x).length) (normalizedParts (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b (prev x)).2 := by
    intro a
    rw [hPrevLen x, hHeadEq x a]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · rw [smul_eq_C_mul]
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (hImDeg x hx a).trans (by omega))
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (hSolDeg x hx).2.trans (by omega))
      · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact (hSolDeg x hx).1.trans (by omega))
  have hGrNew : ∀ x ∈ Ω, GradedCoefficients (vs x) := fun x hx => ⟨hHeadDeg x hx, hPrevGr x hx⟩
  refine ⟨hGrNew, fun t a => ?_⟩
  rcases t with ⟨tv, htv⟩
  cases tv with
  | zero =>
    simp only [Nat.sub_zero]
    have hHead := nc_head_jet hMB hKimNN hKgNN hMprevPos hgap hCpLe hGstep opΩ hZΩ hb1
      hB hImDeg (fun x hx => (hSolDeg x hx).2) (fun x hx => (hSolDeg x hx).1)
      hImJet hPair.2 hPair.1 a
    have hStepEq : G_step * ((1 + gap⁻¹) * M_prev) = B₀ * G_step ^ (j + 1) * (1 + gap⁻¹) ^ (j + 1) := by
      dsimp only [M_prev]; rw [pow_succ, pow_succ]; ring
    refine jetBudget_congr opΩ hZΩ (jetBudget_increase hHead (le_of_eq hStepEq)) fun x _ => ?_
    have hGet0 : (vs x).get ⟨0, by rw [normalizedCoefficients_length]; exact Nat.zero_lt_succ _⟩ a =
        (normalizedParts (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b (prev x)).2 a := rfl
    exact congrArg (polyCutVec (3 * (j + 1))) ((hHeadEq x a).symm.trans hGet0.symm)
  | succ t' =>
    have htLt : t' < j + 1 := Nat.lt_of_succ_lt_succ htv
    have hSubEq : j + 1 - (t' + 1) = j - t' := by omega
    rw [hSubEq]
    have hPrev := hPrevJet ⟨t', htLt⟩ a
    have hGrow : B₀ * G_step ^ j * (1 + gap⁻¹) ^ j ≤ B₀ * G_step ^ (j + 1) * (1 + gap⁻¹) ^ (j + 1) := by
      have hCs : B₀ * G_step ^ j ≤ B₀ * G_step ^ (j + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hGstep1 (Nat.le_succ j)) (zero_le_one.trans hB01)
      have hGp : (1 + gap⁻¹) ^ j ≤ (1 + gap⁻¹) ^ (j + 1) := pow_le_pow_right₀ hGap1 (Nat.le_succ j)
      exact mul_le_mul hCs hGp (by positivity) (by positivity)
    refine jetBudget_congr opΩ hZΩ (jetBudget_increase hPrev hGrow) fun x _ => ?_
    have hGetS : (vs x).get ⟨t' + 1, by rw [normalizedCoefficients_length]; exact htv⟩ a =
        (prev x).get ⟨t', by rw [hPrevLen x]; exact htLt⟩ a := by
      simp only [vs, prev, normalizedCoefficients, List.get_eq_getElem, List.getElem_cons_succ]
    exact congrArg (polyCutVec (3 * (j - t'))) hGetS.symm

/-- **Inductive Parameter-Space Jet Bound for `normalizedCoefficients`**:
Given smooth parameter-dependent operators `Q_cut k d : E_dom → (Fin n → CutSpace n d) →L[ℝ] (κ → CutSpace n (k + d))`
(`1 ≤ k ≤ S + 2`, `d ≤ 3 * S`) agreeing with `Q x k` on polynomials of degree `≤ d` and satisfying
`JetBudget K w Ω Z _ M_Q`, together with smooth `(R, L, B)` bounded by `(M_R, M_L, M_B)` in
`JetBudget K w Ω Z`, `‖b‖ ≤ 1`, and `U` satisfying `‖U x‖ ≤ M_U`, `w^j * ‖D^j U x‖ ≤ M_dU * gap`,
`c_U ≤ λ_min(twoColumnGram U)`, and spectral floor `gap` up to `3 * S + n`, there exists a pure
Stage-A constant `C_histJet ≥ 1` such that EVERY entry of `vs(x) = normalizedCoefficients ... j`
(`j ≤ S`) satisfies:
`JetBudget K w Ω Z (fun x => polyCutVec (3 * S) ((vs x).get t a)) (C_histJet * (1 + gap⁻¹)^S)`! -/
theorem exists_normalizedCoefficients_jet_bound {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    (n : ℕ) (κ : Type*) [Fintype κ] (S K : ℕ)
    (M_Q M_R M_L M_B M_U M_dU c_U : ℝ)
    (hMQ : 0 ≤ M_Q) (hMR : 0 ≤ M_R) (hML : 0 ≤ M_L) (hMB : 0 ≤ M_B)
    (hMU : 0 ≤ M_U) (hMdU : 0 ≤ M_dU) (hcU : 0 < c_U) :
    ∃ C_histJet : ℝ, 1 ≤ C_histJet ∧
      ∀ {Ω Z : Set E_dom}, IsOpen Ω → Z ⊆ Ω →
      ∀ (w : {r : ℝ // 0 < r}) (b : ℂ) (gap : ℝ), ‖b‖ ≤ 1 → 0 < gap → gap ≤ 1 →
      ∀ (Q : E_dom → ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → (κ → MvPolynomial (Fin n) ℂ))
        (Q_cut : ∀ (k d : ℕ), E_dom → (Fin n → CutSpace n d) →L[ℝ] (κ → CutSpace n (k + d)))
        (R : E_dom → Matrix (Fin n) κ ℂ) (L : E_dom → Matrix (Fin 2) κ ℂ)
        (B : E_dom → Fin n → ℂ) (U : E_dom → Mat2Vec n),
        (∀ k, 1 ≤ k → k ≤ S + 2 → ∀ d ≤ 3 * S,
          JetBudget K w Ω Z (Q_cut k d) M_Q ∧
          ∀ x ∈ Ω, ∀ f : Fin n → MvPolynomial (Fin n) ℂ, RowDegree d f →
            RowDegree (k + d) (Q x k f) ∧
            ∀ a : κ, Q_cut k d x (fun l => polyCutVec d (f l)) a = polyCutVec (k + d) (Q x k f a)) →
        (∀ a l, JetBudget K w Ω Z (fun x => R x a l) M_R) →
        (∀ a l, JetBudget K w Ω Z (fun x => L x a l) M_L) →
        (∀ l, JetBudget K w Ω Z (fun x => B x l) M_B) →
        ContDiffOn ℝ ∞ U Ω →
        (∀ x ∈ Ω, (twoColumnGram (mat2OfVec (U x))).PosDef) →
        (∀ x ∈ Ω, ∀ v : EuclideanSpace ℂ (Fin 2),
          c_U * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec (U x)) *ᵥ (fun j => v j)).re) →
        (∀ x ∈ Ω, ∀ u ≤ 3 * S + n, ∀ v ≤ 3 * S + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross (mat2OfVec (U x))) (gramDet (mat2OfVec (U x))) +
            ((v : ℝ) + 1) * spectralMinus (gramCross (mat2OfVec (U x))) (gramDet (mat2OfVec (U x)))|) →
        (∀ x ∈ Z, ‖U x‖ ≤ M_U) →
        (∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ Z, (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j U x‖ ≤ M_dU * gap) →
        ∀ j ≤ S,
          let vs := fun x => normalizedCoefficients (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b j
          (∀ x ∈ Ω, GradedCoefficients (vs x)) ∧
          ∀ t : Fin (j + 1), ∀ a : Fin n,
            JetBudget K w Ω Z
              (fun x => polyCutVec (3 * S) (((vs x).get ⟨t.val, by rw [normalizedCoefficients_length]; exact t.isLt⟩) a))
              (C_histJet * (1 + gap⁻¹) ^ S) := by
  classical
  choose C_p hCpPos hCpSpec using fun D₀ : Fin (3 * S + 2) =>
    exists_transportPair_jet_bound (E_dom := E_dom) n D₀.val K M_U M_dU c_U hMU hMdU hcU
  obtain ⟨C_pMax, hCpMax⟩ := (Set.finite_range C_p).bddAbove
  let C_pair : ℝ := max 1 C_pMax
  have hCpairPos : 0 < C_pair := zero_lt_one.trans_le (le_max_left _ _)
  let K_row : ℝ := ((S : ℝ) + 1) * ((2 : ℝ) ^ K * M_Q * (n : ℝ))
  let K_im : ℝ := (Fintype.card κ : ℝ) * ((2 : ℝ) ^ K * M_R * K_row)
  let K_qim : ℝ := (2 : ℝ) ^ K * M_Q * ((n : ℝ) * K_im)
  let K_g : ℝ := (Fintype.card κ : ℝ) * ((2 : ℝ) ^ K * M_L * (K_qim + K_row))
  let G_step : ℝ := max 1 (K_im + 2 * ((2 : ℝ) ^ K * M_B * (C_pair * K_g)))
  have hGstep1 : 1 ≤ G_step := le_max_left _ _
  let B₀ : ℝ := max 1 (M_B * ‖polyCutVec (n := n) 0 (1 : MvPolynomial (Fin n) ℂ)‖)
  have hB01 : 1 ≤ B₀ := le_max_left _ _
  let C_step : ℕ → ℝ := fun j => B₀ * G_step ^ j
  let C_histJet : ℝ := C_step S
  have hChist1 : 1 ≤ C_histJet := by
    dsimp only [C_histJet, C_step]
    exact one_le_mul_of_one_le_of_one_le hB01 (one_le_pow₀ hGstep1)
  refine ⟨C_histJet, hChist1, ?_⟩
  intro Ω Z opΩ hZΩ w b gap hb1 hgap hgap1 Q Q_cut R L B U hQ hR hL hB hUsm hGram hLow hFloor hU0 hUd
  have hGap1 : 1 ≤ 1 + gap⁻¹ := by linarith [inv_pos.mpr hgap]
  have hCore : ∀ j ≤ S,
      let vs := fun x => normalizedCoefficients (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b j
      (∀ x ∈ Ω, GradedCoefficients (vs x)) ∧
      ∀ t : Fin (j + 1), ∀ a : Fin n,
        JetBudget K w Ω Z
          (fun x => polyCutVec (3 * (j - t.val))
            (((vs x).get ⟨t.val, by rw [normalizedCoefficients_length]; exact t.isLt⟩) a))
          (B₀ * G_step ^ j * (1 + gap⁻¹) ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _ vs
      have hGr : ∀ x ∈ Ω, GradedCoefficients (vs x) := fun x _ =>
        ⟨fun a => by
          dsimp only [vs, normalizedCoefficients, rankOne]
          rw [mul_one, totalDegree_C]; exact Nat.zero_le _, trivial⟩
      refine ⟨hGr, fun t a => ?_⟩
      rcases t with ⟨tv, htv⟩
      have ht0 : tv = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp htv)
      subst ht0
      simp only [Nat.sub_zero, pow_zero, mul_one]
      let scOne : ℂ →L[ℝ] CutSpace n 0 :=
        (complexSmulBilin (V := CutSpace n 0)).flip (polyCutVec (n := n) 0 (1 : MvPolynomial (Fin n) ℂ))
      have hScOneNorm : ‖scOne‖ ≤ ‖polyCutVec (n := n) 0 (1 : MvPolynomial (Fin n) ℂ)‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c => ?_
        rw [show scOne c = c • polyCutVec (n := n) 0 (1 : MvPolynomial (Fin n) ℂ) from rfl, norm_smul, mul_comm]
      have hB0' := jetBudget_increase (jetBudget_clm opΩ hZΩ scOne (hB a)) (by
        calc
          ‖scOne‖ * M_B ≤ ‖polyCutVec (n := n) 0 (1 : MvPolynomial (Fin n) ℂ)‖ * M_B :=
            mul_le_mul_of_nonneg_right hScOneNorm hMB
          _ ≤ B₀ := by dsimp only [B₀]; rw [mul_comm]; exact le_max_right _ _)
      refine jetBudget_congr opΩ hZΩ hB0' fun x _ => ?_
      change B x a • polyCutVec 0 (1 : MvPolynomial (Fin n) ℂ) =
        polyCutVec 0 ((normalizedCoefficients (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b 0).get
          ⟨0, by rw [normalizedCoefficients_length]; exact Nat.zero_lt_one⟩ a)
      simp only [normalizedCoefficients, rankOne, List.get_eq_getElem, List.getElem_cons_zero,
        ← polyCutVec_C_mul, mul_one]
    | succ j ih =>
      intro hjS
      obtain ⟨hPrevGr, hPrevJet⟩ := ih (Nat.le_of_succ_le hjS)
      have hD0lt : 3 * j + 1 < 3 * S + 2 := by omega
      have hCpLe : C_p ⟨3 * j + 1, hD0lt⟩ ≤ C_pair :=
        (hCpMax ⟨⟨3 * j + 1, hD0lt⟩, rfl⟩).trans (le_max_right _ _)
      exact normalizedCoefficients_succ_jet hjS hMQ hMR hML hMB hGstep1 hB01
        rfl rfl rfl rfl (le_max_right _ _) hCpLe opΩ hZΩ hb1 hgap
        hQ hR hL hB
        (fun g₁ g₂ M_g hMg hDeg hg₁ hg₂ =>
          hCpSpec ⟨3 * j + 1, hD0lt⟩ opΩ hZΩ w gap hgap hgap1 U hUsm hGram hLow
            (fun x hx u hu v hv => hFloor x hx u (by dsimp only at hu; omega) v (by dsimp only at hv; omega))
            hU0 hUd g₁ g₂ M_g hMg hDeg hg₁ hg₂)
        hPrevGr hPrevJet
  -- Embed every slot `3 * (j - t)` into `3 * S`
  intro j hjS vs
  obtain ⟨hGr, hJet⟩ := hCore j hjS
  refine ⟨hGr, fun t a => ?_⟩
  have hEmb := jetBudget_increase
    (jetBudget_clm opΩ hZΩ (cutEmbed (n := n) (show 3 * (j - t.val) ≤ 3 * S by omega)) (hJet t a))
    ((mul_le_mul_of_nonneg_right (norm_cutEmbed_le_one _) (hJet t a).2.1).trans_eq (one_mul _))
  have hBd : B₀ * G_step ^ j * (1 + gap⁻¹) ^ j ≤ C_histJet * (1 + gap⁻¹) ^ S := by
    have hCs : B₀ * G_step ^ j ≤ C_histJet :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hGstep1 hjS) (zero_le_one.trans hB01)
    have hGp : (1 + gap⁻¹) ^ j ≤ (1 + gap⁻¹) ^ S := pow_le_pow_right₀ hGap1 hjS
    exact mul_le_mul hCs hGp (by positivity) (by positivity)
  refine jetBudget_congr opΩ hZΩ (jetBudget_increase hEmb hBd) fun x hx => ?_
  have hLenJ : (vs x).length = j + 1 :=
    normalizedCoefficients_length (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b j
  have hDeg : (((vs x).get ⟨t.val, by rw [hLenJ]; exact t.isLt⟩) a).totalDegree ≤ 3 * (j - t.val) := by
    have hG := gradedCoefficients_get_deg (vs x) (hGr x hx) ⟨t.val, by rw [hLenJ]; exact t.isLt⟩ a
    have hEqDeg : 3 * ((vs x).length - 1 - t.val) = 3 * (j - t.val) := by rw [hLenJ]; omega
    rwa [hEqDeg] at hG
  exact cutEmbed_polyCutVec _ hDeg

end TransportHistoryJets

#print axioms polyCutVec_cutSpaceEquiv
#print axioms cutEmbed_apply
#print axioms polyMulBilin_apply
#print axioms polyPderivCLM_apply
#print axioms exists_dualMat_jet_bound
#print axioms exists_cartesianPrimitive_jet_bound
#print axioms exists_transportPair_jet_bound
#print axioms exists_normalizedCoefficients_jet_bound

end CriticalEmbedding.Feedback.Neon2TransportMenuJets
