import CriticalEmbedding.Convergence.PhysicalMissingContact

/-! Removing the axial term of the *same measured* doubled word,
without dividing by the frequency or assuming it has fixed rank. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators InnerProductSpace ContDiff Topology Classical

namespace CriticalEmbedding.Convergence.FreshRegister
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing

variable {n : ℕ} {M L : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Key" => (ℕ ⊕ ℕ)
local notation "FRow" => (Key →₀ ℤ)
local notation "Site" => MixedPhysicalSite Key L n M
local notation "Weight" => MixedPhysicalWeight Key n M
local notation "Pos" => {s : ℝ // 0 < s}

set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false


open scoped TensorProduct
open CriticalEmbedding.Phase1


local notation "UnitWidth" => (⟨1,one_pos⟩ : Pos)

section Axial
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

def alignedRead (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (t : X)
    (H : StrongDual ℝ S) : StrongDual ℝ S :=
  H (j.symm (symmetricSquareProduct X t t)) • integerFeedbackStressRead j (ξ.smulRight ξ)

/-- The rank-one stress is the actual mixed symbol with coincident slots. -/
theorem axis_mixed (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) :
    integerFeedbackStressRead j (ξ.smulRight ξ) = mixedStressCovector j ξ ξ := by
  apply stress_products_ext j
  intro u v
  rw [integerFeedbackStressRead_product,mixedStressCovector_apply,j.apply_symm_apply,
    contractionKernelCovectorEval_apply,contractionKernelQuotientMap_product]
  simp only [ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smul_apply,
    map_add,map_smul,smul_eq_mul]
  ring!

/-- At the centre, the only linear term is the same material row
functional as in the first ordinary operator, with the second covector
taken to be ξ. No metric derivative remains, even if the metric varies. -/
theorem axial_physical_drift {q : ℕ} {Ω : Set X} (op : IsOpen Ω)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (t : X) (H : StrongDual ℝ S)
    (met : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] E q)
    (hM : ContDiffOn ℝ 1 (fun x ↦ (met x).toContinuousLinearMap) Ω)
    (hB : ContDiffOn ℝ 1 row Ω) (pos : ∀ x ∈ Ω, ∀ v, v ≠ 0 → 0 < met x v v)
    (onto : ∀ x ∈ Ω, Surjective (row x)) {c : X} (hc : c ∈ Ω)
    (u : X) (s : S) (live : s ∈ (row c).ker) :
    let P := fun z ↦ metricKernelProjection (met z) (row z)
    alignedRead j ξ t ((1/2:ℝ) • H) (fderiv ℝ P c u s) =
      -(H (j.symm (symmetricSquareProduct X t t))/2) *
        metricRowCoefficient (met c) (row c) (mixedStressCovector j ξ ξ) (fderiv ℝ row c u s) := by
  intro P
  have exactP : fderiv ℝ P c u s = -metricRowRightInverse (met c) (row c) (fderiv ℝ row c u s) :=
    fderiv_metricKernelProjection_apply_of_mem op met row hM hB pos onto hc u s live
  rw [exactP,alignedRead,axis_mixed,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    smul_eq_mul,smul_eq_mul,map_neg,metricRowCoefficient,ContinuousLinearMap.comp_apply]
  ring
#print axioms axial_physical_drift

/-- Expand exactly one shear in each slot. This identity holds even
when ξ vanishes, and charges the non-axial defect through the mixed
transverse/ambient products, not the expensive ambient square. -/
theorem axial_split (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (t : X)
    (H : StrongDual ℝ S) (u v : X) :
    let P := shear ξ t
    let Q := ξ.smulRight t
    (H - alignedRead j ξ t H) (j.symm (symmetricSquareProduct X u v)) =
      H (j.symm (symmetricSquareProduct X (P u) v)) +
      H (j.symm (symmetricSquareProduct X (Q u) (P v))) := by
  intro P Q
  let B := (TensorProduct.curry
    ((H.toLinearMap.comp j.symm.toLinearMap).comp (symmetricSquareQuotient X))).toContinuousBilinearMap
  rw [ContinuousLinearMap.sub_apply,alignedRead,ContinuousLinearMap.smul_apply,
    integerFeedbackStressRead_product,smul_eq_mul]
  change B u v - B t t *((ξ u * ξ v + ξ v * ξ u)/2) = B (u - ξ u • t) v +
    B (ξ u • t) (v - ξ v • t)
  simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem axial_price (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {N : ℕ} {d : Pos} {Ω Z : Set X} {cap : ℝ}, IsOpen Ω → Z ⊆ Ω → 0 ≤ cap →
    ∀ (ξ : StrongDual ℝ X) (t : X) (H : X → StrongDual ℝ S),
    (∀ u, ξ (shear ξ t u) = 0 ∧ ‖shear ξ t u‖ ≤ ‖u‖) →
    (∀ u v : X, ξ u = 0 ∨ ξ v = 0 →
      ForcingJet N d Ω Z (fun z ↦ H z (j.symm (symmetricSquareProduct X u v)))
        (cap*‖u‖*‖v‖)) →
    ∀ s : S, ForcingJet N d Ω Z (fun z ↦ H z s - alignedRead j ξ t (H z) s)
      (K*‖s‖*cap) := by
  obtain ⟨K,hK,paid⟩ := all_missing_price j
  refine ⟨3*K,by positivity,?_⟩
  intro N d Ω Z cap op sub pos ξ t H shearCost cross s
  let R := fun z ↦ H z - alignedRead j ξ t (H z)
  have vac : s ∈ (coordinatePencilOperator j (0 : StrongDual ℝ X) (ContinuousLinearMap.id ℝ S)).flip.ker := by
    change (coordinatePencilOperator j (0 : StrongDual ℝ X) (ContinuousLinearMap.id ℝ S)).flip s = 0
    apply ContinuousLinearMap.ext; intro β
    change mixedStressCovector j (0 : StrongDual ℝ X) β s = 0
    simp [mixedStressCovector_apply]
  have cost (u v : X) (_ : (0 : StrongDual ℝ X) u = 0) (_ : (0 : StrongDual ℝ X) v = 0) :
      ForcingJet N d Ω Z (fun y ↦ R y (j.symm (symmetricSquareProduct X u v))) (3*cap*‖u‖*‖v‖) := by
    let P := shear ξ t
    let Q := ξ.smulRight t
    have sh : ‖Q u‖ ≤ 2*‖u‖ := calc
      _ = ‖u-P u‖ := by rw [show u-P u = Q u from sub_sub_cancel u (Q u)]
      _ ≤ ‖u‖+‖P u‖ := norm_sub_le _ _
      _ ≤ _ := by rw [two_mul]; exact add_le_add le_rfl (shearCost u).2
    have p := cross (P u) v (Or.inl (shearCost u).1)
    have q := cross (Q u) (P v) (Or.inr (shearCost v).1)
    have sum := ForcingJet.add op sub p q
    have price : cap*‖P u‖*‖v‖+cap*‖Q u‖*‖P v‖ ≤ 3*cap*‖u‖*‖v‖ := by
      have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (shearCost u).2 pos) (norm_nonneg v)
      have b := mul_le_mul (mul_le_mul_of_nonneg_left sh pos) (shearCost v).2
        (norm_nonneg _) (mul_nonneg pos (by positivity))
      exact (add_le_add a b).trans_eq (by ring)
    exact ForcingJet.congr op sub (sum.increase price) (fun y _ ↦ axial_split j ξ t (H y) u v)
  exact (paid op sub (show 0 ≤ 3*cap by positivity) 0 R cost s vac).increase (le_of_eq (by ring))
#print axioms axial_split
#print axioms axial_price
end Axial

section Cross
local notation "Pair" => Y × Y

private theorem read_uniform {N : ℕ} {Ω Z : Set X} {d : Pos} {A B : X → X →L[ℝ] Y} {feePoint : ℝ}
    (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (re : ForcingJet N d Ω Z A feePoint)
    (im : ForcingJet N d Ω Z B feePoint) (u : X) :
    pairPaid N d Ω Z (fun z ↦ (A z u,B z u)) (feePoint*‖u‖) := by
  let ev : (X →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y u
  have short : ‖ev‖ ≤ ‖u‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun F ↦ (F.le_opNorm u).trans_eq (mul_comm _ _))
  have h := (mul_le_mul_of_nonneg_right short re.budget.2.1).trans_eq (mul_comm _ _)
  exact ⟨(ForcingJet.linear op inside ev re).increase h,(ForcingJet.linear op inside ev im).increase h⟩

private theorem crossed_reading {N : ℕ} {Ω Z : Set X} {d : Pos}
    {A : X → X → Pair} {full slow : ℝ} {ξ : StrongDual ℝ X}
    (op : IsOpen Ω) (inside : Z ⊆ Ω)
    (whole : ∀ u, pairPaid N d Ω Z (fun y ↦ A y u) (full*‖u‖))
    (perp : ∀ u, ξ u = 0 → pairPaid N d Ω Z (fun y ↦ A y u) (slow*‖u‖))
    (mask : X → ℝ) {μ : ℝ} (aperture : ForcingJet N d Ω Z mask μ)
    (u v : X) (hit : ξ u = 0 ∨ ξ v = 0) (H I₀ : X → ℝ)
    (equal : ∀ y ∈ Ω, (H y:ℂ)+Complex.I*(I₀ y:ℂ) =
      (mask y:ℂ)*squareRead (A y u) (A y v)/2) :
    let price := (2:ℝ)^N*μ*((2:ℝ)^N*slow*full)/2
    ForcingJet N d Ω Z H (price*‖u‖*‖v‖) ∧ ForcingJet N d Ω Z I₀ (price*‖u‖*‖v‖) := by
  intro price
  let r := fun y ↦ squareRead (A y u) (A y v)
  let b := (2:ℝ)^N*slow*full*‖u‖*‖v‖
  have prod : ForcingJet N d Ω Z (fun y ↦ (r y).re) b ∧
      ForcingJet N d Ω Z (fun y ↦ (r y).im) b := by
    rcases hit with left|right
    · rw [show b = (2:ℝ)^N*(slow*‖u‖)*(full*‖v‖) by dsimp [b]; ring]
      exact square_charge op inside (perp u left) (whole v)
    · rw [show b = (2:ℝ)^N*(full*‖u‖)*(slow*‖v‖) by dsimp [b]; ring]
      exact square_charge op inside (whole u) (perp v right)
  have cost : |(1/2:ℝ)| *((2:ℝ)^N*μ*b) = price*‖u‖*‖v‖ := by
    rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    dsimp [price,b]; ring
  rw [←cost]
  constructor
  · refine ForcingJet.congr op inside (ForcingJet.scale op inside (1/2:ℝ)
      (ForcingJet.product op inside aperture prod.1)) ?_
    intro y hy
    have val := congrArg Complex.re (equal y hy)
    change H y = (1/2)*(mask y * (r y).re)
    simp [Complex.mul_re,Complex.mul_im] at val
    dsimp only [r]
    linarith
  · refine ForcingJet.congr op inside (ForcingJet.scale op inside (1/2:ℝ)
      (ForcingJet.product op inside aperture prod.2)) ?_
    intro y hy
    have val := congrArg Complex.im (equal y hy)
    change I₀ y = (1/2)*(mask y * (r y).im)
    simp [Complex.mul_re,Complex.mul_im] at val
    dsimp only [r]
    linarith

/-- The unique potentially large contribution is axial. Its
coefficient is read from this very same paid harmonic, not a different
or independently chosen amplitude. -/
theorem primary_axial {S F : Type*} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (site : Site) (U : Weight)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count)
    («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (N : ℕ) (d : Pos) (Ω Q Z : Set X)
    (op : IsOpen Ω) (openQ : IsOpen Q) (inside : Z ⊆ Ω)
    (center : X) (ξ : StrongDual ℝ X) (a b : X → Y) (ρ feePoint : ℝ)
    (maps : MapsTo (GaussianPrimary.offset center d) Ω Q)
    (re : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • a y) feePoint)
    (im : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • b y) feePoint)
    (mask : X → ℝ) {μ : ℝ} (mprice : ForcingJet N d Ω Z mask μ)
    (small : (d:ℝ) ≤ 1) (smooth : ContMDiff IM IY ∞ (U.weight.imagField slot))
    (body : tsupport mask ⊆ (site.chart «D».source).target),
    let o := «D».source
    let e := site.chart o
    let k : Key := .inl slot.val
    let W := «D».withFoldedSource j site U U U 0 mask
    let fee := |ρ| * feePoint*(1+(2:ℝ)^N*‖ξ‖)
    let rate := (2:ℝ)^N*μ*((2:ℝ)^N*((2:ℝ)^N*(|ρ| * feePoint))*fee)/2
    let R := fun z ↦ (1/2:ℝ) • W.forcing.1 z
    let I₀ := fun z ↦ (1/2:ℝ) • W.forcing.2 z
    e ∈ maximalAtlas IM ∞ M → Ω ⊆ e.target →
    site.wavelength o k = (d:ℝ)^2 →
    EqOn (site.phase o k) (GaussianPrimary.phase ξ center) Ω →
    EqOn (U.weight.realField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.realPosition ξ a b center d) Ω →
    EqOn (U.weight.imagField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.imagPosition ξ a b center d) Ω →
    let t := (contractive_shear ξ).choose
    ∀ s : S,
    ForcingJet N d Ω Z (fun z ↦ R z s - alignedRead j ξ t (R z) s)
      (K*‖s‖*((d:ℝ)*rate)) ∧
    ForcingJet N d Ω Z (fun z ↦ I₀ z s - alignedRead j ξ t (I₀ z) s)
      (K*‖s‖*((d:ℝ)*rate)) := by
  obtain ⟨K,hK,paid⟩ := axial_price j
  refine ⟨K,hK,?_⟩
  intro site U named slot «D» dbl N d Ω Q Z op openQ inside center ξ a b ρ feePoint maps re im mask μ
    mprice small smooth body o e k W fee rate R I₀ he target wave letter realPos imagPos
  have free := re.budget.2.1
  have cut := mprice.budget.2.1
  have pos : 0 ≤ (d:ℝ)*rate := by
    have hd := d.property
    dsimp [rate,fee]
    positivity
  let tab := WeightCarrierTable.integer U.weight U.label (site.phase o) (site.wavelength o)
  have same : tab.phase slot = materialIntegerPhase (Finsupp.single k 1) (site.phase o) (site.wavelength o) := by
    change materialIntegerPhase (U.label slot) _ _ = _
    rw [named]
  have full := sampled_gaussian_native_velocity slot k tab (site.phase o) (site.wavelength o)
    same e he smooth N d small wave Ω Q Z op openQ inside target center ξ a b ρ feePoint maps letter
    realPos imagPos re im
  have slow := gaussian_transverse_price slot k tab (site.phase o) (site.wavelength o) same e he
    N d wave Ω Q Z op openQ inside target center ξ a b ρ feePoint maps letter realPos imagPos re im
  let A := fun z u ↦ realVelocityCoefficients tab e z u (some slot)
  have whole (u : X) : pairPaid N d Ω Z (fun z ↦ A z u) (fee*‖u‖) := by
    have val := read_uniform op inside full.1 full.2 u
    have eq : (fun z ↦ ((fullIntegerVelocityOperators tab e z (some slot)).1 u,
        (fullIntegerVelocityOperators tab e z (some slot)).2 u)) = (fun z ↦ A z u) :=
      funext (fun z ↦ fullIntegerVelocityOperators_apply tab e z u (some slot))
    unfold pairPaid at val ⊢
    exact ⟨ForcingJet.congr op inside val.1 (fun z _ ↦ congrArg Prod.fst (congrFun eq z).symm),
      ForcingJet.congr op inside val.2 (fun z _ ↦ congrArg Prod.snd (congrFun eq z).symm)⟩
  let slower := (2:ℝ)^N*((d:ℝ)*(|ρ| *feePoint))
  have perp (u : X) (hu : ξ u = 0) : pairPaid N d Ω Z (fun z ↦ A z u) (slower*‖u‖) :=
    slow (fun _ ↦ u) (fun _ _ ↦ hu) (ForcingJet.const u)
  let s₀ := fun u v ↦ j.symm (symmetricSquareProduct X u v)
  have test (u v : X) (hit : ξ u = 0 ∨ ξ v = 0) :
      ForcingJet N d Ω Z (fun z ↦ R z (s₀ u v)) ((d:ℝ)*rate*‖u‖*‖v‖) ∧
      ForcingJet N d Ω Z (fun z ↦ I₀ z (s₀ u v)) ((d:ℝ)*rate*‖u‖*‖v‖) := by
    rw [show (d:ℝ)*rate = (2:ℝ)^N*μ*((2:ℝ)^N*slower*fee)/2 by unfold rate slower; ring]
    refine crossed_reading op inside whole perp mask mprice u v hit _ _ ?_
    intro y hy
    refine Eq.trans ?_ (primary_half_principal j site U named slot «D» dbl mask y (target hy) u v)
    simp only [R,I₀,s₀,ContinuousLinearMap.smul_apply,smul_eq_mul]
    push_cast
    ring
  intro t
  have contract := (contractive_shear ξ).choose_spec
  exact fun s ↦ ⟨paid op inside pos ξ t R contract (fun u v h ↦ (test u v h).1) s,
    paid op inside pos ξ t I₀ contract (fun u v h ↦ (test u v h).2) s⟩

#print axioms primary_axial
end Cross


section Linear
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

private theorem displacement_at {Ω : Set X} (N : ℕ) (c y : X) (d : Pos) :
    ForcingJet N d Ω {c+(d:ℝ) • y} (fun z ↦ z-c) ((1+‖y‖)*(d:ℝ)) := by
  let f := fun z : X ↦ z-c
  have hd : 0 < (d:ℝ) := d.property
  have sm : ContDiff ℝ ∞ f := contDiff_id.sub contDiff_const
  have df : fderiv ℝ f = (fun _ ↦ (ContinuousLinearMap.id ℝ X)) := by
    funext z
    exact ((hasFDerivAt_id z).sub_const c).fderiv
  refine ⟨sm.contDiffOn,sm.contDiffOn.of_le (by simp),by positivity,?_⟩
  intro m hm z hz
  rw [mem_singleton_iff] at hz
  subst z
  cases m with
  | zero =>
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos hd,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hd.le
  | succ k =>
    change (d:ℝ)^(k+1)*‖iteratedFDeriv ℝ (k+1) f (c+(d:ℝ) • y)‖ ≤ _
    rw [←norm_iteratedFDeriv_fderiv,df,pow_succ',mul_assoc]
    have cost := (ForcingJet.const (U:=Ω) (Z:={c+(d:ℝ) • y}) (ell:=d) (N:=N)
      (ContinuousLinearMap.id ℝ X)).budget.2.2 k (by omega) _ (mem_singleton _)
    rw [mul_comm _ (d:ℝ)]
    exact mul_le_mul_of_nonneg_left (cost.trans (ContinuousLinearMap.norm_id_le.trans
      (le_add_of_nonneg_right (norm_nonneg _)))) hd.le

/-- Lift all scalar jet prices to the moving linear slot, charging
the dimension of the observation chart only, not the packet count. -/
theorem axial_drift_price {N : ℕ} {d : Pos} {Ω : Set X} (op : IsOpen Ω)
    (c y : X) (hit : c+(d:ℝ) • y ∈ Ω) (F : X → StrongDual ℝ S)
    (B : X →L[ℝ] S) {a feePoint : ℝ} (bound : ‖B‖ ≤ a) (p : 0 ≤ feePoint)
    (paid : ∀ s, ForcingJet N d Ω {c+(d:ℝ) • y} (fun z ↦ F z s) (feePoint*‖s‖*(d:ℝ))) :
    let b := Module.finBasis ℝ X
    let price := ∑ i, ‖(b.coord i).toContinuousLinearMap‖*‖b i‖
    ForcingJet N d Ω {c+(d:ℝ) • y} (fun z ↦ F z (B (z-c)))
      ((2:ℝ)^N*price*a*feePoint*(1+‖y‖)*(d:ℝ)^2) := by
  intro b price
  let x := c+(d:ℝ) • y
  have sub : ({x} : Set X) ⊆ Ω := singleton_subset_iff.mpr hit
  let r := fun i ↦ (b.coord i).toContinuousLinearMap
  let cost := fun i ↦ (2:ℝ)^N*(‖r i‖*((1+‖y‖)*(d:ℝ)))*(feePoint*(a*‖b i‖)*(d:ℝ))
  have item (i) : ForcingJet N d Ω {x} (fun z ↦ r i (z-c) • F z (B (b i))) (cost i) := by
    have one := ForcingJet.linear op sub (r i) (displacement_at N c y d)
    have two := (paid (B (b i))).increase
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))) p) d.property.le)
    exact ForcingJet.product op sub one two
  have all := ForcingJet.sum op sub Finset.univ (fun i z ↦ r i (z-c) • F z (B (b i))) cost
    (fun i _ ↦ item i)
  have amount : ∑ i, cost i = (2:ℝ)^N*price*a*feePoint*(1+‖y‖)*(d:ℝ)^2 := by
    dsimp only [price,r,cost]
    simp only [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [amount] at all
  refine ForcingJet.congr op sub all ?_
  intro z _
  change F z (B (z-c)) = _
  conv_lhs => rw [← b.sum_repr (z-c)]
  rw [map_sum,map_sum]
  simp only [map_smul] <;> rfl

#print axioms axial_drift_price
end Linear

section AxialAssembly
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

def driftPrice (n : ℕ) : ℝ :=
  let b := Module.finBasis ℝ (E n)
  ∑ i, ‖(b.coord i).toContinuousLinearMap‖*‖b i‖

theorem driftPrice_nonneg (n : ℕ) : 0 ≤ driftPrice n :=
  Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem axial_after_linear {Ω K : Set X} {N : ℕ} {d w : Pos} {feePoint A U : ℝ} (op : IsOpen Ω)
    (c y : X) (hit : c+(d:ℝ) • y ∈ Ω) (hc : c ∈ K) (upper : (w:ℝ) ≤ 1)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (t : X)
    (H : X → StrongDual ℝ S) (P : X → S →L[ℝ] S) (s : S) (pos : 0 ≤ feePoint)
    (projection : ForcingJet (N+1) w Ω K (fderiv ℝ P) A)
    (paid : ∀ u : S, ForcingJet N d Ω {c+(d:ℝ) • y}
      (fun z ↦ ((1/2:ℝ) • H z) u - alignedRead j ξ t ((1/2:ℝ) • H z) u) (feePoint*‖u‖*(d:ℝ)))
    (rem : ForcingJet N d Ω {c+(d:ℝ) • y}
      (fun z ↦ H z (P z s)/2 - H z (fderiv ℝ P c (z-c) s)/2)
      (U*‖s‖*(1+‖y‖)^2*((d:ℝ)^2/(w:ℝ)))) :
    ForcingJet N d Ω {c+(d:ℝ) • y}
      (fun z ↦ H z (P z s)/2 - alignedRead j ξ t ((1/2:ℝ) • H z) (fderiv ℝ P c (z-c) s))
      ((U+(2:ℝ)^N*driftPrice n*A*feePoint)*‖s‖*(1+‖y‖)^2*((d:ℝ)^2/(w:ℝ))) := by
  let x := c+(d:ℝ) • y
  have sub : ({x} : Set X) ⊆ Ω := singleton_subset_iff.mpr hit
  let F := fun z ↦ (1/2:ℝ) • H z - alignedRead j ξ t ((1/2:ℝ) • H z)
  let V := (ContinuousLinearMap.apply ℝ S s).comp (fderiv ℝ P c)
  have A₀ := projection.budget.2.1
  have bound : ‖V‖ ≤ A*‖s‖ := by
    have proj : ‖fderiv ℝ P c‖ ≤ A := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using
        projection.budget.2.2 0 (Nat.zero_le _) c hc
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    change ‖fderiv ℝ P c u s‖ ≤ _
    exact ((fderiv ℝ P c u).le_opNorm s).trans
      ((mul_le_mul_of_nonneg_right (((fderiv ℝ P c).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right proj (norm_nonneg u))) (norm_nonneg s)).trans_eq (by ring))
  have drift := axial_drift_price op c y hit F V bound pos paid
  have combined := ForcingJet.add op sub rem drift
  refine (ForcingJet.congr (g:=fun z ↦ H z (P z s)/2 -
    alignedRead j ξ t ((1/2:ℝ) • H z) (fderiv ℝ P c (z-c) s)) op sub combined ?_).increase ?_
  · intro z _
    change _ = (H z (P z s)/2 - H z (fderiv ℝ P c (z-c) s)/2) +
      (((1/2:ℝ) • H z) (fderiv ℝ P c (z-c) s) -
       alignedRead j ξ t ((1/2:ℝ) • H z) (fderiv ℝ P c (z-c) s))
    rw [ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  · have short : (d:ℝ)^2 ≤ (d:ℝ)^2/(w:ℝ) :=
      (le_div_iff₀ w.property).mpr (mul_le_of_le_one_right (sq_nonneg _) upper)
    have weight : (1+‖y‖) ≤ (1+‖y‖)^2 := by
      rw [pow_two]
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (norm_nonneg _))
    have norm := driftPrice_nonneg n
    let base := (2:ℝ)^N*driftPrice n*(A*‖s‖)*feePoint
    have major : base*((1+‖y‖)*(d:ℝ)^2) ≤ base*((1+‖y‖)^2*((d:ℝ)^2/(w:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul weight short (sq_nonneg _) (sq_nonneg _))
        (by unfold base; positivity)
    change U*‖s‖*(1+‖y‖)^2*((d:ℝ)^2/(w:ℝ))+base*(1+‖y‖)*(d:ℝ)^2 ≤ _
    rw [mul_assoc base]
    exact (add_le_add le_rfl major).trans_eq (by unfold base; ring)

#print axioms axial_after_linear
end AxialAssembly

/-- A width-uniform slot tariff with no ambient-source or
transverse-row hypothesis: the sole unpaid term is the axis-aligned
coefficient of the actual measured row against the linear projection
drift.  Neither coefficient can be independently selected. -/
theorem primary_axial_contact {S F : Type*} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ K K₁ : ℝ, 0 ≤ K ∧ 0 ≤ K₁ ∧ ∀ (site : Site) (U : Weight)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count)
    («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (N : ℕ) (d w : Pos) (Ω Q buffer : Set X)
    (op : IsOpen Ω) (openQ : IsOpen Q) (inside : buffer ⊆ Ω) (cvx : Convex ℝ buffer)
    (center y : X) (ξ : StrongDual ℝ X) (a b : X → Y) (ρ feePoint A : ℝ)
    (met : X → S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] E q)
    (start : center ∈ buffer) (width : (d:ℝ) ≤ w) (upper : (w:ℝ) ≤ 1),
    let x := center+(d:ℝ) • y
    let Z : Set X := {x}
    ∀ (hit : x ∈ buffer)
    (maps : MapsTo (GaussianPrimary.offset center d) Ω Q)
    (re : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • a y) feePoint)
    (im : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • b y) feePoint)
    (mask : X → ℝ) {μ : ℝ} (mprice : ForcingJet N d Ω Z mask μ),
    let o := «D».source
    let e := site.chart o
    let k : Key := .inl slot.val
    let W := «D».withFoldedSource j site U U U 0 mask
    let fee := (2:ℝ)^N*(|ρ| *feePoint)
    let cap := (2:ℝ)^N*μ*((2:ℝ)^N*fee*fee)/2
    let P : X → S →L[ℝ] S := fun z ↦ metricKernelProjection (met z) (row z)
    e ∈ maximalAtlas IM ∞ M → Ω ⊆ e.target →
    site.wavelength o k = (d:ℝ)^2 →
    EqOn (site.phase o k) (GaussianPrimary.phase ξ center) Ω →
    EqOn (U.weight.realField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.realPosition ξ a b center d) Ω →
    EqOn (U.weight.imagField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.imagPosition ξ a b center d) Ω →
    ContMDiff IM IY ∞ (U.weight.imagField slot) → tsupport mask ⊆ e.target →
    let raw := |ρ| * feePoint*(1+(2:ℝ)^N*‖ξ‖)
    let L₀ := (2:ℝ)^N*μ*(registeredDualPrice j*((2:ℝ)^N*raw*raw))
    ContDiffOn ℝ ∞ P Ω → ForcingJet (N+1) w Ω buffer (fderiv ℝ P) A →
    let rate := (2:ℝ)^N*μ*((2:ℝ)^N*((2:ℝ)^N*(|ρ| * feePoint))*raw)/2
    let t := (contractive_shear ξ).choose
    ∀ s ∈ (row center).ker, (∀ β, mixedStressCovector j ξ β s = 0) →
    let diff := fun (H : X → StrongDual ℝ S) (z : X) ↦
      H z (P z s)/2 - alignedRead j ξ t ((1/2:ℝ) • H z) (fderiv ℝ P center (z-center) s)
    let price := (K*cap+(2:ℝ)^N*L₀*A/2+(2:ℝ)^N*driftPrice n*A*(K₁*rate))*‖s‖*(1+‖y‖)^2*((d:ℝ)^2/(w:ℝ))
    ForcingJet N d Ω Z (diff W.forcing.1) price ∧ ForcingJet N d Ω Z (diff W.forcing.2) price := by
  obtain ⟨K,hK,paid⟩ := primary_after_linear (M:=M) (L:=L) (F:=F) (q:=q) j
  obtain ⟨K₁,hK₁,cross⟩ := primary_axial (M:=M) (L:=L) (F:=F) (q:=q) j
  refine ⟨K,K₁,hK,hK₁,?_⟩
  intro site U named slot «D» dbl N d w Ω Q buffer op openQ inside cvx center y ξ a b ρ feePoint A
    met row start width upper x Z hit maps re im mask μ mprice o e k W fee cap P he target wave
    letter realPos imagPos hI cover raw L₀ smooth jet rate
  have sub : Z ⊆ Ω := singleton_subset_iff.mpr (inside hit)
  have estimate := cross site U named slot «D» dbl N d Ω Q Z op openQ sub center ξ a b ρ feePoint
    maps re im mask mprice (width.trans upper) hI cover he target wave letter realPos imagPos
  intro t s live miss diff price
  have h := paid site U named slot «D» dbl N d w Ω Q buffer op openQ inside cvx center y ξ a b ρ feePoint A
    met row start width upper hit maps re im mask mprice he target wave letter realPos imagPos hI
    cover smooth jet s live miss
  have pos : 0 ≤ K₁*rate := by
    have hm := mprice.budget.2.1
    have hc := re.budget.2.1
    dsimp [rate,raw]
    positivity
  have cost (u : S) : K₁*‖u‖*((d:ℝ)*rate) ≤ K₁*rate*‖u‖*(d:ℝ) :=
    le_of_eq (by ring)
  exact ⟨axial_after_linear op center y (inside hit) start upper j ξ t W.forcing.1 P s pos jet
      (fun u ↦ (estimate u).1.increase (cost u)) h.1,
    axial_after_linear op center y (inside hit) start upper j ξ t W.forcing.2 P s pos jet
      (fun u ↦ (estimate u).2.increase (cost u)) h.2⟩
#print axioms primary_axial_contact
end CriticalEmbedding.Convergence.FreshRegister
end
