import CriticalEmbedding.Convergence.PhysicalSignedCharge
import CriticalEmbedding.Foundations.Phase1.CoordinatePencil

/-! Missing-row projection of an actual complete Gram stress. -/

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
set_option backward.isDefEq.respectTransparency false


open scoped TensorProduct
open CriticalEmbedding.Phase1

section Missing
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

def shear (ξ : StrongDual ℝ X) (t : X) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - ξ.smulRight t

theorem shear_tangent (ξ : StrongDual ℝ X) (t : X) (one : ξ t = 1) (u : X) :
    ξ (shear ξ t u) = 0 := by simp [shear,one]

theorem stress_products_ext (j : S ≃ₗ[ℝ] SymmetricSquare X) (P Q : StrongDual ℝ S)
    (read : ∀ a b, P (j.symm (symmetricSquareProduct X a b)) = Q (j.symm (symmetricSquareProduct X a b))) :
    P = Q := by
  let LP := P.toLinearMap.comp j.symm.toLinearMap
  let LQ := Q.toLinearMap.comp j.symm.toLinearMap
  have lifted : LP.comp (symmetricSquareQuotient X) = LQ.comp (symmetricSquareQuotient X) := by
    apply TensorProduct.ext'
    intro a b
    exact read a b
  have same : LP = LQ := by
    apply LinearMap.ext
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ t => exact congrArg (fun v : X ⊗[ℝ] X →ₗ[ℝ] ℝ ↦ v t) lifted
  ext s
  have h := DFunLike.congr_fun same (j s)
  change P (j.symm (j s)) = Q (j.symm (j s)) at h
  simpa only [j.symm_apply_apply] using h

/-- An exact quotient identity for any two-slot form, symmetric or not.
It does not require an inverse of the coordinate pencil. -/
theorem shear_identity (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (t : X)
    (G : X →L[ℝ] X →L[ℝ] ℝ) :
    let P := shear ξ t
    integerFeedbackStressRead j G =
      integerFeedbackStressRead j (G.bilinearComp P P) +
        mixedStressCovector j ξ (G t + G.flip t - G t t • ξ) := by
  intro P
  apply stress_products_ext j
  intro u v
  have cross (β : StrongDual ℝ X) :
      mixedStressCovector j ξ β (j.symm (symmetricSquareProduct X u v)) =
        (ξ u * β v + ξ v * β u)/2 := by
    rw [mixedStressCovector_apply,j.apply_symm_apply,
      contractionKernelCovectorEval_apply,contractionKernelQuotientMap_product]
    simp only [map_add,map_smul,smul_eq_mul]
    ring!
  rw [ContinuousLinearMap.add_apply,integerFeedbackStressRead_product,
    integerFeedbackStressRead_product,cross]
  simp only [P,shear,ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.flip_apply,map_sub,map_smul,map_add,smul_eq_mul]
  ring

/-- Any actual missing test sees just the transverse part, even on a
singular branch and even for a sum of arbitrarily many competing waves. -/
theorem shear_missing (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X) (t : X)
    (G : X →L[ℝ] X →L[ℝ] ℝ) (s : S)
    (miss : s ∈ (coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)).flip.ker) :
    let P := shear ξ t
    integerFeedbackStressRead j G s = integerFeedbackStressRead j (G.bilinearComp P P) s := by
  intro P
  have nil : ∀ a, mixedStressCovector j ξ a s = 0 := by
    intro a
    have z : (coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)).flip s = 0 := miss
    exact DFunLike.congr_fun z a
  rw [shear_identity j ξ t G,ContinuousLinearMap.add_apply,nil,add_zero]

/-- Equality on the transverse subspace suffices, simultaneously for
real and imaginary parts of the complete square pressure. -/
theorem squareStress_missing (j : S ≃ₗ[ℝ] SymmetricSquare X) (ξ : StrongDual ℝ X)
    (t : X) (one : ξ t = 1) (A B : (X →L[ℝ] Y) × (X →L[ℝ] Y))
    (same : ∀ u, ξ u = 0 → (A.1 u,A.2 u) = (B.1 u,B.2 u))
    (s : S) (miss : s ∈ (coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)).flip.ker) :
    squareStress j A s = squareStress j B s := by
  let P := shear ξ t
  have eq (u) : (A.1 (P u),A.2 (P u)) = (B.1 (P u),B.2 (P u)) :=
    same _ (shear_tangent ξ t one u)
  have e₁ (u) := congrArg Prod.fst (eq u)
  have e₂ (u) := congrArg Prod.snd (eq u)
  dsimp only at e₁ e₂
  let g := fun (a b : X →L[ℝ] Y) ↦ (innerSL ℝ (E := Y)).bilinearComp a b
  have eR : (g A.1 A.1 - g A.2 A.2).bilinearComp P P =
      (g B.1 B.1 - g B.2 B.2).bilinearComp P P := by
    ext u v
    simp only [g,ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.sub_apply,e₁,e₂]
  have eI : (g A.2 A.1 + g A.1 A.2).bilinearComp P P =
      (g B.2 B.1 + g B.1 B.2).bilinearComp P P := by
    ext u v
    simp only [g,ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.add_apply,e₁,e₂]
  have re := (shear_missing j ξ t (g A.1 A.1 - g A.2 A.2) s miss).trans
    ((congrArg (fun p ↦ integerFeedbackStressRead j p s) eR).trans
      (shear_missing j ξ t (g B.1 B.1 - g B.2 B.2) s miss).symm)
  have im := (shear_missing j ξ t (g A.2 A.1 + g A.1 A.2) s miss).trans
    ((congrArg (fun p ↦ integerFeedbackStressRead j p s) eI).trans
      (shear_missing j ξ t (g B.2 B.1 + g B.1 B.2) s miss).symm)
  dsimp only [squareStress,g] at re im ⊢
  rw [re,im]

end Missing

#print axioms shear_missing
#print axioms squareStress_missing

section Eliminate

open CriticalEmbedding.Phase1
variable {S F : Type*} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In particular, the missing component of the *actual two owner rows*
does not see even the first carrier cross-term.  No singular inverse and
no representation by transverse elementary tests are assumed. -/
theorem primary_missing (j : S ≃ₗ[ℝ] SymmetricSquare X) (site : Site) (U : Weight)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count)
    («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (mask : X → ℝ) (inside : tsupport mask ⊆ (site.chart «D».source).target)
    (z : X) (w : ℝ) (hw : 0 < w) (t : X) (s : S)
    (P Q : X → Y) (hp : DifferentiableAt ℝ P z) (hq : DifferentiableAt ℝ Q z) :
    let o := «D».source
    let e := site.chart o
    let k : Key := .inl slot.val
    let tab := WeightCarrierTable.integer U.weight U.label (site.phase o) (site.wavelength o)
    let ξ := forcingWordFrequency «D».label (site.phase o) (site.wavelength o) w z
    let W := «D».withFoldedSource j site U U U 0 mask
    e ∈ maximalAtlas IM ∞ M → z ∈ e.target → w ≤ site.wavelength o k →
    ContDiffAt ℝ ∞ (site.phase o k) z →
    (∀ c : Fin (criticalDim n),
      (fun y ↦ (U.weight.realField slot (e.symm y) c:ℂ)+Complex.I*(U.weight.imagField slot (e.symm y) c:ℂ))
        =ᶠ[𝓝 z] fun y ↦ tab.phase slot y*integerComplexEnvelope P Q c y) →
    ξ t = 1 → s ∈ (coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)).flip.ker →
    ((W.forcing.1 z s:ℂ)+Complex.I*(W.forcing.2 z s:ℂ))/2 =
      (mask z:ℂ)*squareStress j (fderiv ℝ P z,-fderiv ℝ Q z) s/2 := by
  intro o e k tab ξ W he target fast reg placed one miss
  let m : FRow := Finsupp.single k 1
  let A := fullIntegerVelocityOperators tab e z (some slot)
  have same : tab.phase slot = materialIntegerPhase m (site.phase o) (site.wavelength o) := by
    change materialIntegerPhase (U.label slot) _ _ = _
    rw [named] <;> rfl
  have onlyKey (l : Key) (hl : l ∈ m.support) : l = k := by simpa [m] using hl
  have tangent (u : X) (hu : ξ u = 0) : (A.1 u,A.2 u) = (fderiv ℝ P z u,(-fderiv ℝ Q z) u) := by
    refine (fullIntegerVelocityOperators_apply tab e z u (some slot)).trans ?_
    exact FreshTransverse.velocity_germ tab e he slot m (site.phase o) (site.wavelength o) w hw same
      (fun l hl ↦ by rw [onlyKey l hl]; exact fast) z target (fun l hl ↦ by rw [onlyKey l hl]; exact reg)
      P Q hp hq placed u (FreshTransverse.signed_kernel k «D».label (Or.inl dbl)
        (site.phase o) (site.wavelength o) w z u hu)
  apply (primary_half_pulled j site U named slot «D» dbl mask inside z s).trans
  change (mask z:ℂ)*squareStress j A s/2 = _
  rw [squareStress_missing j ξ t one A (fderiv ℝ P z,-fderiv ℝ Q z) tangent s miss]

end Eliminate

#print axioms primary_missing

section Transverse

open CriticalEmbedding.Phase1
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- Every stress has a finite budget fixed before selecting a single
field, common width, amplitude, observation patch or derivative order. -/
private theorem paid_basis (j : S ≃ₗ[ℝ] SymmetricSquare X) (s : S) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {N : ℕ} {d : Pos} {Ω Z : Set X} {cap : ℝ}, IsOpen Ω → Z ⊆ Ω →
    ∀ (P : X →L[ℝ] X) (G : X → X →L[ℝ] X →L[ℝ] ℝ),
    (∀ u v : X, ForcingJet N d Ω Z (fun y ↦ integerFeedbackStressRead j (G y)
      (j.symm (symmetricSquareProduct X (P u) (P v)))) (cap*‖u‖*‖v‖)) →
    ForcingJet N d Ω Z (fun y ↦ integerFeedbackStressRead j ((G y).bilinearComp P P) s) (K*cap) := by
  let Paid := fun (r : S) (K : ℝ) ↦ ∀ {N : ℕ} {d : Pos} {Ω Z : Set X} {cap : ℝ}, IsOpen Ω → Z ⊆ Ω →
    ∀ (P : X →L[ℝ] X) (G : X → X →L[ℝ] X →L[ℝ] ℝ),
    (∀ u v : X, ForcingJet N d Ω Z (fun y ↦ integerFeedbackStressRead j (G y)
      (j.symm (symmetricSquareProduct X (P u) (P v)))) (cap*‖u‖*‖v‖)) →
    ForcingJet N d Ω Z (fun y ↦ integerFeedbackStressRead j ((G y).bilinearComp P P) r) (K*cap)
  let tag := fun r ↦ ∃ K : ℝ, 0 ≤ K ∧ Paid r K
  have zero : tag 0 := by
    refine ⟨0,le_rfl,?_⟩
    intro N d Ω Z cap op inside P G costs
    simp only [map_zero,zero_mul]
    exact ForcingJet.zero
  have add (s r : S) (hs : tag s) (hr : tag r) : tag (s+r) := by
    obtain ⟨a,pa,ca⟩ := hs
    obtain ⟨b,pb,cb⟩ := hr
    refine ⟨a+b,add_nonneg pa pb,?_⟩
    intro N d Ω Z cap op inside P G costs
    simp only [map_add,add_mul]
    exact ForcingJet.add op inside (ca op inside P G costs) (cb op inside P G costs)
  have pure (u v : X) : tag (j.symm (symmetricSquareProduct X u v)) := by
    refine ⟨‖u‖*‖v‖,by positivity,?_⟩
    intro N d Ω Z cap op inside P G costs
    rw [show ‖u‖*‖v‖*cap = cap*‖u‖*‖v‖ by ring]
    refine ForcingJet.congr op inside (costs u v) ?_
    intro y _
    dsimp only
    rw [integerFeedbackStressRead_product,integerFeedbackStressRead_product] <;> rfl
  have tensors (x : X ⊗[ℝ] X) : tag (j.symm (symmetricSquareQuotient X x)) := by
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]; exact zero
    | tmul u v => exact pure u v
    | add x y hx hy => rw [map_add,map_add]; exact add _ _ hx hy
  have allTests (x : SymmetricSquare X) : tag (j.symm x) := by
    induction x using Submodule.Quotient.induction_on with
    | _ t => exact tensors t
  have h := allTests (j s)
  rw [j.symm_apply_apply] at h
  exact h

/-- Choose a contractive shear uniformly even at the zero frequency:
in that case the whole space is already transverse. -/
theorem contractive_shear (ξ : StrongDual ℝ X) :
    ∃ t : X, ∀ v : X, ξ (shear ξ t v) = 0 ∧ ‖shear ξ t v‖ ≤ ‖v‖ := by
  let u := (InnerProductSpace.toDual ℝ X).symm ξ
  have dual (v : X) : inner ℝ u v = ξ v := by
    exact InnerProductSpace.toDual_symm_apply
  by_cases zero : u = 0
  · refine ⟨0,?_⟩
    intro v
    have h : ξ v = 0 := by rw [← dual,zero,inner_zero_left]
    simp [shear,h]
  let c := (‖u‖^2)⁻¹
  let t := c • u
  have unit : ξ t = 1 := by
    rw [←dual]
    change inner ℝ u (c • u) = 1
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr zero))
  refine ⟨t,?_⟩
  intro v
  have vanish := shear_tangent ξ t unit v
  refine ⟨vanish,?_⟩
  let p := shear ξ t v
  let q := ξ v • t
  have split₀ : q + p = v := by
    change q + (v - q) = v
    abel
  have perp : inner ℝ q p = 0 := by
    change inner ℝ (ξ v • (c • u)) p = 0
    rw [real_inner_smul_left,real_inner_smul_left,dual,show ξ p = 0 from vanish]
    ring
  have rev : inner ℝ p q = 0 := by rw [real_inner_comm]; exact perp
  have orth : ‖v‖^2 = ‖q‖^2 + ‖p‖^2 := by
    rw [← real_inner_self_eq_norm_sq,← split₀,inner_add_left,inner_add_right,
      inner_add_right,perp,rev,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    ring
  change ‖p‖ ≤ ‖v‖
  nlinarith [norm_nonneg v,sq_nonneg ‖q‖]


/-- A single price chosen from the stress identification alone works
simultaneously for every missing row, even if the row is not decomposable
and even if its defining symbol is singular. -/
theorem all_missing_price (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {N : ℕ} {d : Pos} {Ω Z : Set X} {cap : ℝ}, IsOpen Ω → Z ⊆ Ω → 0 ≤ cap →
    ∀ (ξ : StrongDual ℝ X) (F : X → StrongDual ℝ S),
    (∀ u v : X, ξ u = 0 → ξ v = 0 →
      ForcingJet N d Ω Z (fun y ↦ F y
        (j.symm (symmetricSquareProduct X u v))) (cap*‖u‖*‖v‖)) →
    ∀ s ∈ (coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)).flip.ker,
    ForcingJet N d Ω Z (fun y ↦ F y s)
      (K*‖s‖*cap) := by
  let b := Module.finBasis ℝ S
  let h := fun i ↦ (b.coord i).toContinuousLinearMap
  choose p hp fee using fun i ↦ paid_basis j (b i)
  let K := ∑ i, ‖h i‖*p i
  refine ⟨K,Finset.sum_nonneg (fun i _ ↦ mul_nonneg (norm_nonneg _) (hp i)),?_⟩
  intro N d Ω Z cap op inside pos ξ F prices s miss
  obtain ⟨t,pr⟩ := contractive_shear ξ
  let G := fun y ↦ (TensorProduct.curry
    (((F y).toLinearMap.comp j.symm.toLinearMap).comp (symmetricSquareQuotient X))).toContinuousBilinearMap
  have same (y) : integerFeedbackStressRead j (G y) = F y := by
    apply stress_products_ext j
    intro u v
    rw [integerFeedbackStressRead_product]
    change (F y (j.symm (symmetricSquareProduct X u v)) + F y (j.symm (symmetricSquareProduct X v u)))/2 = _
    rw [symmetricSquareProduct_comm X v u]
    ring
  let P := shear ξ t
  let C := cap
  have cpos : 0 ≤ C := pos
  have costs (u v : X) : ForcingJet N d Ω Z (fun y ↦ integerFeedbackStressRead j (G y)
      (j.symm (symmetricSquareProduct X (P u) (P v)))) (C*‖u‖*‖v‖) := by
    simp only [same]
    apply (prices (P u) (P v) (pr u).1 (pr v).1).increase
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pr u).2 pos) (pr v).2
      (norm_nonneg _) (mul_nonneg pos (norm_nonneg _))
  let B := fun y ↦ integerFeedbackStressRead j ((G y).bilinearComp P P)
  have rate (i) : ForcingJet N d Ω Z (fun y ↦ h i s • B y (b i))
      (‖h i‖*p i*‖s‖*C) := by
    apply (ForcingJet.scale op inside (h i s) (fee i op inside P G costs)).increase
    have bound := (h i).le_opNorm s
    rw [Real.norm_eq_abs] at bound
    exact (mul_le_mul_of_nonneg_right bound (mul_nonneg (hp i) cpos)).trans_eq (by ring)
  have paid := ForcingJet.sum op inside Finset.univ (fun i y ↦ h i s • B y (b i))
    (fun i ↦ ‖h i‖*p i*‖s‖*C) (fun i _ ↦ rate i)
  have total : ∑ i, ‖h i‖*p i*‖s‖*C = K*‖s‖*C := by simp only [K,Finset.sum_mul]
  rw [total] at paid
  refine ForcingJet.congr op inside paid ?_
  intro y _
  change F y s = _
  rw [←same y,shear_missing j ξ t (G y) s miss]
  change B y s = ∑ i, b.repr s i • B y (b i)
  conv_lhs => rw [← b.sum_repr s]
  rw [map_sum]
  simp only [map_smul] <;> rfl

end Transverse

#print axioms all_missing_price

local notation "UnitWidth" => (⟨1,one_pos⟩ : Pos)
open CriticalEmbedding.Phase1

/-- One constant depending only on the fixed symmetric tensor convention
pays *all* missing directions of all actual sampled carriers, without
choosing a basis of the missing space or assuming constant multiplicity.
The d² gain is retained for non-decomposable stress rows. -/
theorem primary_all_missing {S F : Type*} {q : ℕ}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (site : Site) (U : Weight)
    (named : ∀ i, U.label i = Finsupp.single (.inl i.val) 1) (slot : Fin U.weight.count)
    («D» : MixedIntegerWord Key L S F n q)
    (dbl : «D».label = Finsupp.single (.inl slot.val) 2)
    (N : ℕ) (d : Pos) (Ω Q Z : Set X)
    (op : IsOpen Ω) (openQ : IsOpen Q) (inside : Z ⊆ Ω)
    (center : X) (ξ : StrongDual ℝ X) (a b : X → Y) (ρ C : ℝ)
    (maps : MapsTo (GaussianPrimary.offset center d) Ω Q)
    (re : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • a y) C)
    (im : ForcingJet (N+1) UnitWidth Q (GaussianPrimary.offset center d '' Z)
      (fun y ↦ GaussianPrimary.envelope y • b y) C)
    (mask : X → ℝ) {μ : ℝ} (mprice : ForcingJet N d Ω Z mask μ),
    let o := «D».source
    let e := site.chart o
    let k : Key := .inl slot.val
    let W := «D».withFoldedSource j site U U U 0 mask
    let fee := (2:ℝ)^N*((d:ℝ)*(|ρ| *C))
    let cap := (2:ℝ)^N*μ*((2:ℝ)^N*fee*fee)/2
    e ∈ maximalAtlas IM ∞ M → Ω ⊆ e.target →
    site.wavelength o k = (d:ℝ)^2 →
    EqOn (site.phase o k) (GaussianPrimary.phase ξ center) Ω →
    EqOn (U.weight.realField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.realPosition ξ a b center d) Ω →
    EqOn (U.weight.imagField slot ∘ (e.symm : X → M)) (ρ • GaussianPrimary.imagPosition ξ a b center d) Ω →
    ∀ s ∈ (coordinatePencilOperator j ξ (ContinuousLinearMap.id ℝ S)).flip.ker,
    ForcingJet N d Ω Z (fun y ↦ W.forcing.1 y s/2) (K*‖s‖*cap) ∧
      ForcingJet N d Ω Z (fun y ↦ W.forcing.2 y s/2) (K*‖s‖*cap) := by
  obtain ⟨K,hK,paid⟩ := all_missing_price j
  refine ⟨K,hK,?_⟩
  intro site U named slot «D» dbl N d Ω Q Z op openQ inside center ξ a b ρ C maps
    re im mask μ mprice o e k W fee cap he target wave letter realPos imagPos s miss
  let R := fun y ↦ (1/2:ℝ) • W.forcing.1 y
  let I₀ := fun y ↦ (1/2:ℝ) • W.forcing.2 y
  have p : 0 ≤ cap := by
    have m := mprice.budget.2.1
    dsimp [cap]
    rw [mul_assoc ((2:ℝ)^N) fee fee,←pow_two]
    positivity
  have calc₀ (u v) (hu : ξ u = 0) (hv : ξ v = 0) :=
    primary_transverse_price j site U named slot «D» dbl N d Ω Q Z op openQ inside center ξ a b ρ C
      maps re im mask mprice (fun _ ↦ u) (fun _ ↦ v) (fun _ _ ↦ hu) (fun _ _ ↦ hv)
      (ForcingJet.const u) (ForcingJet.const v) he target wave letter realPos imagPos
  have prod (u v : X) :
      cap*‖u‖*‖v‖ = (2:ℝ)^N*μ*((2:ℝ)^N*(fee*‖u‖)*(fee*‖v‖))/2 := by
    dsimp [cap]; ring
  have left (y s') : R y s' = W.forcing.1 y s'/2 := by
    simp only [R,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  have right (y s') : I₀ y s' = W.forcing.2 y s'/2 := by
    simp only [I₀,ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  constructor
  · refine ForcingJet.congr op inside (paid op inside p ξ R ?_ s miss) (fun y _ ↦ (left y s).symm)
    intro u v hu hv
    rw [prod]
    simp only [left]
    exact (calc₀ u v hu hv).1
  · refine ForcingJet.congr op inside (paid op inside p ξ I₀ ?_ s miss) (fun y _ ↦ (right y s).symm)
    intro u v hu hv
    rw [prod]
    simp only [right]
    exact (calc₀ u v hu hv).2

#print axioms primary_all_missing

end CriticalEmbedding.Convergence.FreshRegister
end
