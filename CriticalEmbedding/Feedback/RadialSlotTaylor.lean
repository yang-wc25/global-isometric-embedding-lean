import CriticalEmbedding.Convergence.PhysicalPrimaryTransportBridge

/-! A finite real expansion of the actual Gaussian position, including
the first variation of the signed carrier sum and both derivatives of
the room mask. All estimates use the same frozen center and width. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.PrimaryGaussianTransport Convergence
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {n : ℕ} {M L : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M]
  [Fintype L]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {w : ℝ // 0 < w}
local notation "Site" => MixedPhysicalSite (ℕ ⊕ ℕ) L n M

/-- At the true source center the normalized moment of the carrier
cancels the spatial growth of the Taylor remainder. The order of the
single column derivative is independent of the observed derivative. -/
theorem radial_carried_remainder
    {J Q : ℕ} (grade : J ≤ Q) {z x : X} {O : Set X} (op : IsOpen O) (hit : x ∈ O)
    (track : ∀ t ∈ Icc (0:ℝ) 1, z+t • (x-z) ∈ O) {d v : Pos} (fit : (v:ℝ) ≤ d)
    {b : ℝ} (positive : 0 < b) (f : X → Y) (wave : X → ℝ)
    (A C : ℝ≥0) (smooth : ContDiffOn ℝ ∞ f O)
    (last : ∀ t ∈ Icc (0:ℝ) 1,
      ‖iteratedFDeriv ℝ (Q+1) f (z+t • (x-z))‖ ≤ (C:ℝ)/b^(Q+1))
    (moment : ForcingJet J v O {x} wave
      ((A:ℝ)*(d:ℝ)^2/(1+‖primaryOffset z d x‖)^(Q+1))) :
    ForcingJet J v O {x} (fun y => wave y • (f y - frechetTaylor f Q z (y-z)))
      ((2:ℝ)^J*(A:ℝ)*(C:ℝ)*((d:ℝ)^2*((d:ℝ)/b)^(Q+1))) := by
  let offset := primaryOffset z d x
  let W := 1+‖offset‖
  let price := (C:ℝ)/b^(Q+1)
  let error := fun y => f y - frechetTaylor f Q z (y-z)
  have one : 1 ≤ W := le_add_of_nonneg_right (norm_nonneg _)
  have pos : 0 < W := zero_lt_one.trans_le one
  have travel : (d:ℝ) • offset = x-z := by
    simp [offset,primaryOffset,smul_smul,d.property.ne']
  have fee : 0 ≤ price := div_nonneg C.property (pow_nonneg positive.le _)
  have polynomial : ContDiff ℝ ∞ (frechetTaylor f Q z) := by
    unfold frechetTaylor
    apply ContDiff.sum
    intro k _
    exact ((iteratedFDeriv ℝ k f z).contDiff.comp (contDiff_pi.mpr (fun _ ↦ contDiff_id))).const_smul _
  have regular : ContDiffOn ℝ ∞ error O :=
    smooth.sub (polynomial.comp (contDiff_id.sub contDiff_const)).contDiffOn
  have shifted : error = fun u ↦ (fun y ↦ f (z+y)-frechetTaylor f Q z y) (-z+u) := by
    funext u
    change f u - frechetTaylor f Q z (u-z) = f (z+(-z+u)) - frechetTaylor f Q z (-z+u)
    rw [show z+(-z+u)=u by abel,show -z+u=u-z by abel]
  have jet : ForcingJet J v O {x} error (price*(d:ℝ)^(Q+1)*W^(Q+1)) := by
    have hd := d.property.le
    refine ⟨regular,regular.of_le (by simp),by positivity,?_⟩
    intro k hk y hy
    rw [mem_singleton_iff.mp hy]
    rw [shifted,iteratedFDeriv_comp_add_left (𝕜:=ℝ)
      (f:=fun y : X ↦ f (z+y)-frechetTaylor f Q z y) k (-z) x,
      show -z+x=x-z by abel,← travel]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ v.property.le fit k)
      (norm_nonneg _)).trans ?_
    have paid := primaryTaylor_scaled_coefficient op smooth Q k (hk.trans grade)
      z offset d price hd
      (fun t ht => by rw [travel]; exact track t ht)
      (fun t ht => by rw [travel]; exact last t ht)
    refine paid.trans ((div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (Q-k))).trans ?_)
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (norm_nonneg offset) (show ‖offset‖ ≤ W from le_add_of_nonneg_left zero_le_one) _).trans
        (pow_le_pow_right₀ one (by omega))) (by positivity)
  have combined := ForcingJet.product op (singleton_subset_iff.mpr hit) moment jet
  apply combined.increase
  change (2:ℝ)^J*((A:ℝ)*(d:ℝ)^2/W^(Q+1))*(price*(d:ℝ)^(Q+1)*W^(Q+1)) ≤ _
  apply le_of_eq
  dsimp only [price]
  rw [div_pow]
  field_simp [positive.ne',pos.ne'] <;> ring

#print axioms radial_carried_remainder

/-- The frozen position and the untruncated position have identical
carriers. Each arbitrary sign stays inside its carrier, including
when two real components represent the same frequency. -/
theorem radial_signed_slot_taylor
    {site : Site} (B : FixedGaussianMaterial site) {J Q : ℕ} (grade : J ≤ Q)
    {x : X} {O : Set X} (op : IsOpen O) (hit : x ∈ O)
    (track : ∀ t ∈ Icc (0:ℝ) 1, B.center+t • (x-B.center) ∈ O)
    {v : Pos} (fit : (v:ℝ) ≤ B.width) {b : ℝ} (positive : 0 < b)
    {count : ℕ} (f : Fin count → X → Y) (wave : Fin count → X → ℝ)
    (A C : Fin count → ℝ≥0)
    (installed : EqOn B.spatialSite.localReal
      (fun y => ∑ i, wave i y • frechetTaylor (f i) Q B.center (y-B.center)) O)
    (smooth : ∀ i, ContDiffOn ℝ ∞ (f i) O)
    (last : ∀ i, ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedFDeriv ℝ (Q+1) (f i)
      (B.center+t • (x-B.center))‖ ≤ (C i:ℝ)/b^(Q+1))
    (moment : ∀ i, ForcingJet J v O {x} (wave i)
      ((A i:ℝ)*(B.width:ℝ)^2/(1+‖primaryOffset B.center B.width x‖)^(Q+1))) :
    let outer := fun y => ∑ i, wave i y • f i y
    let fee := ∑ i, (2:ℝ)^J*(A i:ℝ)*(C i:ℝ)
    0 ≤ fee ∧ ForcingJet J v O {x} (B.spatialSite.localReal-outer)
      (fee*((B.width:ℝ)^2*((B.width:ℝ)/b)^(Q+1))) := by
  intro outer fee
  have nn : 0 ≤ fee := by
    unfold fee
    exact Finset.sum_nonneg (fun i _ => by positivity)
  refine ⟨nn,?_⟩
  let Δ := fun i y => wave i y • (f i y - frechetTaylor (f i) Q B.center (y-B.center))
  let power := (B.width:ℝ)^2*((B.width:ℝ)/b)^(Q+1)
  have sub : ({x} : Set X) ⊆ O := singleton_subset_iff.mpr hit
  have all := ForcingJet.sum op sub Finset.univ Δ
    (fun i => (2:ℝ)^J*(A i:ℝ)*(C i:ℝ)*power)
    (fun i _ => radial_carried_remainder grade op hit track fit positive
      (f i) (wave i) (A i) (C i) (smooth i) (last i) (moment i))
  unfold fee
  rw [Finset.sum_mul]
  apply ForcingJet.congr op sub (ForcingJet.neg op sub all)
  intro y hy
  rw [Pi.sub_apply,installed hy,Pi.neg_apply]
  simp only [Δ,outer,smul_sub,Finset.sum_sub_distrib,neg_sub]

#print axioms radial_signed_slot_taylor

/-- The drift of the carrier already belongs to its column before
the two first variations are paired. Both cutoff derivatives act on
the unaltered position, with their respective directions. -/
def radialSlotStrain (G f : X → Y) (χ : X → ℝ) (drift : X → X → Y)
    (μ : ℝ) (u v y : X) : ℝ :=
  let slope := fun w => fderiv ℝ f y w + drift y w
  μ⁻¹ * (χ y * (inner ℝ (fderiv ℝ G y u) (slope v) + inner ℝ (slope u) (fderiv ℝ G y v)) +
    fderiv ℝ χ y u * inner ℝ (f y) (fderiv ℝ G y v) +
    fderiv ℝ χ y v * inner ℝ (f y) (fderiv ℝ G y u))

/-- A regrouping of the differentiated waves as a finite sum of
carriers. It uses no division by a cutoff or by a nodal value. The
identity is required only after applying the actual vector columns. -/
theorem radial_signed_slot_identity
    {count : ℕ} {G : X → Y} {y : X} (reg : DifferentiableAt ℝ G y)
    (f : Fin count → X → Y) (wave : Fin count → X → ℝ) (χ : X → ℝ)
    (drift : Fin count → X → X → Y)
    (df : ∀ i, DifferentiableAt ℝ (f i) y) (dw : ∀ i, DifferentiableAt ℝ (wave i) y)
    (reading : ∀ w : X, ∑ i, fderiv ℝ (wave i) y w • f i y = ∑ i, wave i y • drift i y w)
    (μ : ℝ) (u v : X) :
    let outer := fun z => ∑ i, wave i z • f i z
    μ⁻¹ * (χ y * incrementsCoordinateMetricVariation G outer y u v +
      fderiv ℝ χ y u * inner ℝ (primaryLowered G outer y) v +
      fderiv ℝ χ y v * inner ℝ (primaryLowered G outer y) u) =
      ∑ i, wave i y * radialSlotStrain G (f i) χ (drift i) μ u v y := by
  intro outer
  have derivative := HasFDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (dw i).hasFDerivAt.smul (df i).hasFDerivAt)
  have along (w : X) : fderiv ℝ outer y w =
      ∑ i, wave i y • (fderiv ℝ (f i) y w + drift i y w) := by
    rw [show fderiv ℝ outer y = _ from derivative.fderiv]
    simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
      smul_add,Finset.sum_add_distrib]
    rw [reading w] <;> abel
  have read (w : X) : inner ℝ (primaryLowered G outer y) w =
      inner ℝ (outer y) (fderiv ℝ G y w) :=
    (fderiv ℝ G y).adjoint_inner_left w (outer y)
  have metric := (increments_inducedMetric_hasDerivAt G outer y u v reg derivative.differentiableAt).deriv
  change incrementsCoordinateMetricVariation G outer y u v = _ at metric
  rw [metric,along u,along v,read u,read v]
  simp only [outer,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [radialSlotStrain]
  ring

/-- Pay the untruncated strain in the actual width. The factor d²
comes from the carrier. The normalized column bound is for the signed
sum including the carrier drift, so cancellation is permitted. -/
theorem radial_signed_slot_strain
    {count m Q : ℕ} {O : Set X} {x : X} (op : IsOpen O) (hit : x ∈ O)
    (z : X) (d δ : Pos) (G : X → Y) (reg : DifferentiableOn ℝ G O)
    (f : Fin count → X → Y) (wave : Fin count → X → ℝ) (χ : X → ℝ)
    (drift : Fin count → X → X → Y) (A K : Fin count → ℝ≥0)
    (df : ∀ i, ContDiffOn ℝ ∞ (f i) O)
    (moment : ∀ i, ForcingJet (m+1) δ O {x} (wave i)
      ((A i:ℝ)*(d:ℝ)^2/(1+‖primaryOffset z d x‖)^(Q+1)))
    (reading : ∀ y ∈ O, ∀ w : X, ∑ i, fderiv ℝ (wave i) y w • f i y =
      ∑ i, wave i y • drift i y w)
    (μ gain : ℝ) (u v : X)
    (jets : ∀ i, ForcingJet m δ O {x} (radialSlotStrain G (f i) χ (drift i) μ u v)
      (gain*((K i:ℝ)*‖u‖*‖v‖))) :
    let outer := fun y => ∑ i, wave i y • f i y
    let price := ∑ i, (2:ℝ)^m*(A i:ℝ)*(K i:ℝ)
    ForcingJet m δ O {x} (fun y ↦ μ⁻¹ * (χ y * incrementsCoordinateMetricVariation G outer y u v +
      fderiv ℝ χ y u * inner ℝ (primaryLowered G outer y) v +
      fderiv ℝ χ y v * inner ℝ (primaryLowered G outer y) u))
      ((d:ℝ)^2*gain*(price*‖u‖*‖v‖)) := by
  intro outer price
  let cost := fun i => (2:ℝ)^m*(A i:ℝ)*(K i:ℝ)
  let row := fun i y => wave i y * radialSlotStrain G (f i) χ (drift i) μ u v y
  let scale := (d:ℝ)^2*gain*‖u‖*‖v‖
  have sub : ({x} : Set X) ⊆ O := singleton_subset_iff.mpr hit
  have term (i : Fin count) : ForcingJet m δ O {x} (row i) (cost i*scale) := by
    have lower : 1 ≤ (1+‖primaryOffset z d x‖)^(Q+1) :=
      one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    have paid := (moment i).increase (div_le_self (by positivity) lower)
    have retained : ForcingJet m δ O {x} (wave i) ((A i:ℝ)*(d:ℝ)^2) :=
      ⟨paid.smooth,paid.smooth.of_le (by simp),paid.budget.2.1,
       fun k hk => paid.budget.2.2 k (by omega)⟩
    apply (ForcingJet.product op sub retained (jets i)).increase
    apply le_of_eq
    dsimp only [cost,scale]
    ring
  have total := ForcingJet.sum op sub Finset.univ row (fun i => cost i*scale) (fun i _ => term i)
  have budget : (∑ i, cost i*scale) = (d:ℝ)^2*gain*(price*‖u‖*‖v‖) := by
    rw [← Finset.sum_mul]
    change price*scale = _
    unfold scale
    ring
  rw [budget] at total
  apply ForcingJet.congr op sub total
  intro y hy
  exact radial_signed_slot_identity (reg.differentiableAt (op.mem_nhds hy))
    f wave χ drift
    (fun i => ((df i).contDiffAt (op.mem_nhds hy)).differentiableAt (by simp))
    (fun i => ((moment i).smooth.contDiffAt (op.mem_nhds hy)).differentiableAt (by simp))
    (reading y hy) μ u v

#print axioms radialSlotStrain
#print axioms radial_signed_slot_identity
#print axioms radial_signed_slot_strain

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
