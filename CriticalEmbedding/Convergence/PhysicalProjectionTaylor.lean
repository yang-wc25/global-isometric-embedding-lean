import CriticalEmbedding.Convergence.PhysicalForcingSourceJets

/-! Centering the actual moving kernel projection at the native
observation radius removes the order-zero operator cost. -/
noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators InnerProductSpace ContDiff Topology Classical

namespace CriticalEmbedding.Convergence.FreshRegister
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing CriticalEmbedding.Phase1

variable {n N : ℕ}
set_option quotPrecheck false
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- Width reduction and centering extracted from a single ordinary
operator price. Convexity is required only on the buffer, not on the
sample set and not on the original chart. -/
theorem centered_shift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω K Z : Set X} {d b : Pos} {A R : ℝ} {c : X} {P : X → V}
    (op : IsOpen Ω) (inside : K ⊆ Ω) (cvx : Convex ℝ K) (hz : Z ⊆ K)
    (center : c ∈ K) (width : (d:ℝ) ≤ b) («near» : ∀ z ∈ Z, ‖z-c‖ ≤ R*(d:ℝ))
    (operator : ForcingJet (N+1) b Ω K P A) :
    ForcingJet N d Ω Z (P - fun _ ↦ P c) (max 1 R*((d:ℝ)/b)*A) := by
  let t := (d:ℝ)/b
  have hA := operator.budget.2.1
  have ht : 0 ≤ t := div_nonneg d.property.le b.property.le
  have fit : t ≤ 1 := (div_le_one b.property).mpr width
  have cut : 1 ≤ max 1 R := le_max_left _ _
  have reg := operator.smooth.sub (contDiffOn_const (c:=P c))
  refine ⟨reg,reg.of_le (by simp),mul_nonneg (mul_nonneg (zero_le_one.trans cut) ht) hA,?_⟩
  intro k hk z hz'
  cases k with
  | zero =>
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Pi.sub_apply]
    have deriv (x) (hx : x ∈ K) : DifferentiableAt ℝ P x :=
      (operator.smooth.contDiffAt (op.mem_nhds (inside hx))).differentiableAt (by simp)
    have bd (x) (hx : x ∈ K) : ‖fderiv ℝ P x‖ ≤ A/(b:ℝ) := by
      apply (le_div_iff₀ b.property).mpr
      rw [mul_comm]
      simpa only [pow_one,norm_iteratedFDeriv_one] using operator.budget.2.2 1 (by omega) x hx
    refine (cvx.norm_image_sub_le_of_norm_fderiv_le deriv bd center (hz hz')).trans ?_
    exact (mul_le_mul_of_nonneg_left ((«near» z hz').trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 R) d.property.le))
      (div_nonneg hA b.property.le)).trans_eq (by ring)
  | succ k =>
    have atZ := (operator.smooth.contDiffAt (op.mem_nhds (inside (hz hz')))).of_le
      (by simp : ((k+1:ℕ) : ℕ∞ω) ≤ ∞)
    rw [iteratedFDeriv_sub_apply (f:=P) (g:=fun _ : X ↦ P c) atZ contDiffAt_const,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (P c),Pi.zero_apply,sub_zero]
    have budget := operator.budget.2.2 (k+1) (by omega) z (hz hz')
    have identity : (d:ℝ)^(k+1) = t^(k+1)*(b:ℝ)^(k+1) := by
      rw [←mul_pow,show t*(b:ℝ) = d from div_mul_cancel₀ _ b.property.ne']
    rw [identity,mul_assoc]
    have smaller : t^(k+1) ≤ max 1 R*t := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right ((pow_le_one₀ ht fit).trans cut) ht
    exact (mul_le_mul_of_nonneg_left budget (pow_nonneg ht _)).trans
      (mul_le_mul_of_nonneg_right smaller hA)


/-- Leave the entire first variation to the Hermite principal term.
The remaining jet is quadratic, at price d²/b, not d/b.  Only a price
for the derivative of P is required, not one for P itself. -/
theorem first_contact {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω K Z : Set X} {d b : Pos} {A R : ℝ} {c : X} {P : X → V}
    (op : IsOpen Ω) (inside : K ⊆ Ω) (cvx : Convex ℝ K) (hz : Z ⊆ K)
    (center : c ∈ K) (width : (d:ℝ) ≤ b) («near» : ∀ z ∈ Z, ‖z-c‖ ≤ R*(d:ℝ))
    (sm : ContDiffOn ℝ ∞ P Ω) (derivative : ForcingJet (N+1) b Ω K (fderiv ℝ P) A) :
    ForcingJet N d Ω Z (fun z ↦ P z - P c - fderiv ℝ P c (z-c))
      ((max 1 R)^2*((d:ℝ)^2/(b:ℝ))*A) := by
  let r := max 1 R
  let H := fun z ↦ P z - P c - fderiv ℝ P c (z-c)
  let u := r*((d:ℝ)/b)*A
  have unit : 1 ≤ r := le_max_left _ _
  have rr : 0 ≤ r := zero_le_one.trans unit
  have sd : ContDiffOn ℝ ∞ H Ω :=
    (sm.sub contDiffOn_const).sub
      ((fderiv ℝ P c).contDiff.comp_contDiffOn (contDiffOn_id.sub contDiffOn_const))
  have dc : H c = 0 := by simp [H]
  have differential (z : X) (hz' : z ∈ Ω) :
      HasFDerivAt H (fderiv ℝ P z - fderiv ℝ P c) z := by
    have p := ((sm.contDiffAt (op.mem_nhds hz')).differentiableAt (by simp)).hasFDerivAt
    have lin : HasFDerivAt (fun y ↦ fderiv ℝ P c (y-c)) (fderiv ℝ P c) z := by
      have t : HasFDerivAt (fun y ↦ fderiv ℝ P c (y-c))
          ((fderiv ℝ P c).comp (ContinuousLinearMap.id ℝ X)) z :=
        (fderiv ℝ P c).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
      simpa only [ContinuousLinearMap.comp_id] using t
    exact (p.sub_const (P c)).sub lin
  let T := K ∩ Metric.closedBall c (r*(d:ℝ))
  have convexT : Convex ℝ T := cvx.inter (convex_closedBall _ _)
  have centerT : c ∈ T := ⟨center,Metric.mem_closedBall_self (mul_nonneg rr d.property.le)⟩
  have small (z) (h : z ∈ Z) : ‖z-c‖ ≤ r*(d:ℝ) :=
    («near» z h).trans (mul_le_mul_of_nonneg_right (le_max_right 1 R) d.property.le)
  have inT : Z ⊆ T := fun z h ↦ ⟨hz h,Metric.mem_closedBall.mpr <| by rw [dist_eq_norm]; exact small z h⟩
  have slope : ForcingJet N d Ω T (fderiv ℝ H) u := by
    have rid : max 1 r = r := max_eq_right unit
    have nearT (z) (h : z ∈ T) : ‖z-c‖ ≤ r*(d:ℝ) := by
      simpa only [dist_eq_norm] using Metric.mem_closedBall.mp h.2
    have lower := centered_shift (Z:=T) (R:=r) op inside cvx inter_subset_left center width nearT derivative
    rw [rid] at lower
    refine ForcingJet.congr op (inter_subset_left.trans inside)
      lower (fun z h ↦ (differential z h).fderiv)
  have pay : 0 ≤ u := slope.budget.2.1
  have cost : u*(r*(d:ℝ)) = (max 1 R)^2*((d:ℝ)^2/(b:ℝ))*A := by
    unfold u r; ring
  rw [←cost]
  refine ⟨sd,sd.of_le (by simp),mul_nonneg pay (mul_nonneg rr d.property.le),?_⟩
  intro k hk z hx
  cases k with
  | zero =>
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero]
    have diff (x) (h : x ∈ T) := (differential x (inside h.1)).differentiableAt
    have bound (x) (h : x ∈ T) : ‖fderiv ℝ H x‖ ≤ u := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using slope.budget.2.2 0 (Nat.zero_le _) x h
    have atZ := convexT.norm_image_sub_le_of_norm_fderiv_le diff bound centerT (inT hx)
    rw [dc,sub_zero] at atZ
    exact atZ.trans (mul_le_mul_of_nonneg_left (small z hx) pay)
  | succ k =>
    have cell := slope.budget.2.2 k (by omega) z (inT hx)
    rw [norm_iteratedFDeriv_fderiv] at cell
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left cell d.property.le).trans
      (by rw [mul_comm _ u]; exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left d.property.le unit) pay)

set_option Elab.async false

/-- On the actual kernel stress only the first variation of the moving
projection is reserved. This price includes all derivatives of the
residual against the original, unfrozen, source. -/
theorem projected_residual
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {q : ℕ} {Ω K Z : Set X} {d b : Pos} {A R L : ℝ} {c : X}
    (met : S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] E q)
    (op : IsOpen Ω) (inside : K ⊆ Ω) (cvx : Convex ℝ K) (hz : Z ⊆ K)
    (center : c ∈ K) (width : (d:ℝ) ≤ b) («near» : ∀ z ∈ Z, ‖z-c‖ ≤ R*(d:ℝ))
    (H : X → StrongDual ℝ S) (ambient : ForcingJet N d Ω Z H L)
    (s : S) (live : s ∈ (row c).ker) :
    let P : X → S →L[ℝ] S := (metricKernelProjection met) ∘ row
    let f := fun y ↦ H y (P y s) - H y s - H y (fderiv ℝ P c (y-c) s)
    let amount := (max 1 R)^2*((d:ℝ)^2/(b:ℝ))*A
    ContDiffOn ℝ ∞ P Ω → ForcingJet (N+1) b Ω K (fderiv ℝ P) A →
    ForcingJet N d Ω Z f ((2:ℝ)^N*L*(‖s‖*amount)) := by
  intro P f amount smooth jet
  have sub := hz.trans inside
  have delta := first_contact op inside cvx hz center width «near» smooth jet
  let ev : (S →L[ℝ] S) →L[ℝ] S := ContinuousLinearMap.apply ℝ S s
  have small : ‖ev‖ ≤ ‖s‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    (fun T ↦ (T.le_opNorm s).trans_eq (mul_comm _ _))
  have shift := (ForcingJet.linear op sub ev delta).increase
    (mul_le_mul_of_nonneg_right small delta.budget.2.1)
  have plane : P c s = s := metricKernelProjection_of_mem met (row c) s live
  let read := ContinuousLinearMap.id ℝ (StrongDual ℝ S)
  have cost := ForcingJet.bilinear op sub read ContinuousLinearMap.norm_id_le ambient shift
  refine ForcingJet.congr op sub cost ?_
  intro y _
  change H y (P y s) - H y s - H y (fderiv ℝ P c (y-c) s) =
    H y (P y s - P c s - fderiv ℝ P c (y-c) s)
  rw [plane, map_sub (H y), map_sub (H y)]

/-- The two physical quadratures use exactly the same frame, centre and
prepaid projection jet. No positivity of the source price is needed. -/
theorem half_projected_residual
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {q : ℕ} {Ω K Z : Set X} {d b : Pos} {A R L : ℝ} {c : X}
    (met : S ≃L[ℝ] StrongDual ℝ S) (row : X → S →L[ℝ] E q)
    (op : IsOpen Ω) (inside : K ⊆ Ω) (cvx : Convex ℝ K) (hz : Z ⊆ K)
    (center : c ∈ K) (width : (d:ℝ) ≤ b) («near» : ∀ z ∈ Z, ‖z-c‖ ≤ R*(d:ℝ))
    (T : (X → StrongDual ℝ S) × (X → StrongDual ℝ S))
    {body : Set X} (ambient : IntegerReturnInput Ω Z body d N L T) (nonneg : 0 ≤ L)
    (s : S) (live : s ∈ (row c).ker) :
    let P : X → S →L[ℝ] S := (metricKernelProjection met) ∘ row
    let remainder := fun (H : X → StrongDual ℝ S) (y : X) ↦
      H y (P y s)/2 - H y s/2 - H y (fderiv ℝ P c (y-c) s)/2
    let price := (2:ℝ)^N*L*(‖s‖*((max 1 R)^2*((d:ℝ)^2/(b:ℝ))*A))/2
    ContDiffOn ℝ ∞ P Ω → ForcingJet (N+1) b Ω K (fderiv ℝ P) A →
    ForcingJet N d Ω Z (remainder T.1) price ∧ ForcingJet N d Ω Z (remainder T.2) price := by
  intro P remainder price smooth jet
  have sub := hz.trans inside
  have charge (G : X → StrongDual ℝ S) (gm : ContDiffOn ℝ ∞ G Ω)
      (bp : ∀ p ≤ N, ∀ x ∈ Z, (d:ℝ)^p*‖iteratedFDeriv ℝ p G x‖ ≤ L) :
      ForcingJet N d Ω Z (remainder G) price := by
    have full : ForcingJet N d Ω Z G L := ⟨gm,gm.of_le (by simp),nonneg,bp⟩
    have left := projected_residual met row op inside cvx hz center width «near» G full s live smooth jet
    refine (ForcingJet.congr (g:=remainder G) op sub (ForcingJet.scale op sub (1/2:ℝ) left) ?_).increase ?_
    · intro y _
      change G y (P y s)/2 - G y s/2 - G y (fderiv ℝ P c (y-c) s)/2 =
        (1/2:ℝ)*(G y (P y s) - G y s - G y (fderiv ℝ P c (y-c) s))
      ring
    · apply le_of_eq
      rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
      unfold price; ring
  exact ⟨charge T.1 ambient.1 (fun p hp x hx ↦ (ambient.2.2.2 p hp x hx).1),
    charge T.2 ambient.2.1 (fun p hp x hx ↦ (ambient.2.2.2 p hp x hx).2)⟩

#print axioms centered_shift
#print axioms first_contact
#print axioms projected_residual
#print axioms half_projected_residual
end CriticalEmbedding.Convergence.FreshRegister
end
