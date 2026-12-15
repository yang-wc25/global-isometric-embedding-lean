import CriticalEmbedding.Convergence.PhysicalReachedSignedCut

/-! Separate the true first derivative of the moving material section.
The linear drift remains on the same signed test, unabsorbed. -/
noncomputable section
namespace CriticalEmbedding.Convergence.ReachedNormal
open Set Function GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open scoped Classical ContDiff Topology
open CriticalEmbedding.NewBatch08 CriticalEmbedding.Phase1 Correction.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
open CriticalEmbedding.Coefficients.Continuation
open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
open ReachedTaylor Endpoint Endpoint.PrimaryGaussianTransport Smoothing Installation
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance 2450] triplePriceNorm
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {n N : ℕ}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "Pos" => {t : ℝ // 0<t}
variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]


theorem material_increment {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω K:Set X} {b d:Pos} {c z:X} {P:X→V} {A:ℝ}
    (op:IsOpen Ω) (inside:K⊆Ω) (cvx:Convex ℝ K) (center:c∈K) (point:z∈K)
    (width:(d:ℝ)≤b) (smooth:ContDiffOn ℝ ∞ P Ω)
    (paid:ForcingJet N b Ω K (fderiv ℝ P) A) :
    let W:=1+‖(d:ℝ)⁻¹ • (z-c)‖
    ForcingJet N d Ω {z} (P - fun _ ↦ P c) (W^2*((d:ℝ)*A)) := by
  intro W
  have one:1≤W:=le_add_of_nonneg_right (norm_nonneg _)
  have wp:0<W:=zero_lt_one.trans_le one
  have nn:=paid.budget.2.1
  have hd:=d.property
  have regular:=smooth.sub (contDiffOn_const (c:=P c))
  refine ⟨regular,regular.of_le (by simp),by positivity,?_⟩
  intro k hk x hx
  have eq:x=z:=Set.mem_singleton_iff.mp hx
  subst x
  cases k with
  | zero =>
    rw [pow_zero,one_mul,norm_iteratedFDeriv_zero,Pi.sub_apply]
    have deriv (x:X) (hx:x∈K): DifferentiableAt ℝ P x :=
      (smooth.contDiffAt (op.mem_nhds (inside hx))).differentiableAt (by simp)
    have bound (x:X) (hx:x∈K):‖fderiv ℝ P x‖ ≤ A := by
      simpa only [pow_zero,one_mul,norm_iteratedFDeriv_zero] using paid.budget.2.2 0 (Nat.zero_le _) x hx
    have rad: ‖z-c‖≤W*(d:ℝ) := by
      dsimp only [W]
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hd,add_mul,one_mul,
        mul_right_comm,inv_mul_cancel₀ hd.ne',one_mul]
      exact le_add_of_nonneg_left hd.le
    refine (cvx.norm_image_sub_le_of_norm_fderiv_le deriv bound center point).trans ?_
    calc
      _ ≤ A*(W^2*(d:ℝ)) := mul_le_mul_of_nonneg_left (rad.trans
        (mul_le_mul_of_nonneg_right (by rw [sq];exact le_mul_of_one_le_left wp.le one) hd.le)) nn
      _ = _ := by ring
  | succ k =>
    have atZ := (smooth.contDiffAt (op.mem_nhds (inside point))).of_le
      (by simp : ((k+1:ℕ) : ℕ∞ω) ≤ ∞)
    rw [iteratedFDeriv_sub_apply (f:=P) (g:=fun _ : X ↦ P c) atZ contDiffAt_const,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k) (P c),Pi.zero_apply,sub_zero]
    have p:=paid.budget.2.2 k (by omega) z point
    rw [norm_iteratedFDeriv_fderiv] at p
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hd.le width k) (norm_nonneg _)).trans p) hd.le).trans
      (le_mul_of_one_le_left (mul_nonneg hd.le nn) (one_le_pow₀ one))

def signedDrift (j:S≃ₗ[ℝ]SymmetricSquare X) (c:X) (d:ℝ) (ξ:StrongDual ℝ X)
    (h:SchwartzMap X (StrongDual ℝ X)) (shift:X→S→L[ℝ]S) (q:S) (χ:X→ℝ) (x:X) : ℂ :=
  (χ x:ℂ)*(Complex.I*2)*(mixedStressCovector j ξ (h (d⁻¹ • (x-c))) (shift x q) : ℂ)

def driftFee (j:S≃ₗ[ℝ]SymmetricSquare X) (N:ℕ) (V A C:ℝ) :=
  let t:=(2:ℝ)^N
  t*(t*(‖Complex.ofRealCLM‖*C)*‖Complex.I*2‖)*
    (‖Complex.ofRealCLM‖*(t*(t*(‖chargeTensor j‖*V))*A))

private theorem drift_jet {Ω K:Set X} {b d:Pos} {C V D₀:ℝ}
    (j:S≃ₗ[ℝ]SymmetricSquare X) (c:X) (ξ:StrongDual ℝ X) (q:S)
    (op:IsOpen Ω) (inside:K⊆Ω) (width:(d:ℝ)≤b) (center:c∈K)
    {χ:X→ℝ} (gate:ForcingJet N b Ω K χ C) (freq:‖ξ‖≤V)
    (h:SchwartzMap X (StrongDual ℝ X)) (shift:X→S→L[ℝ]S)
    (scale:∀z∈K,let W:=1+‖(d:ℝ)⁻¹ • (z-c)‖
      ForcingJet N d Ω {z} shift (W^2*D₀)) :
    ForcingJet N d Ω K (signedDrift j c d ξ h shift q χ)
      (driftFee j N V D₀ C*‖q‖*schwartzPacketPrice (N+2) (N+2) h) := by
  let value:=driftFee j N V D₀ C*‖q‖*schwartzPacketPrice (N+2) (N+2) h
  have cut:=charged_complex_product op inside
    (ForcingJet.linear op inside Complex.ofRealCLM (smaller_width_order width le_rfl gate))
    (ForcingJet.const (Complex.I*2))
  have pointwise (z:X) (hz:z∈K):ForcingJet N d Ω {z} (signedDrift j c d ξ h shift q χ) value := by
    have sub : ({z}:Set X)⊆K:=singleton_subset_iff.mpr hz
    have buffer:=sub.trans inside
    have profile:=centered_paid_profile h d Ω c z N (N+2) (N+2) (by omega) (by omega)
    have test:=fixed_evaluation op buffer (scale z hz) q
    have product:=charged_mixed j op buffer ((ForcingJet.const ξ).increase freq) profile test
    let k:=fun x↦(↑(χ x):ℂ)*(Complex.I*2)
    have restrict : ForcingJet N d Ω {z} k ((2:ℝ)^N*(‖Complex.ofRealCLM‖*C)*‖Complex.I*2‖) :=
      ⟨cut.smooth,cut.budget.1,cut.budget.2.1,fun i hi x hx ↦ cut.budget.2.2 i hi x (sub hx)⟩
    have final:=charged_complex_product op buffer restrict (ForcingJet.linear op buffer Complex.ofRealCLM product)
    have nz : 0<1+‖(d:ℝ)⁻¹ • (z-c)‖:=by positivity
    exact final.increase (le_of_eq (by dsimp only [value,driftFee]; field_simp <;> ring))
  have atC := pointwise c center
  exact ⟨atC.smooth,atC.budget.1,atC.budget.2.1,fun k hk z hz ↦
    (pointwise z hz).budget.2.2 k hk z (mem_singleton z)⟩

theorem paid_signed_drift {Ω K:Set X} {b d:Pos} {A C V:ℝ}
    (j:S≃ₗ[ℝ]SymmetricSquare X) (c:X) (ξ:StrongDual ℝ X) (q:S)
    (op:IsOpen Ω) (inside:K⊆Ω) (width:(d:ℝ)≤b) (center:c∈K) (cvx:Convex ℝ K)
    {χ:X→ℝ} (gate:ForcingJet N b Ω K χ C) (freq:‖ξ‖≤V)
    (h:SchwartzMap X (StrongDual ℝ X)) (P:X→S→L[ℝ]S)
    (sm:ContDiffOn ℝ ∞ P Ω) (deriv:ForcingJet (N+1) b Ω K (fderiv ℝ P) A) :
    let first:=fun x ↦ fderiv ℝ P c (x-c)
    let shift:=P-(fun _ ↦ P c)
    let bill:=driftFee j N V A C*‖q‖*schwartzPacketPrice (N+2) (N+2) h
    ForcingJet N d Ω K (signedDrift j c d ξ h shift q χ) ((d:ℝ)*bill) ∧
    ForcingJet N d Ω K (signedDrift j c d ξ h shift q χ - signedDrift j c d ξ h first q χ)
      (((d:ℝ)^2/b)*bill) := by
  intro first shift bill
  constructor
  · have raw:=drift_jet (D₀:=(d:ℝ)*A) j c ξ q op inside width center gate freq h shift
      (fun z hz ↦ material_increment op inside cvx center hz width sm
        (smaller_width_order le_rfl (Nat.le_succ N) deriv))
    exact raw.increase (le_of_eq (by dsimp only [bill,driftFee];ring))
  · have residual (z:X) (hz:z∈K) :
        let W:=1+‖(d:ℝ)⁻¹ • (z-c)‖
        ForcingJet N d Ω {z} (shift-first) (W^2*(((d:ℝ)^2/b)*A)) := by
      intro W
      have rad (z':X) (hz':z'∈({z}:Set X)): ‖z'-c‖≤W*(d:ℝ) := by
        have eq:z'=z:=Set.mem_singleton_iff.mp hz'
        subst z'
        dsimp only [W]
        rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos d.property,add_mul,one_mul,
          mul_right_comm,inv_mul_cancel₀ d.property.ne',one_mul]
        exact le_add_of_nonneg_left d.property.le
      have ret:=first_contact op inside cvx (singleton_subset_iff.mpr hz) center width rad sm deriv
      rw [max_eq_right (show 1≤W from le_add_of_nonneg_right (norm_nonneg _)),mul_assoc] at ret
      exact ret
    have raw:=drift_jet (D₀:=((d:ℝ)^2/b)*A) j c ξ q op inside width center gate freq h
      (shift-first) residual
    refine ForcingJet.congr op inside (raw.increase (le_of_eq (by dsimp only [bill,driftFee];ring))) ?_
    intro x _
    simp only [Pi.sub_apply,signedDrift,ContinuousLinearMap.sub_apply,map_sub,
      Complex.ofReal_sub,mul_sub]

#print axioms paid_signed_drift
end CriticalEmbedding.Convergence.ReachedNormal
end
