import CriticalEmbedding.Convergence.PhysicalReachedOffsetAndMovement
import CriticalEmbedding.Convergence.PhysicalReachedCenteredJet

/-! The moving physical symbols need to be controlled on the actual
convex paid buffer only. In particular, no global extension of the
material row or its varying-metric projection is involved. -/
noncomputable section

open Set Function
open scoped ContDiff Classical Topology
namespace CriticalEmbedding.Convergence.ReachedNormal
open CriticalEmbedding.NewBatch08 Correction.Phase1 ReachedTaylor
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n N : ℕ}
local notation "X" => E n
local notation "Pos" => {t : ℝ // 0<t}

theorem centered_paid_profile {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f:SchwartzMap X V) (d:Pos) (Ω:Set X) (c z:X) (N k l:ℕ) (grade:N≤l) (moment:2≤k) :
    let W := 1+‖(d:ℝ)⁻¹ • (z-c)‖
    ForcingJet N d Ω {z} (centeredProfile d c f) (schwartzPacketPrice k l f/W^2) := by
  intro W
  have w1:1≤W:=le_add_of_nonneg_right (norm_nonneg _)
  have w0:0<W:=zero_lt_one.trans_le w1
  have reg:ContDiff ℝ ∞ (centeredProfile d c f) :=
    f.smooth'.comp ((contDiff_id.sub contDiff_const).const_smul (d:ℝ)⁻¹)
  refine ⟨reg.contDiffOn,reg.contDiffOn.of_le (by simp),div_nonneg
    (mul_nonneg (by positivity) (apply_nonneg _ _)) (sq_nonneg W),?_⟩
  intro j hj x hx
  have eq:x=z:=Set.mem_singleton_iff.mp hx
  subst x
  apply (le_div_iff₀ (pow_pos w0 2)).mpr
  rw [mul_comm,centeredProfile_weighted_jet_eq d.property]
  exact SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(k,l)) moment (hj.trans grade) f _

theorem centered_paid_direction (f:SchwartzMap X ℂ) (d:Pos) (Ω:Set X) (c z v:X)
    (N:ℕ) (unit:‖v‖≤1) :
    let W := 1+‖(d:ℝ)⁻¹ • (z-c)‖
    ForcingJet N d Ω {z} (fun x ↦ fderiv ℝ (f:X→ℂ) ((d:ℝ)⁻¹ • (x-c)) v)
      (schwartzPacketPrice (N+2) (N+1) f/W^2) := by
  intro W
  have w0:0<W:=zero_lt_one.trans_le (le_add_of_nonneg_right (norm_nonneg _))
  let h := fun y:X ↦ fderiv ℝ (f:X→ℂ) y v
  have smooth:ContDiff ℝ ∞ h := (f.smooth'.fderiv_right (by simp)).clm_apply contDiff_const
  have reg:ContDiff ℝ ∞ (fun x ↦ h ((d:ℝ)⁻¹ • (x-c))) :=
    smooth.comp ((contDiff_id.sub contDiff_const).const_smul (d:ℝ)⁻¹)
  refine ⟨reg.contDiffOn,reg.contDiffOn.of_le (by simp),div_nonneg
    (mul_nonneg (by positivity) (apply_nonneg _ _)) (sq_nonneg W),?_⟩
  intro j hj x hx
  have eq:x=z:=Set.mem_singleton_iff.mp hx
  subst x
  apply (le_div_iff₀ (pow_pos w0 2)).mpr
  have scaled := weighted_physical_increment_jet (O:=Set.univ) isOpen_univ j
    (smooth.of_le (by simp)).contDiffOn c (d:ℝ) (d:ℝ)⁻¹ 1 d.property.ne' z (Set.mem_univ _)
  have cost : (d:ℝ)^j*‖iteratedFDeriv ℝ j (fun x ↦ h ((d:ℝ)⁻¹ • (x-c))) z‖ =
      ‖iteratedFDeriv ℝ j h ((d:ℝ)⁻¹ • (z-c))‖ := by
    simpa only [abs_of_pos d.property,mul_one,mul_inv_cancel₀ d.property.ne',
      one_smul,abs_one,one_pow,one_mul] using scaled
  change (d:ℝ)^j*‖iteratedFDeriv ℝ j (fun x ↦ h ((d:ℝ)⁻¹ • (x-c))) z‖*W^2 ≤ _
  rw [cost,mul_comm]
  have slope : ContDiff ℝ ∞ (fderiv ℝ (f:X→ℂ)) :=
    f.smooth'.fderiv_right (by simp)
  have pay := norm_iteratedFDeriv_clm_apply_const (𝕜:=ℝ) (c:=v) (n:=j)
    (x:=((d:ℝ)⁻¹ • (z-c))) slope.contDiffAt (by simp)
  rw [norm_iteratedFDeriv_fderiv] at pay
  exact (mul_le_mul_of_nonneg_left (pay.trans (mul_le_of_le_one_left (norm_nonneg _) unit))
    (sq_nonneg W)).trans (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜:=ℝ) (m:=(N+2,N+1))
      (show 2≤N+2 by omega) (show j+1≤N+1 by omega) f _)

theorem charged_complex_product {Ω Z:Set X} {d:Pos} {a b:X→ℂ} {A B:ℝ}
    (op:IsOpen Ω) (inside:Z⊆Ω)
    (ha:ForcingJet N d Ω Z a A) (hb:ForcingJet N d Ω Z b B) :
    ForcingJet N d Ω Z (fun x ↦ a x*b x) ((2:ℝ)^N*A*B) := by
  exact ForcingJet.bilinear op inside (ContinuousLinearMap.mul ℝ ℂ)
    (ContinuousLinearMap.opNorm_mul_le ℝ ℂ) ha hb

/-- Uniform prefix common to both signed slots. -/
def offsetLocalPrice (n N:ℕ) (m:ℝ) :=
  (2:ℝ)^N*((2:ℝ)^N*‖Complex.I*(m:ℂ)‖+(n:ℝ)+1)

def localOffset (d m:ℝ) (c:X) (A:X→ℂ)
    (dir:Fin n→X→ℂ) (Γ:X→ℂ) (f:SchwartzMap X ℂ) (x:X) : ℂ :=
  let y:=d⁻¹ • (x-c)
  (d:ℂ)*(Complex.I*(m:ℂ)*((d⁻¹)^2 • (A x-A c-fderiv ℝ A c (x-c)))*f y+
    (∑ i, (d⁻¹ • (dir i x-dir i c))*fderiv ℝ (f:X→ℂ) y (EuclideanSpace.single i (1:ℝ))) +
    Γ x*f y)

/-- At arbitrary chart cost R, the same radius d pays both the primary
transport error and every transverse derivative of the signed term. -/
theorem local_offset_jet {Ω K:Set X} {b d:Pos} {R:ℝ} {c:X}
    (op:IsOpen Ω) (inside:K⊆Ω) (cvx:Convex ℝ K) (center:c∈K) (width:(d:ℝ)≤b)
    (m:ℝ) (A:X→ℂ) (dir:Fin n→X→ℂ) (Γ:X→ℂ)
    (sa:ContDiffOn ℝ ∞ A Ω) (a:ForcingJet (N+1) b Ω K (fderiv ℝ A) R)
    (u:∀i,ForcingJet (N+1) b Ω K (dir i) R)
    (v:ForcingJet N b Ω K Γ (R/(b:ℝ))) (f:SchwartzMap X ℂ) :
    ForcingJet N d Ω K (localOffset d m c A dir Γ f)
      (((d:ℝ)/b)*offsetLocalPrice n N m*R*schwartzPacketPrice (N+2) (N+1) f) := by
  have hd:=d.property
  have hb:=b.property
  have hR:=a.budget.2.1
  let P:=schwartzPacketPrice (N+2) (N+1) f
  let cost := ((d:ℝ)/b)*offsetLocalPrice n N m*R*P
  have onPoint (z:X) (hz:z∈K): ForcingJet N d Ω {z} (localOffset d m c A dir Γ f) cost := by
    let W := 1+‖(d:ℝ)⁻¹ • (z-c)‖
    let C := R/(b:ℝ)*W^2
    let t := (2:ℝ)^N
    have hW:1≤W:=le_add_of_nonneg_right (norm_nonneg _)
    have wp:0<W:=zero_lt_one.trans_le hW
    have ww:W≤W^2:=by rw [sq];exact le_mul_of_one_le_left wp.le hW
    have w₂:=hW.trans ww
    have sub : ({z}:Set X) ⊆ K := singleton_subset_iff.mpr hz
    have sub' := sub.trans inside
    have rad (z':X) (belong:z'∈({z}:Set X)):‖z'-c‖ ≤ W*(d:ℝ):=by
      have eq:z'=z:=Set.mem_singleton_iff.mp belong
      subst z'
      dsimp only [W]
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hd,add_mul,one_mul,
        mul_right_comm,inv_mul_cancel₀ hd.ne',one_mul]
      exact le_add_of_nonneg_left hd.le
    let diff₂ := fun x ↦ ((d:ℝ)⁻¹)^2 • (A x-A c-fderiv ℝ A c (x-c))
    let diff₁ := fun i x ↦ (d:ℝ)⁻¹ • (dir i x-dir i c)
    have second : ForcingJet N d Ω {z} diff₂ C := by
      have tag := first_contact op inside cvx sub center width rad sa a
      have scale:=ForcingJet.scale op sub' (((d:ℝ)⁻¹)^2) tag
      rw [max_eq_right hW,abs_of_nonneg (sq_nonneg _)] at scale
      exact scale.increase (le_of_eq (by unfold C;field_simp <;> ring))
    have first (i:Fin n) : ForcingJet N d Ω {z} (diff₁ i) C := by
      have tag:=centered_shift op inside cvx sub center width rad (u i)
      have scale:=ForcingJet.scale op sub' (d:ℝ)⁻¹ tag
      rw [max_eq_right hW,abs_of_pos (inv_pos.mpr hd)] at scale
      exact scale.increase (calc
        _ = R/(b:ℝ)*W := by field_simp <;> ring
        _ ≤ _:=mul_le_mul_of_nonneg_left ww (div_nonneg hR hb.le))
    have lower:ForcingJet N d Ω {z} Γ C:=by
      have base : ForcingJet N d Ω {z} Γ (R/(b:ℝ)) :=
        ⟨v.smooth,v.budget.1,v.budget.2.1,fun k hk x hx ↦
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le width k) (norm_nonneg _)).trans
           (v.budget.2.2 k hk x (sub hx))⟩
      exact base.increase (le_mul_of_one_le_right v.budget.2.1 w₂)
    have scalar := centered_paid_profile f d Ω c z N (N+2) (N+1) (by omega) (by omega)
    have principal := charged_complex_product op sub'
      (charged_complex_product op sub' (ForcingJet.const (Complex.I*(m:ℂ))) second) scalar
    let term (i:Fin n) (x:X) := diff₁ i x*
       fderiv ℝ (f:X→ℂ) ((d:ℝ)⁻¹ • (x-c)) (EuclideanSpace.single i (1:ℝ))
    have directions := ForcingJet.sum op sub' Finset.univ term (fun _ ↦ t*C*(P/W^2))
      (N:=N) (ell:=d) (fun i _ ↦ charged_complex_product op sub' (first i)
        (centered_paid_direction f d Ω c z _ N (by simp)))
    have bottom:=charged_complex_product op sub' lower scalar
    have all := ForcingJet.scale op sub' (d:ℝ)
      (ForcingJet.add op sub' (ForcingJet.add op sub' principal directions) bottom)
    have close : |(d:ℝ)| * (t*(t*‖Complex.I*(m:ℂ)‖*C)*(P/W^2) +
        (∑ _ : Fin n,t*C*(P/W^2)) + t*C*(P/W^2)) = cost := by
      rw [abs_of_pos hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      dsimp only [cost,C,t,offsetLocalPrice]
      field_simp <;> ring
    refine ForcingJet.congr op sub' (all.increase close.le) ?_
    intro x _
    simp only [localOffset,Pi.smul_apply,Pi.add_apply,Complex.real_smul,
       centeredProfile,term,diff₁,diff₂]
  have witness:=onPoint c center
  exact ⟨witness.smooth,witness.budget.1,witness.budget.2.1,fun k hk z hz ↦
    (onPoint z hz).budget.2.2 k hk z (mem_singleton z)⟩

#print axioms centered_paid_profile
#print axioms centered_paid_direction
#print axioms local_offset_jet
end CriticalEmbedding.Convergence.ReachedNormal
end
