import CriticalEmbedding.Feedback.FreshCenterDifference
import CriticalEmbedding.Feedback.FreshCenterOverlap

noncomputable section
open Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {n m : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "X₀" => CriticalEmbedding.E n
local notation "Jₜ" => (((ℝ × Z) × X₀) × X₀)
local notation "Pos₀" => {v : ℝ // 0 < v}

/-- Anisotropic zoom. Only the material and observer variables are
rescaled. The clock and Gaussian integration offset retain unit scale. -/
def freshCenterZoom (E : Jₜ → ℝ) (w : Pos₀) (x : X₀) (p : Z) (q : Jₜ) : ℝ :=
  E (((q.1.1.1,p + (w:ℝ) • q.1.1.2),x + (w:ℝ) • q.1.2),q.2)

/-- One common joint-jet bill buys the positive row and its difference.
There is no division by a physical aperture or by an angular separation. -/
theorem fresh_center_wire {w : Pos₀} {c A b d : ℝ}
    (cp : 0 < c) (an : 0 ≤ A) (wb : (w:ℝ) ≤ b) (dn : 0 ≤ d) (db : d ≤ b)
    (L : X₀ →L[ℝ] Z) (size : ‖L‖ ≤ 1) (E : Jₜ → ℝ)
    (O : Set X₀) (oo : IsOpen O) (Y : X₀) (z : Z)
    (regular : ∀ x ∈ O, ∀ h ∈ Icc (0:ℝ) 1, ∀ p : Z,
      ContDiffAt ℝ ∞ E (((h,p),x),Y))
    (quote : ∀ x ∈ O, ∀ p : Z, ∀ h ∈ Icc (0:ℝ) 1, ∀ v : Z, ∀ i ≤ m+1,
      ‖iteratedFDeriv ℝ i (freshCenterZoom E w x p) (((h,v),0),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2)) :
    let row := fun (h t : ℝ) (x : X₀) => E (((h,z+L x-L (t • Y)),x),Y)
    let P := row (d/b) d
    let ground := row 0 0
    let fee := (A*Real.exp (1+1/(2*c))) * Real.exp (-(c/2)*‖Y‖^2)
    ForcingJet m w O O P fee ∧ ForcingJet m w O O (P-ground) (fee*(d/(w:ℝ))) := by
  intro row P ground fee
  have wp := w.property
  have bp := wp.trans_le wb
  have hh : d/b ∈ Icc (0:ℝ) 1 := ⟨div_nonneg dn bp.le,(div_le_one bp).mpr db⟩
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have smooth (h t : ℝ) (ht : h ∈ Icc (0:ℝ) 1) : ContDiffOn ℝ ∞ (row h t) O := by
    intro x hx
    exact ((regular x hx h ht (z+L x-L (t • Y))).comp x
      (show ContDiffAt ℝ ∞ (fun u => (((h,z+L u-L (t • Y)),u),Y)) x by fun_prop)).contDiffWithinAt
  have ps : ContDiffOn ℝ ∞ P O := smooth _ _ hh
  have gs : ContDiffOn ℝ ∞ ground O := smooth _ _ h₀
  let R := d/(w:ℝ)
  have rn : 0 ≤ R := div_nonneg dn wp.le
  let bill := A*Real.exp (-c*‖Y‖^2)
  have bn : 0 ≤ bill := by unfold bill; positivity
  have absorb : bill*(1+‖Y‖) ≤ fee := by
    have bound : (1+‖Y‖)*Real.exp (-c*‖Y‖^2) ≤
        Real.exp (1+1/(2*c))*Real.exp (-(c/2)*‖Y‖^2) := by
      simpa only [pow_one,Nat.factorial_one,Nat.cast_one,one_mul] using
        (absorb_gaussian_power 1 cp ‖Y‖ (norm_nonneg _))
    unfold bill fee
    rw [mul_assoc,mul_comm (Real.exp _),mul_assoc]
    exact mul_le_mul_of_nonneg_left bound an
  have basic : bill ≤ fee :=
    (le_mul_of_one_le_right bn (le_add_of_nonneg_right (norm_nonneg Y))).trans absorb
  have nonneg := bn.trans basic
  have bound (x) (hx : x ∈ O) (k) (hk : k ≤ m) :
      (w:ℝ)^k * ‖iteratedFDeriv ℝ k P x‖ ≤ fee ∧
      (w:ℝ)^k * ‖iteratedFDeriv ℝ k (P-ground) x‖ ≤ fee*R := by
    let p := z + L x
    let H := freshCenterZoom E w x p
    let q : Jₜ := (((d/b,-L (R • Y)),0),Y)
    let q₀ : Jₜ := (((0,0),0),Y)
    let region : Set Jₜ := ((Icc (0:ℝ) 1 ×ˢ univ) ×ˢ {0}) ×ˢ {Y}
    have cv : Convex ℝ region :=
      (((convex_Icc _ _).prod convex_univ).prod (convex_singleton _)).prod (convex_singleton _)
    have hq : q ∈ region := ⟨⟨⟨hh,mem_univ _⟩,rfl⟩,rfl⟩
    have hq₀ : q₀ ∈ region := ⟨⟨⟨h₀,mem_univ _⟩,rfl⟩,rfl⟩
    have reg (v : Jₜ) (hv : v ∈ region) : ContDiffAt ℝ ∞ H v := by
      rcases v with ⟨⟨⟨h,t⟩,u⟩,a⟩
      obtain ⟨⟨⟨ht,_⟩,hu⟩,ha⟩ := hv
      change u = 0 at hu
      change a = Y at ha
      subst u a
      let g := fun s : Jₜ => (((s.1.1.1,p + (w:ℝ) • s.1.1.2),x + (w:ℝ) • s.1.2),s.2)
      let v : Jₜ := (((h,t),0),Y)
      have s : ContDiffAt ℝ ∞ E (g v) := by
        simp only [g,v,smul_zero,add_zero]
        exact regular x hx h ht _
      exact s.comp v (show ContDiffAt ℝ ∞ g v by unfold g; fun_prop)
    have aux (v : Jₜ) (hv : v ∈ region) :
        ‖fderiv ℝ (iteratedFDeriv ℝ k H) v‖ ≤ bill := by
      rw [norm_fderiv_iteratedFDeriv]
      rcases v with ⟨⟨⟨h,t⟩,u⟩,a⟩
      obtain ⟨⟨⟨ht,_⟩,hu⟩,ha⟩ := hv
      change u = 0 at hu
      change a = Y at ha
      subst u a
      exact quote x hx p h ht t (k+1) (Nat.succ_le_succ hk)
    have der (v : Jₜ) (hv : v ∈ region) : DifferentiableAt ℝ (iteratedFDeriv ℝ k H) v := by
      exact ((reg v hv).of_le (show ((k+1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast Nat.lt_succ_self k)
    have velocity : ‖q - q₀‖ ≤ (1+‖Y‖)*R := by
      have first : d/b ≤ R := div_le_div_of_nonneg_left dn wp wb
      have u : ‖L (R • Y)‖ ≤ ‖Y‖*R := by
        refine (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) size).trans_eq ?_)
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg rn,mul_comm]
      have delta : q - q₀ = (((d/b,-L (R • Y)),(0:X₀)),(0:X₀)) := by
        ext <;> simp [q,q₀]
      simp only [delta,Prod.norm_mk,norm_neg,norm_zero,
        Real.norm_eq_abs,abs_of_nonneg hh.1,max_le_iff]
      have y := norm_nonneg Y
      exact ⟨⟨⟨first.trans (le_mul_of_one_le_left rn (le_add_of_nonneg_right y)),
        u.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) rn)⟩,
        by positivity⟩,by positivity⟩
    have inc := cv.norm_image_sub_le_of_norm_fderiv_le der aux hq₀ hq
    have p₁ : iteratedFDeriv ℝ k (fun u : X₀ => P (x+(w:ℝ) • u)) 0 =
        (iteratedFDeriv ℝ k H q).compContinuousLinearMap (fun _ => freshCenterTangent L) := by
      have eq : (fun u : X₀ => P (x+(w:ℝ) • u)) =
          fun u => H (((d/b,-L (R • Y)+L u),(0:X₀)+u),Y) := by
        funext u
        have mul : (w:ℝ) * R = d := by unfold R; field_simp
        have vz : z + L (x + (w:ℝ) • u) - L (d • Y) =
            p + (w:ℝ) • (-L (R • Y) + L u) := by
          simp only [p, map_add, map_smul, smul_add, smul_neg, smul_smul,mul]
          abel
        simp only [P,row,H,freshCenterZoom,zero_add,vz]
      rw [eq]
      exact fresh_center_movie L H _ 0 Y (d/b) k (reg _ hq)
    have p₀ : iteratedFDeriv ℝ k (fun u : X₀ => ground (x+(w:ℝ) • u)) 0 =
        (iteratedFDeriv ℝ k H q₀).compContinuousLinearMap (fun _ => freshCenterTangent L) := by
      have eq : (fun u : X₀ => ground (x+(w:ℝ) • u)) =
          fun u => H ((((0:ℝ),(0:Z)+L u),(0:X₀)+u),Y) := by
        funext u
        simp [ground,row,p,H,freshCenterZoom,map_add,map_smul,add_assoc]
      rw [eq]
      exact fresh_center_movie L H 0 0 Y 0 k (reg _ hq₀)
    constructor
    · rw [← norm_material_dilated_jet P x w k,p₁]
      have fd := fresh_center_price L size k (iteratedFDeriv ℝ k H q) 0
      have az : (0:Jₜ [×k]→L[ℝ] ℝ).compContinuousLinearMap
          (fun _ => freshCenterTangent L) = 0 := by ext; simp
      rw [az,sub_zero,sub_zero] at fd
      exact fd.trans ((quote x hx p (d/b) hh (-L (R • Y)) k
        (hk.trans (Nat.le_succ m))).trans basic)
    · have smoothShift (f : X₀ → ℝ) (reg₀ : ContDiffAt ℝ ∞ f x) :
          ContDiffAt ℝ k (fun u => f (x+(w:ℝ) • u)) 0 := by
        let g := fun u:X₀ => x+(w:ℝ) • u
        have t : ContDiffAt ℝ ∞ f (g 0) := by simpa [g] using reg₀
        exact (t.comp (0:X₀) (show ContDiffAt ℝ ∞ g 0 by unfold g; fun_prop)).of_le (by simp)
      rw [← norm_material_dilated_jet (P-ground) x w k]
      change ‖iteratedFDeriv ℝ k ((fun u => P (x+(w:ℝ) • u)) -
        (fun u => ground (x+(w:ℝ) • u))) 0‖ ≤ _
      rw [iteratedFDeriv_sub_apply (smoothShift P (ps.contDiffAt (oo.mem_nhds hx)))
        (smoothShift ground (gs.contDiffAt (oo.mem_nhds hx))),p₁,p₀]
      · apply (fresh_center_price L size k _ _).trans
        apply inc.trans
        apply (mul_le_mul_of_nonneg_left velocity bn).trans
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right absorb rn
  exact ⟨⟨ps,ps.of_le (by simp),nonneg,fun k hk x hx => (bound x hx k hk).1⟩,
    ⟨ps.sub gs,(ps.sub gs).of_le (by simp),mul_nonneg nonneg rn,
      fun k hk x hx => (bound x hx k hk).2⟩⟩


variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [SecondCountableTopology Θ]

/-- A single physical response after angular and spatial integration.
Both Picard inequalities use exactly the same zoomed Gaussian bill;
its uniform availability before installation is a separate obligation. -/
theorem fresh_center_turn (w : Pos₀) (U : Set X₀) (op : IsOpen U) (mass R : ℝ)
    (a f g : X₀ → ℝ) (ρ : X₀ → (ℝ × V →L[ℝ] ℝ))
    (sa : ContDiff ℝ ∞ a) (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (support : tsupport a ⊆ U)
    (square : WeightedJetBound (m+1) w U (fun z => a z ^ 2) mass)
    (quote : ∀ (base budget : ℝ) (t : X₀ → V), ContDiffOn ℝ ∞ t U →
      WeightedJetBound (m+1) w U t budget →
      WeightedJetBound (m+1) w U (fun z => ρ z (base,t z))
        ((2:ℝ)^(m+1)*R*max ‖base‖ budget))
    (C B cost : ℝ) (y z : X₀ → V)
    (sy : ContDiffOn ℝ ∞ y U) (sz : ContDiffOn ℝ ∞ z U)
    (py : WeightedJetBound (m+1) w U y B) (pz : WeightedJetBound (m+1) w U z B)
    (delta : WeightedJetBound (m+1) w U (y-z) cost)
    (left : EqOn f (fun u => ρ u (C,y u)) U)
    (right : EqOn g (fun u => ρ u (C,z u)) U)
    {c A b d : ℝ} (cp : 0 < c) (an : 0 ≤ A) (wb : (w:ℝ) ≤ b) (dn : 0 ≤ d) (db : d ≤ b)
    (O : Set X₀) (oo : IsOpen O)
    (ν : Measure Θ) [IsFiniteMeasure ν] (point : Θ → Z) (pt : Continuous point)
    (L : X₀ →L[ℝ] Z) (size : ‖L‖ ≤ 1) (E : Jₜ → ℝ)
    (regular : ∀ x ∈ O, ∀ h ∈ Icc (0:ℝ) 1, ∀ p : Z, ∀ Y : X₀,
      ContDiffAt ℝ ∞ E (((h,p),x),Y))
    (joint : ∀ x ∈ O, ∀ p : Z, ∀ h ∈ Icc (0:ℝ) 1, ∀ v : Z, ∀ Y : X₀, ∀ i ≤ m+1,
      ‖iteratedFDeriv ℝ i (freshCenterZoom E w x p) (((h,v),0),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2)) :
    let P := freshCenterRow E L point (d/b) d
    let Q := freshCenterRow E L point 0 0
    let law := (volume : Measure X₀).prod ν
    let Dressed := fun t : X₀ → ℝ => freshCenterDressed E b (fun u => a u ^ 2*t u)
    let diff := fun t p => freshCenterRow (Dressed t) L point (d/b) d p -
      freshCenterRow (Dressed t) L point 0 0 p
    let defect := fun t x => ∫ p, diff t p x ∂law
    let A₁ := A*Real.exp (1+1/(2*c))
    let c₁ := c/2
    let band := (2:ℝ)^m * A₁ * Real.exp (1+1/(2*c₁)) * (∫ Y : X₀, Real.exp (-(c₁/2)*‖Y‖^2)) * ν.real univ
    let K := band * ((2:ℝ)^(m+1)*mass) * ((2:ℝ)^(m+1)*R)
    ∀ x ∈ O, ∀ k ≤ m,
      (w:ℝ)^k*‖iteratedFDeriv ℝ k (defect f) x‖ ≤ K*(d/(w:ℝ))*max ‖C‖ B ∧
      (w:ℝ)^k*‖iteratedFDeriv ℝ k (defect f-defect g) x‖ ≤ K*(d/(w:ℝ))*cost := by
  intro P Q law Dressed diff defect A₁ c₁ band K x hx k hk
  have bp := w.property.trans_le wb
  have hh : d/b ∈ Icc (0:ℝ) 1 := ⟨div_nonneg dn bp.le,(div_le_one bp).mpr db⟩
  have cn : 0 ≤ A₁ := mul_nonneg an (Real.exp_pos _).le
  have c1 : 0 < c₁ := half_pos cp
  have sm : ∀ u ∈ O, ∀ q Y, ContDiffAt ℝ ∞ E (((d/b,q),u),Y) ∧
      ContDiffAt ℝ ∞ E (((0,q),u),Y) :=
    fun u hu q Y => ⟨regular u hu _ hh q Y,regular u hu 0 ⟨le_rfl,zero_le_one⟩ q Y⟩
  have pay : ∀ p : X₀ × Θ, let fee := A₁ * Real.exp (-c₁*‖p.1‖^2)
      ForcingJet m w O O (P p) fee ∧ ForcingJet m w O O (P p - Q p) (fee*(d/(w:ℝ))) := by
    intro p
    exact fresh_center_wire (m:=m) cp an wb dn db L size E O oo p.1 (point p.2)
      (fun u hu h hh q => regular u hu h hh q p.1)
      (fun u hu q h hh v => joint u hu q h hh v p.1)
  constructor
  · have actual := fresh_center_reader w U op mass R a f ρ sa sf support square quote C B y sy py left
    apply ((fresh_center_dressed c1 cn bp dn O oo ν point pt L E _ actual sm pay).2 x hx k hk).trans_eq
    unfold K band
    ring
  · exact fresh_center_difference w U op mass R a f g ρ sa sf sg support square quote C B cost y z
      sy sz py pz delta left right c1 cn bp dn O oo ν point pt L E sm pay x hx k hk

#print axioms fresh_center_turn
#print axioms fresh_center_wire
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
