import CriticalEmbedding.Feedback.ScaledFreezing

/-!
Spatial quadrature in the coordinates of a moving material window.
Both the lattice and the continuum keep their physical Jacobians.
The observer width is the packet width, including on intermediate bands.
-/

noncomputable section
namespace CriticalEmbedding.Feedback
open Set Function Filter Metric MeasureTheory
open scoped ContDiff Topology
open Endpoint Convergence Installation GlobalEmbedding.Continuation
universe uMesh
variable {n : ℕ} {B : Type uMesh} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
local notation "X" => E n
local notation "Pos" => {t : ℝ // 0 < t}
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 260000

theorem lattice_defect_dilate (S : Finset (Fin n → ℤ)) (r d w : Pos)
    (H : X × X → B) :
    (fun x : X => physicalLatticeError S r d H ((w:ℝ) • x)) =
    physicalLatticeError S (relativeWidth r w) (relativeWidth d w)
      (fun p => H ((w:ℝ) • p.1,p.2)) := by
  let d' := relativeWidth d w
  let r' := relativeWidth r w
  let H' := fun p : X × X => H ((w:ℝ) • p.1,p.2)
  funext x
  have first := shiftedBanachSource_original_volume H d.property ((w:ℝ) • x)
  have second := shiftedBanachSource_original_volume H' d'.property x
  have scale : (w:ℝ)*(d':ℝ) = d := by
    change (w:ℝ) * ((d:ℝ)/w) = d
    rw [mul_comm,div_mul_cancel₀ _ w.property.ne']
  have same : (fun y : X => H' (x-(d':ℝ) • y,y)) =
      (fun y : X => H ((w:ℝ) • x-(d:ℝ) • y,y)) := by
    funext y
    simp only [H',smul_sub,smul_smul,scale]
  change packetLattice S r d H ((w:ℝ) • x) -
      ((d:ℝ)^n)⁻¹ • (∫ z : X, H (z,siteOffset d ((w:ℝ) • x) z)) =
    packetLattice S r' d' H' x -
      ((d':ℝ)^n)⁻¹ • (∫ z : X, H' (z,siteOffset d' x z))
  exact congrArg₂ (· - ·) (packetLattice_rescale S r d w H x).symm
    (first.symm.trans ((congrArg (fun f : X → B => ∫ y, f y) same.symm).trans second))

#print axioms lattice_defect_dilate

theorem lattice_defect_smooth (K : Set X) (compact : IsCompact K)
    (S : Finset (Fin n → ℤ)) (r d : ℝ) (H : X × X → B)
    (sm : ContDiff ℝ ∞ H) (off : ∀ z ∉ K, ∀ y, H (z,y) = 0) :
    ContDiff ℝ ∞ (physicalLatticeError S r d H) := by
  let F := fun p : X × X => H (p.1,siteOffset d p.2 p.1)
  have sf : ContDiff ℝ ∞ F := sm.comp
    (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_fst).const_smul d⁻¹))
  have old := (compact_center_integral_jet K compact F sf (fun z hz q => off z hz _)).1
  exact (packetLattice_smooth S r d sm).sub (old.const_smul ((d^n)⁻¹))

#print axioms lattice_defect_smooth

theorem moving_lattice_price (J N : ℕ) :
    ∃ C > (0:ℝ), ∀ (g : X → ℝ), Integrable g →
      ∀ (r d w : Pos), (r:ℝ) ≤ d → (d:ℝ) ≤ w →
      ∀ (K : Set X) (compact : IsCompact K) (H : X × X → B),
        ContDiff ℝ ∞ H → (∀ z ∉ K, ∀ y, H (z,y) = 0) →
        (∀ z y, ∀ k ≤ J+N+n+1,
          ‖iteratedFDeriv ℝ k (fun p : X × X => H ((w:ℝ) • p.1,p.2)) (z,y)‖ ≤ g y) →
      ForcingJet J d univ univ
        (physicalLatticeError (physicalLatticeSites K compact r) r d H)
        (C*((r:ℝ)/d)^N * ((N+n+1+1:ℕ):ℝ) * (∫ y, g y)) := by
  obtain ⟨C,hC,pay⟩ := exists_physicalLattice_mixed_price.{uMesh} n N
  refine ⟨C,hC,?_⟩
  intro g hg r d w rd dw K compact H sm off bound
  let scale := fun z : X => (w:ℝ)⁻¹ • z
  let K' := scale '' K
  have compact' : IsCompact K' := compact.image (show Continuous scale by unfold scale; fun_prop)
  let H' := fun p : X × X => H ((w:ℝ) • p.1,p.2)
  have sm' : ContDiff ℝ ∞ H' :=
    sm.comp ((contDiff_fst.const_smul (w:ℝ)).prodMk contDiff_snd)
  have off' : ∀ z ∉ K', ∀ y, H' (z,y) = 0 := by
    intro z hz y
    apply off _ _ y
    intro h
    exact hz ⟨_,h,inv_smul_smul₀ w.property.ne' z⟩
  let r' := relativeWidth r w
  let d' := relativeWidth d w
  have ratio : ((r':ℝ)/d') = (r:ℝ)/d :=
    div_div_div_cancel_right₀ w.property.ne' (r:ℝ) (d:ℝ)
  have sites : physicalLatticeSites K' compact' r' = physicalLatticeSites K compact r :=
    physical_stencil_rescale K compact r w
  apply forcingJet_rescale d w
  rw [lattice_defect_dilate,← sites]
  have regular := lattice_defect_smooth K' compact' (physicalLatticeSites K' compact' r') r' d' H' sm' off'
  have ng : 0 ≤ ∫ y, g y :=
    integral_nonneg fun y => (norm_nonneg _).trans (bound 0 y 0 (Nat.zero_le _))
  refine ⟨regular.contDiffOn,regular.contDiffOn.of_le (by simp),?_,?_⟩
  · have pr := r.property
    have pd := d.property
    positivity
  intro k hk x _
  have cost := pay K' compact' r' B H' sm' off' J g hg bound d'
    (relativeWidth_thin r d w rd) (relativeWidth_unit d w dw) d' d'.property.le k hk x
  rw [div_self d'.property.ne',one_pow,one_mul,ratio] at cost
  exact cost

#print axioms moving_lattice_price
end CriticalEmbedding.Feedback
