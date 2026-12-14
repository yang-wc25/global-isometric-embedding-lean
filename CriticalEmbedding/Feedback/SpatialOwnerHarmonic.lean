import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! The installed affine phase is registered on the full original
collar. An enlarged receiver need not lie in the primary cutoff.
Every harmonic below uses the same slot, width and covector. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

local notation "Letter" => (ℕ ⊕ ℕ)
local notation "Pos" => {v : ℝ // 0 < v}

/-- Pay the widened gate at the actual spatial clock and its square.
The inverse comparison is also available for the terminal test. -/
theorem owner_harmonic_clock (mesh d : Pos) (fit : (d:ℝ) ≤ mesh) (unit : (mesh:ℝ) ≤ 1)
    (k : ℤ) (lo : 0 < k) (hi : k ≤ 4) :
    ∃ u : Pos, (k:ℝ)*(u:ℝ)^2 = 2*(d:ℝ)^2 ∧ (d:ℝ)^2 ≤ 2*(u:ℝ)^2 ∧
      (u:ℝ)^2 ≤ 2*(d:ℝ)^2 ∧ (u:ℝ) ≤ 2*(mesh:ℝ) ∧ (u:ℝ)^2 ≤ 2*(mesh:ℝ) := by
  have kp : (0:ℝ) < k := by exact_mod_cast lo
  have minK : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
  have maxK : (k:ℝ) ≤ 4 := by exact_mod_cast hi
  let u : Pos := ⟨registeredHarmonicScale ((d:ℝ)^2) k,
    Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (sq_pos_of_pos d.2)) kp)⟩
  have pulse : (k:ℝ)*(u:ℝ)^2 = 2*(d:ℝ)^2 := by
    change (k:ℝ) * (Real.sqrt (2*(d:ℝ)^2/(k:ℝ)))^2 = _
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ kp.ne']
  have tiny : (u:ℝ)^2 ≤ 2*(d:ℝ)^2 :=
    (le_mul_of_one_le_left (sq_nonneg _) minK).trans_eq pulse
  have low := mul_le_mul_of_nonneg_right maxK (sq_nonneg (u:ℝ))
  have sq : (d:ℝ)^2 ≤ mesh := by
    rw [pow_two]
    exact (mul_le_of_le_one_left d.2.le (fit.trans unit)).trans fit
  refine ⟨u,pulse,by linarith only [pulse,low],tiny,?_,
    tiny.trans (mul_le_mul_of_nonneg_left sq (by norm_num))⟩
  apply (sq_le_sq₀ u.2.le (mul_nonneg (by norm_num) mesh.2.le)).mp
  have rel := pow_le_pow_left₀ d.2.le fit 2
  linarith only [tiny,rel,sq_nonneg (mesh:ℝ)]

variable {idx M : Type*} {n : ℕ} [Fintype idx] [DecidableEq idx]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [T2Space M] [CompactSpace M]

/-- Specialize the history register at the actual primary address.
The doubled analytic model has the prescribed jet bound on every
sampling ball, and agrees with the installed carrier on every gate
whose physical support is in the original collar. -/
theorem owner_harmonic_on_gates
    (site : MixedPhysicalSite Letter idx n M) (rim : MaterialPhaseCollar site.atlas site.window)
    (φ : Letter → M → ℝ) (wave : Letter → ℝ)
    (owner : idx) (key : Letter) (ξ : StrongDual ℝ (CriticalEmbedding.E n))
    (center : CriticalEmbedding.E n) (d : Pos)
    (registered : φ key = (rim.affine site.center site.scale owner ξ (-(ξ center))).phase)
    (period : wave key = (d:ℝ)^2) (k : ℤ) (hp : 0 < k) (u : Pos)
    (pulse : (k:ℝ)*(u:ℝ)^2 = 2*(d:ℝ)^2)
    (N : ℕ) {cap : ℝ} (bounded : ‖ξ‖ ≤ cap) :
    let L := site.withMaterialPhases φ wave
    let e := L.chart owner
    let actual := materialIntegerPhase (Finsupp.single key k) (L.phase owner) (L.wavelength owner)
    let angle := fun _ : Unit ↦ fun y ↦ ξ (y-center)
    let model := materialIntegerPhase (Finsupp.single () (2:ℤ)) angle (fun _ ↦ (u:ℝ)^2)
    let η : Pos := ⟨(u:ℝ)^2,sq_pos_of_pos u.2⟩
    let p := (max 1 (2*cap))^N
    let fee := ‖Complex.ofRealCLM‖*p + (2:ℝ)^N*p*‖Complex.I‖
    ContDiffOn ℝ ∞ actual e.target ∧
    (∀ O : Set (CriticalEmbedding.E n), ForcingJet N η O O model fee) ∧
    ∀ gate : CriticalEmbedding.E n → ℝ, tsupport gate ⊆ e.target →
      e.symm '' tsupport gate ⊆ rim.body owner →
      EqOn actual model (tsupport gate) ∧
      ForcingJet N η e.target (tsupport gate) actual fee := by
  intro L e actual angle model η p fee
  let ext := rim.affine site.center site.scale owner ξ (-(ξ center))
  have reg : L.phase owner key = ext.phase ∘ (e.symm : CriticalEmbedding.E n → M) := by
    change φ key ∘ (e.symm : CriticalEmbedding.E n → M) = _
    rw [registered]
  have smooth : ContDiffOn ℝ ∞ (L.phase owner key) e.target := by
    rw [reg]
    exact (ext.smooth.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas (nativeChart_mem_maximalAtlas
        (site.atlas.smoothChart owner) (site.center owner) site.scale))).contDiffOn
  have width : L.wavelength owner key = (d:ℝ)^2 := period
  have price : (max 1 ‖(2:ℝ) • ξ‖)^N ≤ p := by
    apply pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    apply max_le_max le_rfl
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left bounded (by norm_num)
  have high : ‖Complex.ofRealCLM‖*(max 1 ‖(2:ℝ) • ξ‖)^N +
      (2:ℝ)^N*(max 1 ‖(2:ℝ) • ξ‖)^N*‖Complex.I‖ ≤ fee :=
    add_le_add (mul_le_mul_of_nonneg_left price (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left price (by positivity)) (norm_nonneg _))
  have clock : (k:ℝ)*(η:ℝ) = 2*L.wavelength owner key := by rw [width]; exact pulse
  have charged (Z : Set (CriticalEmbedding.E n))
      (exactPhase : ∀ y ∈ Z, L.phase owner key =ᶠ[𝓝 y] fun z ↦ ξ (z-center)) :
      ForcingJet N η e.target Z actual fee :=
    (ForcingJet.harmonic_affine_carrier key k hp (L.phase owner) (L.wavelength owner)
      N η clock ξ center smooth exactPhase).increase high
  refine ⟨(charged ∅ (by simp)).smooth,?_,?_⟩
  · intro O
    have modelClock : ((2:ℤ):ℝ)*(η:ℝ) = 2*(u:ℝ)^2 := by norm_num [η]
    exact (ForcingJet.harmonic_affine_carrier () 2 (by norm_num) angle (fun _ ↦ (u:ℝ)^2)
      N η modelClock ξ center (Ω:=O) (Z:=O)
      (ξ.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
      (fun _ _ ↦ Filter.EventuallyEq.rfl)).increase high
  intro gate target sheltered
  have localPhase (y : CriticalEmbedding.E n) (hy : y ∈ tsupport gate) :
      L.phase owner key =ᶠ[𝓝 y] fun z ↦ ξ (z-center) := by
    have inside : y ∈ (rim.localAffine site.center site.scale owner ξ (-(ξ center))).body :=
      ⟨e.symm y,sheltered ⟨y,hy,rfl⟩,e.right_inv (target hy)⟩
    rw [reg]
    refine (ext.body_germ inside).symm.trans ?_
    filter_upwards with z
    change ξ z + -(ξ center) = ξ (z-center)
    rw [map_sub,sub_eq_add_neg]
  refine ⟨?_,charged (tsupport gate) localPhase⟩
  have positive : 0 < L.wavelength owner key := by rw [width]; exact sq_pos_of_pos d.2
  have kp : (0:ℝ) < k := by exact_mod_cast hp
  have square : (registeredHarmonicScale (L.wavelength owner key) k)^2 = (u:ℝ)^2 := by
    rw [registeredHarmonicScale,Real.sq_sqrt (by positivity)]
    exact (div_eq_iff kp.ne').mpr (by rw [mul_comm ((u:ℝ)^2),pulse,width])
  unfold actual
  rw [registered_harmonic_phase key k hp (L.phase owner) (L.wavelength owner) positive]
  intro z hz
  have two : (2:ℤ) ≠ 0 := by norm_num
  simp only [model,angle,materialIntegerPhase,Finsupp.prod,Finsupp.support_single key two,
    Finsupp.support_single () two,Finset.prod_singleton,Finsupp.single_eq_same,
    (localPhase z hz).eq_of_nhds,square]

#print axioms owner_harmonic_clock
#print axioms owner_harmonic_on_gates
end CriticalEmbedding.Convergence
end
