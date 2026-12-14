import CriticalEmbedding.Feedback.SpatialPrimaryCalibration
import CriticalEmbedding.Convergence.PhysicalPrimaryPaletteCounts

/-! Count the first fields meeting a whole receiver ball. The offset
from that ball to the actual owner chart is paid separately from the
Gaussian cutoff radius. The same spatial exponent covers both bands. -/

noncomputable section
open Set Metric Function Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology NNReal BigOperators
namespace CriticalEmbedding.Convergence
open Endpoint Installation Smoothing Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

local notation "Pos" => {v : ℝ // 0 < v}

variable {κ idx M : Type*} {n r : ℕ} [DecidableEq κ] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [Fintype idx] [T2Space M] [CompactSpace M]

/-- A move of one coarse receiver ball, measured in the actual
finer mesh, costs at most the same exponent as the Gaussian cutoff. -/
theorem radial_cell_motion (P : PhysicalFeedbackParameters n r) {h y T : ℝ}
    (pos : 0 < h) (small : h ≤ 1) (nonneg : 0 ≤ T)
    (band : y ≤ blockExponent r + 2*P.β)
    (b mesh : Pos) (radial : (b:ℝ) = Real.sqrt (h^blockExponent r))
    (step : (mesh:ℝ) = Real.sqrt (h^y)*h^P.β) :
    T*materialGridRadius n b ≤ (mesh:ℝ)*((T*(Real.sqrt (n:ℝ)+1))*h^(-(P.β+P.β))) := by
  have scale : (b:ℝ) ≤ Real.sqrt (h^y)*h^(-P.β) := by
    rw [radial,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul pos.le,
      ← Real.rpow_mul pos.le,← Real.rpow_add pos]
    exact Real.rpow_le_rpow_of_exponent_ge pos small (by linarith only [band])
  have shift : h^P.β*h^(-(P.β+P.β)) = h^(-P.β) := by
    rw [← Real.rpow_add pos,show P.β + -(P.β+P.β) = -P.β by ring]
  rw [materialGridRadius,step,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left scale (by positivity : 0 ≤ T*(Real.sqrt (n:ℝ)+1))).trans_eq ?_
  rw [← shift]
  ring

#print axioms radial_cell_motion

variable {ag : BufferedScalarAtlas idx n M} {window : idx → Set M}

/-- This fixed factor multiplies the tag count and is independent of
all later centers and native scales. -/
def MaterialPhaseCollar.roomFactor (rim : MaterialPhaseCollar ag window) : ℕ :=
  let T := rim.exists_cell_transition_motion.choose
  ⌈(1+T*(Real.sqrt (n:ℝ)+1))^n⌉₊

theorem MaterialPhaseCollar.roomFactor_price (rim : MaterialPhaseCollar ag window)
    {h : ℝ} (hp : 0 < h) (β : ℝ) (tags nodes : ℕ) :
    let T := rim.exists_cell_transition_motion.choose
    let X₀ := h^(-(β+β))
    ((tags*nodes:ℕ):ℝ)*(2*((2+T*(Real.sqrt (n:ℝ)+1))*X₀)+5)^n ≤
      ((rim.roomFactor*tags*nodes:ℕ):ℝ)*(2*(2*X₀)+5)^n := by
  intro T X₀
  let A := T*(Real.sqrt (n:ℝ)+1)
  have t : 0 ≤ T := zero_le_one.trans rim.exists_cell_transition_motion.choose_spec.1
  have nonneg : 0 ≤ A := by unfold A; positivity
  have pos : 0 ≤ X₀ := Real.rpow_nonneg hp.le _
  have widen : 2*((2+A)*X₀)+5 ≤ (1+A)*(2*(2*X₀)+5) := by
    linarith only [nonneg,mul_nonneg nonneg pos]
  have cap : (1+A)^n ≤ (rim.roomFactor:ℝ) := Nat.le_ceil _
  have fee := pow_le_pow_left₀ (by positivity) widen n
  rw [mul_pow] at fee
  calc
    _ ≤ ((tags*nodes:ℕ):ℝ)*((rim.roomFactor:ℝ)*(2*(2*X₀)+5)^n) :=
      mul_le_mul_of_nonneg_left (fee.trans (mul_le_mul_of_nonneg_right cap (by positivity)))
        (Nat.cast_nonneg _)
    _ = _ := by simp only [Nat.cast_mul]; ring

#print axioms MaterialPhaseCollar.roomFactor
#print axioms MaterialPhaseCollar.roomFactor_price

/-- Local codes are needed only for the occupied slots of this ball.
The tag may include a band and a spatial sheet. A slot also keeps its
angle index and its complete signed lattice center. -/
theorem MixedPrimaryCover.radial_occupied
    {L : MixedPhysicalSite κ idx n M} {U : MixedPhysicalWeight κ n M}
    (cover : MixedPrimaryCover L U) (rim : MaterialPhaseCollar L.atlas L.window)
    (P : PhysicalFeedbackParameters n r)
    (carried : ∀ a, (L.chart (cover.source a)).symm '' cover.body a ⊆ L.window (cover.source a))
    (target : ∀ a, cover.body a ⊆ (L.chart (cover.source a)).target)
    {Tag : Type*} {nodes tags : ℕ} (tag : Fin U.weight.count → Tag)
    (slot : Fin U.weight.count → Fin nodes) (index : Fin U.weight.count → Fin n → ℤ)
    (unique : Injective (fun a ↦ ((tag a,slot a),index a)))
    (owner : Tag → idx) (same : ∀ a, cover.source a = owner (tag a))
    (origin : Tag → CriticalEmbedding.E n) (mesh : Tag → Pos)
    (width : Fin U.weight.count → Pos) (y : Fin U.weight.count → ℝ)
    (band : ∀ a, y a ≤ blockExponent r+2*P.β)
    (widthAt : ∀ a, (width a:ℝ) = Real.sqrt (L.amplitude^(y a)))
    (grid : ∀ a, (mesh (tag a):ℝ) = (width a:ℝ)*L.amplitude^P.β)
    (χ : Fin U.weight.count → CriticalEmbedding.E n → ℝ)
    (support : ∀ a, ∀ z ∈ tsupport (χ a), ∀ k, |z k| ≤ 2)
    (placed : ∀ a, cover.body a ⊆ primaryCutoffBody (fun z ↦ χ a (L.amplitude^P.β • z))
      (nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)) (width a))
    (b : Pos) (radial : (b:ℝ) = Real.sqrt (L.amplitude^blockExponent r))
    (fit : 2*materialGridRadius n b ≤ rim.radius) (i : idx) (center : CriticalEmbedding.E n)
    (observe : closedBall center (materialGridRadius n b) ⊆ L.obs i)
    (room : Set M) (inside : room ⊆ (L.chart i).symm '' closedBall center (materialGridRadius n b))
    (labels : Finset Tag) (size : labels.card ≤ tags)
    (hit : ∀ a ∈ U.occupiedModes room, tag a ∈ labels) :
    ((U.occupiedModes room).card:ℝ) ≤
      ((rim.roomFactor*tags*nodes:ℕ):ℝ)*(2*(2*L.amplitude^(-(P.β+P.β)))+5)^n := by
  classical
  let T := rim.exists_cell_transition_motion.choose
  have positive : 0 ≤ T := zero_le_one.trans rim.exists_cell_transition_motion.choose_spec.1
  have travel := rim.exists_cell_transition_motion.choose_spec.2 L.center L.scale L.smallScale
  let A := T*(Real.sqrt (n:ℝ)+1)
  let X₀ := L.amplitude^(-(P.β+P.β))
  let active := U.occupiedModes room
  let code : ↥active → ↥labels × Fin nodes := fun a ↦ (⟨tag a,hit a a.property⟩,slot a)
  let lattice : ↥active → Fin n → ℤ := fun a ↦ index a
  have inj : Injective (fun a ↦ (code a,lattice a)) := by
    intro a c eq
    apply Subtype.ext
    apply unique
    exact congrArg (fun p : (↥labels × Fin nodes) × (Fin n → ℤ) ↦
      ((p.1.1.val,p.1.2),p.2)) eq
  let coord (p : ↥labels × Fin nodes) : Fin n → ℝ :=
    ((mesh p.1.val:ℝ)⁻¹ • (L.chart (owner p.1.val) ((L.chart i).symm center)-origin p.1.val))
  have nn : 0 ≤ A := by unfold A; positivity
  have power : 0 ≤ X₀ := Real.rpow_nonneg L.positive.le _
  have close (a : ↥active) (_ : a ∈ active.attach) (k : Fin n) :
      |coord (code a) k - (lattice a k:ℝ)| ≤ (2+A)*X₀ := by
    obtain ⟨_,x,hx,live⟩ := Finset.mem_filter.mp a.property
    obtain ⟨z,hz,eq⟩ := inside hx
    have registeredPoint : x ∈ (L.chart (cover.source a)).symm '' cover.body a :=
      union_subset (cover.realBody a) (cover.imagBody a) live
    have atSource : (L.chart i).symm z ∈ L.window (cover.source a) := eq.symm ▸ carried a registeredPoint
    have drift := travel (cover.source a) i center (materialGridRadius n b)
      (materialGridRadius_pos n b).le fit observe ⟨z,hz,atSource⟩ z hz
    have bound : T*materialGridRadius n b ≤ (mesh (tag a):ℝ)*(A*X₀) :=
      radial_cell_motion P L.positive L.small positive (band a) b (mesh (tag a)) radial
        (by rw [grid,widthAt])
    let p := L.chart (cover.source a) ((L.chart i).symm center)
    obtain ⟨v,hv,back⟩ := registeredPoint
    have chartEq : L.chart (cover.source a) ((L.chart i).symm z) = v := by
      rw [eq,← back]
      exact (L.chart (cover.source a)).right_inv (target a hv)
    change ‖L.chart (cover.source a) ((L.chart i).symm z) - p‖ ≤ T*materialGridRadius n b at drift
    rw [chartEq,norm_sub_rev] at drift
    have shift (j : Fin n) : |(p-v) j| ≤ (mesh (tag a):ℝ)*(A*X₀) := by
      simpa only [Real.norm_eq_abs] using! (PiLp.norm_apply_le (p-v) j).trans (drift.trans bound)
    let g := nativeGridCenter (origin (tag a)) (mesh (tag a)) (index a)
    have halo := scaled_cutoff_grid_displacement (χ a) (origin (tag a)) (width a)
      (mesh (tag a)) (index a) L.positive (grid a) (support a) v (placed a hv)
    have total (j : Fin n) : |(p-g) j| ≤ (mesh (tag a):ℝ)*((2+A)*X₀) := by
      rw [show (p-g) j = (p-v) j + (v-g) j by simp only [PiLp.sub_apply]; ring]
      refine (abs_add_le _ _).trans ((add_le_add (shift j) (halo j)).trans_eq ?_)
      unfold X₀
      ring
    change |((mesh (tag a):ℝ)⁻¹ • (L.chart (owner (tag a)) ((L.chart i).symm center) -
      origin (tag a))) k - (index a k:ℝ)| ≤ (2+A)*X₀
    rw [← same a]
    exact primaryGrid_coordinate_bound (origin (tag a)) p (mesh (tag a)) (index a) total k
  have localBound := primary_grid_card_of_real_coordinate_bounds active.attach
    code lattice inj coord (show 0 ≤ (2+A)*X₀ by positivity) close
  rw [Finset.card_attach,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at localBound
  apply localBound.trans
  refine le_trans ?_ (rim.roomFactor_price L.positive P.β tags nodes)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right nodes size)) (show 0 ≤ (2*((2+A)*X₀)+5)^n by positivity)

#print axioms MixedPrimaryCover.radial_occupied
end CriticalEmbedding.Convergence
end
