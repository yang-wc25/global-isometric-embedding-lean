import CriticalEmbedding.Feedback.PhysicalTemplatePrice
import CriticalEmbedding.Feedback.PhysicalBandIntensity
import CriticalEmbedding.Feedback.PhysicalSelectedPrice

/-! Read both selected coefficients in a full material template. Its
actual kernel coordinates need not be the coordinates in which the
physical menu was defined. The margin is used in the coordinate system
where it was obtained. -/

noncomputable section
open Set Function Filter Metric Manifold Bundle MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology BigOperators Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1500000
namespace CriticalEmbedding.Endpoint
open CriticalEmbedding.Phase1 Convergence Convergence.Smoothing Correction.Phase1 Installation
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

variable {n k m : ℕ} {M : Type*} {S : Type}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Cov" => StrongDual ℝ S

namespace PhysicalMeanMenu
variable {F : M → CriticalEmbedding.E (criticalDim n)} {σ : ℝ}
  {e : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
  {«D» : NormalMeanChart S k F e σ} {z : CriticalEmbedding.E n} {hz : z ∈ «D».domain}
  {Ω : Type*} [MeasurableSpace Ω]
  (P : PhysicalMeanMenu «D» z hz Ω) (sign : P.Signed)
  (p : PhysicalTemplate (StrongDual ℝ S) n m) (a : Fin m)
  (slot : Fin m ≃ Fin P.count) (frame : («D».row z).ker ≃L[ℝ] CriticalEmbedding.E n)
  (column : ∀ j, (p a).1 j = P.column (slot j))
  (read : ∀ H : StrongDual ℝ S, (p a).2.1 H = frame («D».projectMean z hz H))

include sign column read in
theorem template_weight (j : Fin m) :
    P.positiveWeight (slot j) = Real.exp (inner ℝ (PhysicalTemplate.vector a p j)
      (matrixExponentialMomentInverse (PhysicalTemplate.vector a p) 0)) := by
  have same : (fun l => frame («D».projectMean z hz (P.column (slot l)))) =
      PhysicalTemplate.vector a p := by
    funext l
    rw [PhysicalTemplate.vector,column,read]
  have h := P.intensity_eq_in_coordinates sign slot frame 1 0 0 j
  dsimp only at h
  rw [same,show frame («D».projectMean z hz (P.column (slot j))) =
    PhysicalTemplate.vector a p j from congrFun same j] at h
  simpa only [intensity,one_mul,zero_pow (by decide : (2:ℕ)≠0),zero_mul,add_zero] using h

include sign column read in
theorem template_response (H : Cov) :
    (p a).2.2.1^2 * P.gramCoefficient (P.coordinates («D».projectMean z hz H)) (slot a) =
      PhysicalTemplate.response a p H := by
  have same : (fun l => frame («D».projectMean z hz (P.column (slot l)))) =
      PhysicalTemplate.vector a p := by
    funext l
    rw [PhysicalTemplate.vector,column,read]
  have h := P.intensity_eq_in_coordinates sign slot frame 0 (p a).2.2.1 H a
  dsimp only at h
  rw [same,← read H,show frame («D».projectMean z hz (P.column (slot a))) =
    PhysicalTemplate.vector a p a from congrFun same a] at h
  simpa only [intensity,zero_mul,zero_add,PhysicalTemplate.response,nativeMeanResponse_apply] using h

#print axioms template_weight
#print axioms template_response

include sign column read in
/-- The template pays its own inverse multiplier. No distortion bound
for a later change to the physical menu coordinates is needed. -/
theorem template_weight_bounds {cap δ size : ℝ} (hd : 0 < δ)
    (total : (P.count:ℝ) ≤ size) (inside : p ∈ PhysicalTemplate.body a cap δ) :
    P.positiveWeight (slot a) ∈ Icc (Real.exp (-((cap*cap)*(size/δ)))) size := by
  let u := matrixExponentialMomentInverse (PhysicalTemplate.vector a p) 0
  have norm : ‖u‖ ≤ size / δ := by
    by_cases zero : u = 0
    · rw [zero,norm_zero]
      exact div_nonneg ((Nat.cast_nonneg P.count).trans total) hd.le
    have pos := norm_pos_iff.mpr zero
    have unit : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
    obtain ⟨j,hit⟩ := inside.2 _ unit
    rw [real_inner_smul_right,← div_eq_inv_mul] at hit
    have large := (le_div_iff₀ pos).mp hit
    have upper := (P.positive_weight_le_count sign (slot j)).trans total
    rw [P.template_weight sign p a slot frame column read j] at upper
    change Real.exp (inner ℝ (PhysicalTemplate.vector a p j) u) ≤ size at upper
    apply (le_div_iff₀ hd).mpr
    rw [mul_comm]
    linarith only [large,upper,Real.add_one_le_exp (inner ℝ (PhysicalTemplate.vector a p j) u)]
  have cost := (norm_le_pi_norm p a).trans inside.1
  have op := (norm_fst_le (p a).2).trans ((norm_snd_le (p a)).trans cost)
  have col := (norm_le_pi_norm (p a).1 a).trans ((norm_fst_le (p a)).trans cost)
  have bound : ‖PhysicalTemplate.vector a p a‖ ≤ cap*cap :=
    ((p a).2.1.le_opNorm ((p a).1 a)).trans
      (mul_le_mul op col (norm_nonneg _) ((norm_nonneg _).trans op))
  have limit := (abs_real_inner_le_norm (PhysicalTemplate.vector a p a) u).trans
    (mul_le_mul bound norm (norm_nonneg _) ((norm_nonneg _).trans bound))
  refine ⟨?_,(P.positive_weight_le_count sign (slot a)).trans total⟩
  rw [P.template_weight sign p a slot frame column read a]
  exact Real.exp_le_exp.mpr (abs_le.mp limit).1

#print axioms template_weight_bounds
end PhysicalMeanMenu

namespace SpatialGaussianFamily
universe uIndex uSheet uSource
variable [T2Space M]

/-- Only the original columns, the chosen graph coordinates and the
two cutoff values are compared to the template. Both reader estimates
and the strictly positive exponential floor are consequences. -/
theorem selected_template_price (count J : ℕ) (cap δ slow : ℝ) (hd : 0 < δ) (one : 1 ≤ slow) :
    ∃ fee ≥ (0:ℝ), ∀ m ≤ count, ∀ (v : Pos)
      («ι» : Type uIndex) [Fintype «ι»] (I : Type uSheet) [Fintype I]
      (P : Type uSource) [NormedAddCommGroup P] [NormedSpace ℝ P]
      [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] (Kθ : Set P)
      (i : «ι») (k : ℕ) (site : MixedPhysicalSite (ℕ ⊕ ℕ) «ι» n M) (σ : ℝ)
      (F : M → CriticalEmbedding.E (criticalDim n))
      (N : NormalMeanChart S k F (site.chart i) σ)
      (A : (z : N.domain) → PhysicalMeanCover N z.val z.property Kθ)
      (G : SpatialGaussianFamily A I)
      (geo : ∀ a, G.SelectedLabelGeometry a)
      (raw : CriticalEmbedding.E n → PhysicalTemplate (StrongDual ℝ S) n m)
      (slots : Fin m ≃ I)
      (frame : ∀ z : N.domain, (N.row z.val).ker ≃L[ℝ] CriticalEmbedding.E n)
      (enum : ∀ (z : N.domain) (a : Fin m), Fin m ≃ Fin (G.namedMeanMenu (slots a) z).count),
      (∀ (z : N.domain) (a : Fin m), enum z a a = (G.labels z (slots a)).2) →
      (∀ (z : N.domain) (a j : Fin m), (raw z.val a).1 j = (G.namedMeanMenu (slots a) z).column (enum z a j)) →
      (∀ (z : N.domain) (a : Fin m) H, (raw z.val a).2.1 H = frame z (N.projectMean z.val z.property H)) →
      (∀ (z : N.domain) (a : Fin m), (raw z.val a).2.2.1 = (A z).mask (G.labels z (slots a)).1) →
      (∀ (z : N.domain) (a : Fin m), (raw z.val a).2.2.2 = (A z).guard (G.labels z (slots a)).1) →
      ContDiffOn ℝ ∞ raw N.domain →
      (∀ a, MapsTo raw N.domain (PhysicalTemplate.body a cap δ)) →
      WeightedJetBound J v N.domain raw slow →
      (∀ b, ForcingJet J v N.domain N.domain (geo b).offset fee ∧
            ForcingJet J v N.domain N.domain (geo b).response fee) ∧
      (∀ (z : N.domain) b l, ((A z).menu b).positiveWeight l ∈
        Icc (Real.exp (-((cap*cap)*((count:ℝ)/δ)))) (count:ℝ)) := by
  obtain ⟨fee,nn,pay⟩ := PhysicalTemplate.uniform_reader_price (StrongDual ℝ S) n count J cap δ slow hd one
  refine ⟨fee,nn,?_⟩
  intro m hm v idx finIdx I finI P pNorm pSpace dim meas borel Kθ i k site σ F N A G geo raw slots frame enum named column read mask guard reg inside paid
  have signed (z : N.domain) (a : Fin m) : (G.namedMeanMenu (slots a) z).Signed :=
    (A z).signed _
  have base (z : N.domain) (a : Fin m) :
      (geo (slots a)).offset z.val = PhysicalTemplate.offset a (raw z.val) := by
    let Q := G.namedMeanMenu (slots a) z
    let B := geo (slots a)
    have weight := Q.template_weight (signed z a) (raw z.val) a (enum z a) (frame z)
      (column z a) (read z a) a
    rw [named] at weight
    change (B.guard z.val)^2 * Real.exp (inner ℝ (B.columns z.val B.label)
      (matrixExponentialMomentInverse (B.columns z.val) 0)) =
      (raw z.val a).2.2.2^2 * Real.exp (inner ℝ (PhysicalTemplate.vector a (raw z.val) a)
        (matrixExponentialMomentInverse (PhysicalTemplate.vector a (raw z.val)) 0))
    rw [B.weight_same z,B.sameGuard z,guard,weight]
  have linear (z : N.domain) (a : Fin m) :
      (geo (slots a)).response z.val = PhysicalTemplate.response a (raw z.val) := by
    ext H
    let Q := G.namedMeanMenu (slots a) z
    let B := geo (slots a)
    have w := Q.template_response (signed z a) (raw z.val) a (enum z a) (frame z)
      (column z a) (read z a) H
    rw [named,mask] at w
    unfold SelectedLabelGeometry.response
    rw [nativeMeanResponse_apply,B.sameMask z,B.coefficient_same z]
    exact w
  constructor
  · intro b
    obtain ⟨a,rfl⟩ := slots.surjective b
    have receipt := pay m hm a v N.domain N.openDomain raw reg (inside a) paid
    exact ⟨ForcingJet.congr N.openDomain Subset.rfl receipt.1 (fun x hx => base ⟨x,hx⟩ a),
      ForcingJet.congr N.openDomain Subset.rfl receipt.2 (fun x hx => linear ⟨x,hx⟩ a)⟩
  · intro z b l
    obtain ⟨j,hj⟩ := (G.labels z).surjective ⟨b,l⟩
    obtain ⟨a,rfl⟩ := slots.surjective j
    let Q := G.namedMeanMenu (slots a) z
    have size : Q.count ≤ count := by
      have h := Fintype.card_congr (enum z a)
      simp only [Fintype.card_fin] at h
      exact h.symm.trans_le hm
    have bounds := Q.template_weight_bounds (signed z a) (raw z.val) a (enum z a) (frame z)
      (column z a) (read z a) hd (Nat.cast_le.mpr size) (inside a z.property)
    rw [named] at bounds
    change ((A z).menu (G.labels z (slots a)).1).positiveWeight (G.labels z (slots a)).2 ∈ _
      at bounds
    rw [hj] at bounds
    exact bounds

#print axioms selected_template_price
end SpatialGaussianFamily
end CriticalEmbedding.Endpoint
