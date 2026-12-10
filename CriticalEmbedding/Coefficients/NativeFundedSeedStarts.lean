import CriticalEmbedding.Installation.FiniteInstallationFamily

/-! Buy every smooth seed column on a single compact-buffer width. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.NativeStress

open Bundle Manifold Set Function GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open Installation Installation.FiniteInstallationFamily Installation.PolarGap
open Installation.NativeAccelerationJets Installation.DonorGramJets
open scoped Classical BigOperators ContDiff Topology InnerProductSpace

section CompactStart

variable {n m k p q : ℕ} {R : Type*} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (CriticalEmbedding.E n) X] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ X]
local notation "V" => CriticalEmbedding.E n
local notation "W" => CriticalEmbedding.E p
local notation "IX" => 𝓘(ℝ,V)
variable (data : Recipe X m k) (bank : InitialColumns X p m k) (F : X → CriticalEmbedding.E p)
  (S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=𝓘(ℝ,CriticalEmbedding.E n)) F x)
  (e : OpenPartialHomeomorph X (CriticalEmbedding.E n))
  (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ X)
local notation "ch" => data.inChart e
local notation "bc" => bank.inChart e
local notation "inv" => (e.symm : V→X)
local notation "axis" => fun (i : Fin q) (y : V) => Subtype.val (S (inv y) ((EuclideanSpace.basisFun (Fin q) ℝ) i))

include he in
/-- One material width on the compact buffer buys the entire seed at
all orders up to the ordinary initial grade, for every subsequent start
of the same physical graph. -/
theorem complete_seed_start_window {J : ℕ} (K Ω : Set V) (compact : IsCompact K) (opened : IsOpen Ω)
    (inside : K⊆Ω) (domain : Ω⊆e.target) (U : Set X) (lies : MapsTo inv Ω U)
    (allSmooth : ∀ i : Fin q,ContMDiffOn IX 𝓘(ℝ,W) ∞
      (fun x => (S x ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val) U)
    (originalSmooth : ContMDiff IX 𝓘(ℝ,W) ∞ F) {Z : Type*} :
    ∃ limit>0,limit≤1 ∧ ∀ r : FiniteInstallationFamily.Scale,(r:ℝ)≤limit → ∀ O : Set V, IsOpen O → O⊆K →
      ∀ (extra : Z → V → W) (cost B' a' slope ε : ℝ),2≤cost →
      OrdinaryStart J ch bc extra (F ∘ inv) O r slope B' a' cost ε →
      OrdinaryStart J ch bc (Sum.elim extra axis) (F ∘ inv) O r slope B' a' cost ε ∧
        ∀ i, ContDiffOn ℝ ∞ (axis i) O ∧ WeightedJetBound (ordinaryGrade J m 0) r O (axis i) cost ∧
          ∀ x∈O,axis i x∈firstJetNormal (fderiv ℝ (F ∘ inv) x) := by
  have smooth (i : Fin q) : ContDiffOn ℝ ∞ (axis i) Ω :=
    ((allSmooth i).comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono domain) lies).contDiffOn
  have unit (i : Fin q) (x : V) : ‖axis i x‖ = 1 := by
    change ‖S (inv x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)‖ = 1
    rw [LinearIsometry.norm_map, (EuclideanSpace.basisFun (Fin q) ℝ).norm_eq_one]
  obtain ⟨limit,positive,one,buy⟩ := exists_initial_material_width (ordinaryGrade J m 0)
    1 1 zero_le_one zero_lt_one (fun _ : Fin q => K) (fun _ => Ω) (fun _ => compact)
    (fun _ => opened) (fun _ => inside) axis smooth (fun i x _ => (unit i x).le)
  refine ⟨limit,positive,one,?_⟩
  intro r hr O op sub extra cost B' a' slope ε hcost old
  have reserve (i : Fin q) : ContDiffOn ℝ ∞ (axis i) O ∧ WeightedJetBound (ordinaryGrade J m 0) r O (axis i) cost ∧
      ∀ x∈O,axis i x∈firstJetNormal (fderiv ℝ (F ∘ inv) x) := by
    have fixed := (buy r hr i).1.2
    refine ⟨(smooth i).mono (sub.trans inside),⟨(by linarith),fun j hj x hx => (fixed.2 j hj x (sub hx)).trans (by linarith only [hcost])⟩,?_⟩
    intro x hx
    rw [chart_firstJetNormal_eq F e he x (domain (inside (sub hx))) ((originalSmooth (inv x)).mdifferentiableAt (by simp))]
    exact (S (inv x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).property
  refine ⟨⟨old.smooth, old.first, old.raw, ?_, old.units, old.pair, old.spare,
    old.amplitude, old.phase, old.shape⟩, reserve⟩
  intro slot
  rcases slot with i | (u | (j | i))
  · exact old.material (.inl i)
  · exact old.material (.inr (.inl u))
  · exact old.material (.inr (.inr j))
  · exact reserve i

end CompactStart
#print axioms complete_seed_start_window
end CriticalEmbedding.Coefficients.NativeStress
