import CriticalEmbedding.Endpoint.RegisteredReturnCovectors
import CriticalEmbedding.Endpoint.PrimaryWaveStress

/-! Separate the two parts of the first forced row without changing the
physical solution. Only the removed normal part has zero covectors. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Correction.IntegerCarriers
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Installation
open GlobalEmbedding.Continuation CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.NewBatch08

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n h : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] [CompactSpace M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)
local notation "Q" => CriticalEmbedding.E h

private theorem terminal_first_normal_add
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q)
    (cut : X → X) (R E T : X → StrongDual ℝ S) (x : X) (eq : R x = E x + T x) :
    registeredSlotVector j met μ G frame strength cut R x =
      registeredSlotVector j met μ G frame strength cut E x +
      registeredSlotVector j met μ G frame strength (fun _ => 0) T x := by
  let row := physicalMaterialShapeRow j μ G frame strength x
  let H := homogeneousStress j G cut x
  have part : H - (1/2:ℝ) • R x = (H - (1/2:ℝ) • E x) + (0 - (1/2:ℝ) • T x) := by
    rw [eq,smul_add,sub_add_sub_comm,add_zero]
  have price : metricRowCoefficient met row (H - (1/2:ℝ) • R x) =
      metricRowCoefficient met row (H - (1/2:ℝ) • E x) +
      metricRowCoefficient met row (0 - (1/2:ℝ) • T x) := by
    rw [part]
    exact ContinuousLinearMap.ext (fun _ => rfl)
  have normal := congrArg (fun f : StrongDual ℝ Q =>
    frame x (strength x ((InnerProductSpace.toDual ℝ Q).symm f))) price
  simp only [map_add] at normal
  simp only [registeredSlotVector,homogeneousStress_zero,smul_zero,map_zero,zero_add,add_assoc]
  exact congrArg (fun y => freeGramRightInverse (fderiv ℝ G x) (μ • cut x) + y) normal

private theorem terminal_first_zero_covectors (c : X) (d : ℝ)
    (β : Fin 2 → StrongDual ℝ X) (carrier : X → ℂ) (z : X) :
    ordinaryReturnCovectors c d β carrier 0 0 0 0 z = (0,0) := by
  have scalar (w : X) : (0 : SchwartzMap X ℂ) w = 0 := rfl
  have dual (w : X) : (0 : SchwartzMap X (StrongDual ℝ X)) w = 0 := rfl
  simp [ordinaryReturnCovectors,scalar,dual]

/-- Inactive homogeneous indices can be kept at their original grade.
No forced row is discarded in this zero extension. -/
theorem registered_terminal_empty_edge
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (μ : ℝ) (G : X → Y) (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q)
    (e : OpenPartialHomeomorph M X) (Ω : Set X) (gate : X → ℝ)
    (c : X) (d : ℝ) (β : Fin 2 → StrongDual ℝ X) (carrier : X → ℂ) :
    RegisteredSlotRepresentatives j met μ G frame strength e Ω gate
      (ordinaryReturnCovectors c d β carrier 0 0 0 0) carrier 0 0 0 0 := by
  constructor <;> intro x hx <;>
    simp only [Function.comp_apply,Pi.zero_apply,terminal_first_zero_covectors,smul_zero,
      registeredSlotVector,homogeneousStress_zero,sub_zero,add_zero,map_zero,
      metricRowCoefficient,ContinuousLinearMap.zero_comp]

#print axioms registered_terminal_empty_edge

private theorem terminal_first_remove_normal
    {j : S ≃ₗ[ℝ] SymmetricSquare X} {met : S ≃L[ℝ] StrongDual ℝ S}
    {μ : ℝ} {G : X → Y} {frame : X → Q →L[ℝ] Y} {strength : X → Q →L[ℝ] Q}
    {e : OpenPartialHomeomorph M X} {Ω : Set X} {gate : X → ℝ}
    {cov : X → X × X} {carrier : X → ℂ} {c : X} {d : ℝ} {β : Fin 2 → StrongDual ℝ X}
    {R I T₁ T₂ : X → StrongDual ℝ S} {U V W Z : M → Y}
    (full : RegisteredSlotRepresentatives j met μ G frame strength e Ω gate cov carrier R I U V)
    (tail : RegisteredSlotRepresentatives j met μ G frame strength e Ω gate
      (ordinaryReturnCovectors c d β carrier 0 0 0 0) carrier T₁ T₂ W Z)
    (E₁ E₂ : X → StrongDual ℝ S)
    (eq : ∀ x ∈ Ω, R x = E₁ x + T₁ x ∧ I x = E₂ x + T₂ x) :
    RegisteredSlotRepresentatives j met μ G frame strength e Ω gate cov carrier E₁ E₂ (U-W) (V-Z) := by
  simp only [RegisteredSlotRepresentatives,terminal_first_zero_covectors,smul_zero] at tail
  constructor
  · intro x hx
    change (U ∘ (e.symm : X → M)) x - (W ∘ (e.symm : X → M)) x = _
    rw [full.1 hx,tail.1 hx]
    apply sub_eq_iff_eq_add.mpr
    apply terminal_first_normal_add
    rw [(eq x hx).1,(eq x hx).2,smul_add,smul_add]
    exact add_sub_add_comm _ _ _ _
  · intro x hx
    change (V ∘ (e.symm : X → M)) x - (Z ∘ (e.symm : X → M)) x = _
    rw [full.2 hx,tail.2 hx]
    apply sub_eq_iff_eq_add.mpr
    apply terminal_first_normal_add
    rw [(eq x hx).1,(eq x hx).2,smul_add,smul_add]
    exact add_add_add_comm _ _ _ _

private theorem terminal_first_sub_support {K : Set M} {U W : M → Y}
    (u : tsupport U ⊆ K) (w : tsupport W ⊆ K) : tsupport (U-W) ⊆ K := by
  intro z hz
  by_contra out
  have deadU : U =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hit => out (u hit))
  have deadW : W =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hit => out (w hit))
  have dead : U-W =ᶠ[𝓝 z] 0 := by simpa only [sub_zero] using deadU.sub deadW
  exact notMem_tsupport_iff_eventuallyEq.mpr dead hz

/-- Split the actual first edge into the original homogeneous response with
its early forced row and the complementary normal row. All four fields
have the same chart buffer and the sum recovers each original field. -/
theorem registered_terminal_first_split
    (F : M → Y) (smooth : ContMDiff IM IY ∞ F)
    (e : OpenPartialHomeomorph M X) (good : e ∈ IsManifold.maximalAtlas IM ∞ M)
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (met : S ≃L[ℝ] StrongDual ℝ S)
    (positive : ∀ u : S, u ≠ 0 → 0 < met u u) {μ : ℝ} (nonzero : μ ≠ 0)
    (c : X) (d : ℝ) (β : Fin 2 → StrongDual ℝ X) (carrier : X → ℂ)
    (frame : X → Q →L[ℝ] Y) (strength : X → Q →L[ℝ] Q)
    (gate : X → ℝ) (cov : X → X × X)
    (R I E₁ E₂ T₁ T₂ : X → StrongDual ℝ S)
    {Ω Z : Set X} (op : IsOpen Ω) (inside : Ω ⊆ e.target)
    (compact : HasCompactSupport gate) (held : tsupport gate ⊆ Ω)
    (eq : ∀ x ∈ Ω, R x = E₁ x + T₁ x ∧ I x = E₂ x + T₂ x)
    (off : ∀ x ∈ Ω, x ∉ tsupport gate → T₁ x = 0 ∧ T₂ x = 0)
    (phase : ContDiffOn ℝ ∞ carrier Ω) (reg : ContDiffOn ℝ ∞ gate Ω)
    (left : ContDiffOn ℝ ∞ T₁ Ω) (right : ContDiffOn ℝ ∞ T₂ Ω)
    {ℓ Δ cG G₀ R₀ R_B F₀ E₀ : ℝ} {p : ℕ}
    (U V : M → Y) (su : ContMDiff IM IY ∞ U) (sv : ContMDiff IM IY ∞ V)
    (ku : tsupport U ⊆ e.symm '' tsupport gate) (kv : tsupport V ⊆ e.symm '' tsupport gate) :
    let G := F ∘ (e.symm : X → M)
    let pureCov := ordinaryReturnCovectors c d β carrier 0 0 0 0
    PhysicalSourceRowGeometry j μ G frame strength Ω Z ℓ Δ p cG G₀ R₀ R_B F₀ E₀ →
    RegisteredSlotRepresentatives j met μ G frame strength e Ω gate cov carrier R I U V →
    ∃ u v w z : M → Y, U = u+w ∧ V = v+z ∧
      ContMDiff IM IY ∞ u ∧ ContMDiff IM IY ∞ v ∧ ContMDiff IM IY ∞ w ∧ ContMDiff IM IY ∞ z ∧
      tsupport u ⊆ e.symm '' tsupport gate ∧ tsupport v ⊆ e.symm '' tsupport gate ∧
      tsupport w ⊆ e.symm '' tsupport gate ∧ tsupport z ⊆ e.symm '' tsupport gate ∧
      RegisteredSlotRepresentatives j met μ G frame strength e Ω gate cov carrier E₁ E₂ u v ∧
      RegisteredSlotRepresentatives j met μ G frame strength e Ω gate pureCov carrier T₁ T₂ w z := by
  intro G pureCov geo full
  obtain ⟨w,z,sw,sz,kw,kz,tail,_⟩ := registeredSlotCovectors_placed F smooth e good j met
    positive nonzero c d β carrier 0 0 0 0 gate T₁ T₂ frame strength op inside compact held
    Subset.rfl off phase reg left right geo
  exact ⟨U-w,V-z,w,z,(sub_add_cancel U w).symm,(sub_add_cancel V z).symm,
    su.sub sw,sv.sub sz,sw,sz,terminal_first_sub_support ku kw,terminal_first_sub_support kv kz,kw,kz,
    terminal_first_remove_normal full tail E₁ E₂ eq,tail⟩

#print axioms registered_terminal_first_split

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
