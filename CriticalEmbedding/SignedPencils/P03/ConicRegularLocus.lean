import CriticalEmbedding.SignedPencils.P03.LinearPlaneTransversality
import CriticalEmbedding.Stress.KernelSurjectivityPersistence

/-! # Transversality at the actual regular zeros of conic equations

The regular open domain is produced from the given homogeneous equations
themselves. Ambient submersivity is needed only at the point where a
restricted derivative is requested, rather than on a prescribed larger
chart. Homogeneity makes this regular domain conic as well.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology
open scoped ContDiff

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def regularConicDomain (U : Set X) (ρ : X → E) : Set X :=
  {x | x ∈ U ∧ Function.Surjective (fderiv ℝ ρ x)}

theorem isOpen_regularConicDomain (U : Set X) (hU : IsOpen U) (ρ : X → E)
    (hρ : ContDiffOn ℝ ∞ ρ U) : IsOpen (regularConicDomain U ρ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx,hs⟩
  have hc : ContinuousAt (fderiv ℝ ρ) x :=
    (hρ.contDiffAt (hU.mem_nhds hx)).continuousAt_fderiv (by simp)
  have hn : ∀ᶠ y in 𝓝 x, Function.Surjective (fderiv ℝ ρ y) :=
    hc.eventually (CriticalEmbedding.Stress.isOpen_surjective_finite_target.mem_nhds hs)
  filter_upwards [hU.mem_nhds hx,hn] with y hy hs
  exact ⟨hy,hs⟩

private theorem homogeneousChart_surjective_fderiv_scale
    (U : Set X) (hU : IsOpen U) (ρ : X → E) (hρ : ContDiffOn ℝ ∞ ρ U)
    (m : ℕ) (hscale : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ U, ρ (t • x) = t^m • ρ x)
    {x : X} (hx : x ∈ U) {t : ℝ} (ht : t ≠ 0) (htx : t • x ∈ U)
    (hs : Function.Surjective (fderiv ℝ ρ x)) :
    Function.Surjective (fderiv ℝ ρ (t • x)) := by
  intro z
  obtain ⟨v,hv⟩ := hs ((t^m)⁻¹ • z)
  refine ⟨t • v,?_⟩
  rw [homogeneousChart_fderiv_smul U hU ρ hρ m hscale hx ht htx,hv]
  simp [smul_smul,pow_ne_zero _ ht]

theorem homogeneousChart_surjective_fderiv_smul_iff
    (U : Set X) (hU : IsOpen U) (ρ : X → E) (hρ : ContDiffOn ℝ ∞ ρ U)
    (m : ℕ) (hscale : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ U, ρ (t • x) = t^m • ρ x)
    {x : X} (hx : x ∈ U) {t : ℝ} (ht : t ≠ 0) (htx : t • x ∈ U) :
    Function.Surjective (fderiv ℝ ρ (t • x)) ↔ Function.Surjective (fderiv ℝ ρ x) := by
  constructor
  · intro hs
    have hh := homogeneousChart_surjective_fderiv_scale U hU ρ hρ m hscale htx
      (inv_ne_zero ht) (show t⁻¹ • (t • x) ∈ U by simpa [smul_smul,ht] using hx) hs
    simpa [smul_smul,ht] using hh
  · exact homogeneousChart_surjective_fderiv_scale U hU ρ hρ m hscale hx ht htx

theorem regularConicDomain_smul_iff
    (U : Set X) (hU : IsOpen U) (ρ : X → E) (hρ : ContDiffOn ℝ ∞ ρ U)
    (m : ℕ) (hcone : ∀ t : ℝ, t ≠ 0 → ∀ x, t • x ∈ U ↔ x ∈ U)
    (hscale : ∀ t : ℝ, t ≠ 0 → ∀ x ∈ U, ρ (t • x) = t^m • ρ x)
    (t : ℝ) (ht : t ≠ 0) (x : X) :
    t • x ∈ regularConicDomain U ρ ↔ x ∈ regularConicDomain U ρ := by
  constructor
  · rintro ⟨htx,hs⟩
    have hx := (hcone t ht x).mp htx
    exact ⟨hx,(homogeneousChart_surjective_fderiv_smul_iff U hU ρ hρ m hscale hx ht htx).mp hs⟩
  · rintro ⟨hx,hs⟩
    have htx := (hcone t ht x).mpr hx
    exact ⟨htx,(homogeneousChart_surjective_fderiv_smul_iff U hU ρ hρ m hscale hx ht htx).mpr hs⟩

/-- A single frame is transverse at every actual ambient regular zero
of all the conic charts. The regular domains are constructed internally;
no whole-chart submersion assumption is added to the input. -/
theorem exists_linearFrame_transverse_at_regular_conic_zeros
    {k : ℕ} {ι : Type*} [Countable ι] (E₁ : ι → Type*)
    [∀ i, NormedAddCommGroup (E₁ i)] [∀ i, NormedSpace ℝ (E₁ i)]
    [∀ i, FiniteDimensional ℝ (E₁ i)]
    (U : ι → Set X) (hU : ∀ i, IsOpen (U i)) (ρ : ∀ i, X → E₁ i)
    (hρ : ∀ i, ContDiffOn ℝ ∞ (ρ i) (U i)) (m : ι → ℕ)
    (hcone : ∀ i (t : ℝ), t ≠ 0 → ∀ x, t • x ∈ U i ↔ x ∈ U i)
    (hscale : ∀ i (t : ℝ), t ≠ 0 → ∀ x ∈ U i, ρ i (t • x) = t^(m i) • ρ i x)
    (O : Set ((Fin k → ℝ) →L[ℝ] X)) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ T ∈ O, ∀ i (w : Fin k → ℝ), w ≠ 0 → T w ∈ U i → ρ i (T w) = 0 →
      Function.Surjective (fderiv ℝ (ρ i) (T w)) →
        Function.Surjective ((fderiv ℝ (ρ i) (T w)).comp T) := by
  obtain ⟨T,hT,hreg⟩ := exists_linearFrame_transverse_conic_charts E₁
    (fun i => regularConicDomain (U i) (ρ i))
    (fun i => isOpen_regularConicDomain (U i) (hU i) (ρ i) (hρ i))
    ρ (fun i => (hρ i).mono (fun _ hx => hx.1)) (fun _ _ hx => hx.2) m
    (fun i => regularConicDomain_smul_iff (U i) (hU i) (ρ i) (hρ i) (m i) (hcone i) (hscale i))
    (fun i t ht x hx => hscale i t ht x hx.1) O hO hne
  exact ⟨T,hT,fun i w hw hx hz hs => hreg i w hw ⟨hx,hs⟩ hz⟩

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.isOpen_regularConicDomain
#print axioms CriticalEmbedding.SignedPencils.P03.exists_linearFrame_transverse_at_regular_conic_zeros
