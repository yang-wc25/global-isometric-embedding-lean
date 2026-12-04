import CriticalEmbedding.Stress.KernelSurjectivity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Prod

/-! Small-coupling persistence of surjectivity for the same coefficient
field, with the held kernel taken at the perturbed coupling and mark. -/

noncomputable section
open Set Filter
open scoped Topology

namespace CriticalEmbedding.Stress

variable {S H : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- A surjection onto a finite-dimensional target has a continuous linear
right inverse. Composing nearby maps with that fixed inverse reduces openness
to the injective locus for endomorphisms of the target. -/
theorem isOpen_surjective_finite_target :
    IsOpen {F : S →L[ℝ] H | Function.Surjective F} := by
  rw [isOpen_iff_eventually]
  intro F hF
  obtain ⟨R, hR⟩ := F.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hF)
  have hright : Function.RightInverse R F := LinearMap.ext_iff.mp hR
  let T : (S →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
    (ContinuousLinearMap.compL ℝ H S H).flip R.toContinuousLinearMap
  have hbase : Function.Injective (T F) := by
    intro x y h
    change F (R x) = F (R y) at h
    simpa only [hright x, hright y] using h
  have hopen : IsOpen {G : S →L[ℝ] H | Function.Injective (T G)} :=
    ContinuousLinearMap.isOpen_injective.preimage T.continuous
  filter_upwards [hopen.mem_nhds hbase] with G hG
  have honto : Function.Surjective (T G) :=
    (LinearMap.injective_iff_surjective (f := (T G).toLinearMap)).mp hG
  intro y
  obtain ⟨v, hv⟩ := honto y
  exact ⟨R v, hv⟩

variable {P K E : Type*} [TopologicalSpace P] [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A single parameter neighborhood preserves surjectivity both of the held
rows and of the residual rows on the actual moving kernel, for all marks.
Joint continuity is needed only at the initial parameter slice. The product
of output spaces has its ordinary product norm. -/
theorem eventually_surjective_on_held_kernel
    (B : P × K → S →L[ℝ] H) (C : P × K → S →L[ℝ] E) (p₀ : P)
    (hB : ∀ k, ContinuousAt B (p₀, k)) (hC : ∀ k, ContinuousAt C (p₀, k))
    (h₀ : ∀ k, Function.Surjective (B (p₀, k)) ∧ Function.Surjective
      ((C (p₀, k)).toLinearMap.domRestrict (B (p₀, k)).ker)) :
    ∀ᶠ p in 𝓝 p₀, ∀ k, Function.Surjective (B (p, k)) ∧
      Function.Surjective ((C (p, k)).toLinearMap.domRestrict (B (p, k)).ker) := by
  let F (z : P × K) := (B z).prod (C z)
  have hstack (z : P × K) : Function.Surjective (F z) ↔
      Function.Surjective (B z) ∧ Function.Surjective ((C z).toLinearMap.domRestrict (B z).ker) :=
    surjective_prod_iff_held_kernel (B z).toLinearMap (C z).toLinearMap
  have hcont (k : K) : ContinuousAt F (p₀, k) :=
    (ContinuousLinearMap.prodₗᵢ (E := S) (F := H) (G := E) ℝ).continuous.continuousAt.comp
      ((hB k).prodMk (hC k))
  have hopen : IsOpen {f : S →L[ℝ] (H × E) | Function.Surjective f} :=
    isOpen_surjective_finite_target
  have hall : ∀ᶠ p in 𝓝 p₀, ∀ k ∈ (univ : Set K), Function.Surjective (F (p, k)) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro k _
    exact (hcont k) (hopen.mem_nhds ((hstack (p₀, k)).mpr (h₀ k)))
  exact hall.mono fun p hp k => (hstack (p, k)).mp (hp k (mem_univ k))

section ActualCompression

variable {Y ι : Type*} [Fintype ι] {q : ℕ}
  (slow : K → Y) (B : ℝ × K → S →L[ℝ] (Fin q → ℝ))
  (row : ℝ × K → ι → S →L[ℝ] ℝ)
  (A₀ : Y → ι → EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] E)
  (angle : K → ι → Real.Angle) (r : ι → Real.Angle → EuclideanSpace ℝ (Fin 4))

/-- Specialize the existing compression to one coefficient field on the
slow base and one phase family on the mark, independent of coupling. -/
abbrev coupledCompression (z : ℝ × K) : (B z).ker →ₗ[ℝ] E :=
  Phase1.compression (V := fun _ : Y => S) (E := fun _ : Y => E)
    (fun w : ℝ × K => slow w.2) (fun w => (B w).toLinearMap)
    (fun w i => (row w i).toLinearMap) A₀ (fun w => angle w.2) r z

/-- Fixed fiber coordinates on a compact chart piece. The elected slow field
`A₀`, the evaluation column and the original angles are identical throughout
the interval. Only the genuine held map and masked rows vary with coupling.
The continuity assumptions are on the individual input families, not on the
conclusion for the restricted map. -/
theorem exists_interval_surjective_same_compression
    (hB : ∀ k, ContinuousAt B (0, k))
    (hrow : ∀ k i, ContinuousAt (fun z : ℝ × K => row z i) (0, k))
    (hvalue : ∀ k i, ContinuousAt
      (fun j : K => A₀ (slow j) i (r i (angle j i))) k)
    (h₀ : ∀ k, Function.Surjective (B (0, k)) ∧ Function.Surjective (coupledCompression slow B row A₀ angle r (0, k))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → ∀ k,
      Function.Surjective (B (ε, k)) ∧ Function.Surjective (coupledCompression slow B row A₀ angle r (ε, k)) := by
  let v (k : K) (i : ι) := A₀ (slow k) i (r i (angle k i))
  let C (z : ℝ × K) : S →L[ℝ] E := ∑ i, (row z i).smulRight (v z.2 i)
  have hC (k : K) : ContinuousAt C (0, k) := by
    apply tendsto_finsetSum Finset.univ
    intro i _
    have hr := (ContinuousLinearMap.smulRightL ℝ S E).continuous.continuousAt.comp (hrow k i)
    have hvk : ContinuousAt (fun j : K => v j i) k := hvalue k i
    have hsnd : ContinuousAt (Prod.snd : ℝ × K → K) (0, k) := continuous_snd.continuousAt
    have hv : ContinuousAt (fun z : ℝ × K => v z.2 i) (0, k) :=
      ContinuousAt.comp' (g := fun j : K => v j i) (f := (Prod.snd : ℝ × K → K))
        (x := (0, k)) hvk hsnd
    exact hr.clm_apply hv
  have hrestrict (z : ℝ × K) :
      (C z).toLinearMap.domRestrict (B z).ker = coupledCompression slow B row A₀ angle r z := by
    ext Q
    simp only [coupledCompression, C, v, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe,
      sum_apply, ContinuousLinearMap.smulRight_apply, Phase1.compression_apply]
  have hinit (k : K) : Function.Surjective (B (0, k)) ∧
      Function.Surjective ((C (0, k)).toLinearMap.domRestrict (B (0, k)).ker) := by
    rw [hrestrict]
    exact h₀ k
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff.mp
    (eventually_surjective_on_held_kernel B C 0 hB hC hinit)
  refine ⟨δ, hδ, ?_⟩
  intro ε hε k
  have hdist : dist ε 0 < δ := by simpa only [Real.dist_eq, sub_zero] using hε
  obtain ⟨hheld, hres⟩ := hgood hdist k
  exact ⟨hheld, (hrestrict (ε, k)) ▸ hres⟩

end ActualCompression

#print axioms isOpen_surjective_finite_target
#print axioms eventually_surjective_on_held_kernel
#print axioms exists_interval_surjective_same_compression

end CriticalEmbedding.Stress
