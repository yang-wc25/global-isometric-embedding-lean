import CriticalEmbedding.Reference.InterfaceDraft
import GlobalEmbedding.Targets.FiniteParameterAvoidance
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# A height embedding into Euclidean space of dimension twice the source dimension plus one

The parameter space is the full vector space of linear maps on a preliminary
Whitney embedding. Its incidence map evaluates the variable linear map on a
smooth family of vectors. Every nonzero vector gives a surjective parameter
derivative. Apply finite-parameter avoidance separately on the product of
the source with itself and on its tangent bundle, then choose a single parameter.
-/

noncomputable section
open Function Set Manifold MeasureTheory Topology Filter
open scoped ContDiff

namespace CriticalEmbedding.Reference

/-- In coordinates on the space of all linear maps, almost every parameter
simultaneously keeps every nonzero member of a smooth family nonzero whenever
the number of output coordinates exceeds the dimension of the parameterizing
manifold. No regularity of the exceptional zero set is needed. -/
theorem ae_linear_projection_avoids_family
    {p k N : ℕ} {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [TopologicalSpace Y] [ChartedSpace V Y]
    [IsManifold 𝓘(ℝ, V) ∞ Y] [SecondCountableTopology Y]
    (e : (Fin p → ℝ) ≃L[ℝ] (E N →L[ℝ] (Fin k → ℝ)))
    (v : Y → E N) (hv : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E N) ∞ v)
    (hdim : Module.finrank ℝ V < k) :
    ∀ᵐ t : (Fin p → ℝ) ∂volume, ∀ y, v y ≠ 0 → e t (v y) ≠ 0 := by
  let D (z : (Fin p → ℝ) × Y) := e z.1 (v z.2)
  let R : Set ((Fin p → ℝ) × Y) := {z | v z.2 ≠ 0 ∧ D z = 0}
  let I := (𝓘(ℝ, Fin p → ℝ)).prod (𝓘(ℝ, V))
  have hD : ContMDiff I 𝓘(ℝ, Fin k → ℝ) ∞ D :=
    (e.toContinuousLinearMap.contMDiff.comp contMDiff_fst).clm_apply (hv.comp contMDiff_snd)
  have hnull : volume (Prod.fst '' R) = 0 := by
    apply GlobalEmbedding.Paper.finite_parameter_avoidance rfl univ isOpen_univ D
      hD.contMDiffOn R (fun z hz ↦ ⟨mem_univ _, hz.2⟩) hdim
    rintro ⟨t, y⟩ ⟨hvy, _⟩
    let j (s : Fin p → ℝ) := (s, y)
    have hj : ContMDiff 𝓘(ℝ, Fin p → ℝ) I ∞ j := contMDiff_id.prodMk contMDiff_const
    let L := (ContinuousLinearMap.apply ℝ (Fin k → ℝ) (v y)).comp e.toContinuousLinearMap
    have hslice : (mfderiv I 𝓘(ℝ, Fin k → ℝ) D (t, y)).comp
        (mfderiv 𝓘(ℝ, Fin p → ℝ) I j t) = L := by
      rw [← mfderiv_comp t (hD.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
      exact L.mfderiv_eq
    have hsurj : Surjective (mfderiv I 𝓘(ℝ, Fin k → ℝ) D (t, y)) := by
      intro w
      change Fin k → ℝ at w
      obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hvy
      let s := e.symm (φ.smulRight w)
      refine ⟨mfderiv 𝓘(ℝ, Fin p → ℝ) I j t s, ?_⟩
      change φ (v y) = 1 at hφ
      apply (DFunLike.congr_fun hslice s).trans
      change (e (e.symm (φ.smulRight (w : Fin k → ℝ)))) (v y) = w
      rw [e.apply_symm_apply]
      change φ (v y) • w = w
      rw [hφ, one_smul]
    rw [LinearMap.range_eq_top.mpr hsurj]
    rw [finrank_top]
    change k ≤ Module.finrank ℝ (Fin k → ℝ)
    simp
  filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht y hy hzero
  exact ht ⟨(t, y), ⟨hy, hzero⟩, rfl⟩

private theorem tangentBundle_secondCountable {n : ℕ} {M : Type*}
    [TopologicalSpace M] [CompactSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] :
    SecondCountableTopology (TangentBundle 𝓘(ℝ, E n) M) := by
  let Z (x : M) : TangentBundle 𝓘(ℝ, E n) M := ⟨x, 0⟩
  obtain ⟨s, hsc, hcover⟩ := countable_cover_nhds_of_sigmaCompact
    (fun x : M ↦ chart_source_mem_nhds (E n) x)
  have : SecondCountableTopology (ModelProd (E n) (E n)) :=
    inferInstanceAs (SecondCountableTopology (E n × E n))
  apply ChartedSpace.secondCountable_of_countable_cover (ModelProd (E n) (E n))
    (s := Z '' s) _ (hsc.image Z)
  apply eq_univ_of_forall
  intro q
  obtain ⟨x, hx, hq⟩ := mem_iUnion₂.mp (hcover.symm ▸ mem_univ q.proj)
  exact mem_iUnion₂.mpr ⟨Z x, mem_image_of_mem _ hx,
    (TangentBundle.mem_chart_source_iff _ _).mpr hq⟩

/-- Every smooth injective immersion into any Euclidean dimension admits a
linear projection into `2n+1` dimensions that remains an injective immersion.
The same linear map avoids both nonzero secants and nonzero tangent vectors. -/
theorem exists_linear_height_projection {n N : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (E n) M]
    [IsManifold 𝓘(ℝ, E n) ∞ M] (f : M → E N)
    (hf : ContMDiff 𝓘(ℝ, E n) 𝓘(ℝ, E N) ∞ f) (hfinj : Injective f)
    (hfderiv : ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) f x)) :
    ∃ A : E N →L[ℝ] E (2 * n + 1), Injective (A ∘ f) ∧
      ∀ x, Injective (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E (2 * n + 1)) (A ∘ f) x) := by
  let k := 2 * n + 1
  let P := E N →L[ℝ] (Fin k → ℝ)
  let p := Module.finrank ℝ P
  let e : (Fin p → ℝ) ≃L[ℝ] P := ContinuousLinearEquiv.ofFinrankEq (by simp [p])
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (E n) M
  have : SecondCountableTopology (TangentBundle 𝓘(ℝ, E n) M) := tangentBundle_secondCountable
  have hdim : Module.finrank ℝ (E n × E n) < k := by simp [k, Module.finrank_prod]; omega
  let sec (xy : M × M) := f xy.1 - f xy.2
  have hprodM : IsManifold ((𝓘(ℝ, E n)).prod 𝓘(ℝ, E n)) ∞ (M × M) := inferInstance
  let : ChartedSpace (E n × E n) (M × M) := prodChartedSpace (E n) M (E n) M
  have : IsManifold 𝓘(ℝ, E n × E n) ∞ (M × M) := by
    rw [modelWithCornersSelf_prod]
    exact hprodM
  have hsec : ContMDiff 𝓘(ℝ, E n × E n) 𝓘(ℝ, E N) ∞ sec := by
    rw [modelWithCornersSelf_prod]
    exact (hf.comp contMDiff_fst).sub (hf.comp contMDiff_snd)
  let vel (q : TangentBundle 𝓘(ℝ, E n) M) := mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) f q.proj q.2
  have htanM : IsManifold (𝓘(ℝ, E n)).tangent ∞ (TangentBundle 𝓘(ℝ, E n) M) := inferInstance
  let : ChartedSpace (E n × E n) (TangentBundle 𝓘(ℝ, E n) M) :=
    inferInstanceAs (ChartedSpace (ModelProd (E n) (E n)) (TangentBundle 𝓘(ℝ, E n) M))
  have : IsManifold 𝓘(ℝ, E n × E n) ∞ (TangentBundle 𝓘(ℝ, E n) M) := by
    rw [modelWithCornersSelf_prod]
    exact htanM
  have hvel : ContMDiff 𝓘(ℝ, E n × E n) 𝓘(ℝ, E N) ∞ vel := by
    rw [modelWithCornersSelf_prod]
    exact (contMDiff_snd_tangentBundle_modelSpace (E N) 𝓘(ℝ, E N)).comp
      (hf.contMDiff_tangentMap (by simp))
  obtain ⟨t, htsec, htvel⟩ := ((ae_linear_projection_avoids_family e sec hsec hdim).and
    (ae_linear_projection_avoids_family e vel hvel hdim)).exists
  let B := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm
  let A := B.toContinuousLinearMap.comp (e t)
  refine ⟨A, ?_, ?_⟩
  · intro x y h
    by_contra hne
    apply htsec (x,y) (sub_ne_zero.mpr (hfinj.ne hne))
    change e t (f x - f y) = 0
    rw [map_sub, sub_eq_zero]
    exact B.injective h
  · intro x
    rw [mfderiv_comp x A.differentiableAt.mdifferentiableAt (hf.mdifferentiableAt (by simp)),
      A.mfderiv_eq]
    intro u v h
    by_contra hne
    have huv : u - v ≠ 0 := sub_ne_zero.mpr hne
    apply htvel ⟨x, u-v⟩
      (fun hzero ↦ huv ((hfderiv x) (hzero.trans (map_zero _).symm)))
    let G : TangentSpace 𝓘(ℝ, E n) x →L[ℝ] (Fin k → ℝ) :=
      (e t).comp (mfderiv 𝓘(ℝ, E n) 𝓘(ℝ, E N) f x)
    exact (map_sub G u v).trans (sub_eq_zero.mpr (B.injective h))

/-- A compact Hausdorff smooth manifold has a smooth embedding of full tangent
rank in the specified height dimension, including empty or disconnected sources. -/
theorem heightExists_of_compact {n : ℕ} {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] :
    Draft.heightExists n M := by
  obtain ⟨N, f, hf, hclosed, hdf⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E n)) (M := M)
  obtain ⟨A, hA, hdA⟩ := exists_linear_height_projection f hf hclosed.injective hdf
  have hAf := A.contMDiff.comp hf
  exact ⟨A ∘ f, hAf, (hAf.continuous.isClosedEmbedding hA).isEmbedding, hdA⟩

end CriticalEmbedding.Reference
