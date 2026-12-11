import CriticalEmbedding.SignedPencils.P03.OriginalSprayGraphBall
import CriticalEmbedding.Stress.ReferenceNormalSprayRankNeighborhood

/-! # Center the next normal sphere spray at the elected coefficient field

The first rotation is selected in the common full-measure set and in the
open ball preserving rank on all compact marks. The second family is the
sphere spray based at that field with its prescribed radii and cutoffs.
-/

noncomputable section
namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module Submodule Manifold MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress
open scoped ContDiff InnerProductSpace MeasureTheory

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Col" n:arg => (Eu 4 →L[ℝ] Eu n)

variable {«ι» E H M EY HY Y Z : Type*} [Fintype «ι»] {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [BoundarylessManifold IM M] [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y]
    [TopologicalSpace Z] [CompactSpace Z]

local notation "Raw" => RealChartSpace (finrank ℝ («ι» → Col N))

private abbrev recenteredSprayAt
    (f : M → Eu N) (π : Y → M) (R χ : «ι» → Y → ℝ)
    (p : Z → Y) (v : Z → «ι» → Fin 2 → Eu 4) (A' : «ι» → Y → Col N) : Prop :=
  let S := fun y => normalSpace (I:=IM) f (π y)
  ∃ hn' : ∀ y j u, A' j y u∈S y,
    (∀ j, ContMDiff IY 𝓘(ℝ,Col N) ∞ (A' j)) ∧
    (∀ y j, (∑ k : Fin 4, ‖A' j y (EuclideanSpace.single k 1)‖^2)=R j y^2) ∧
    (∀ z j, 3≤finrank ℝ (((A' j (p z)).codRestrict (S (p z)) (hn' (p z) j)).toLinearMap.range)) ∧
    let Ψ := referenceNormalSprayGlobalFamily (I:=IM) f π R χ A'
    ∃ hΨ : ∀ q y j u, Ψ q y j u∈S y,
      ContMDiff (𝓘(ℝ,«ι» → Col N).prod IY) 𝓘(ℝ,«ι» → Col N) ∞
        (fun w : («ι» → Col N) × Y => Ψ w.1 w.2) ∧
      (∀ y j, Ψ 0 y j=A' j y) ∧
      (∀ z j k, Ψ 0 (p z) j (v z j k)=A' j (p z) (v z j k)) ∧
      (∀ q y j, (∑ k : Fin 4, ‖Ψ q y j (EuclideanSpace.single k 1)‖^2)=R j y^2) ∧
      ∃ δ>0, ∀ q∈Metric.ball (0 : «ι» → Col N) δ, ∀ z,
        (∀ j, 3≤finrank ℝ (((Ψ q (p z) j).codRestrict (S (p z)) (hΨ q (p z) j)).toLinearMap.range)) ∧
        let readings := fun (b : «ι» → Col N) j k =>
          (⟨Ψ b (p z) j (v z j k),hΨ b (p z) j (v z j k)⟩ : S (p z))
        HasFDerivAt readings (fderiv ℝ readings q) q ∧ Function.Surjective (fderiv ℝ readings q)

/-- Choose the first rotation and produce the actual submersive second
rotation through it. Its value and velocity columns at parameter zero
are the same two columns of the first elected material field. -/
theorem exists_elected_recentered_normal_spray
    (f : M → Eu N) (π : Y → M) (R χ : «ι» → Y → ℝ) (A : «ι» → Y → Col N)
    (hf : ContMDiff IM 𝓘(ℝ,Eu N) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu N) f x))
    (hπ : ContMDiff IY IM ∞ π) (hR : ∀ j y, 0<R j y)
    (hRs : ∀ j, ContMDiff IY 𝓘(ℝ) ∞ (R j)) (hχ : ∀ j, ContMDiff IY 𝓘(ℝ) ∞ (χ j))
    (hA : ∀ j, ContMDiff IY 𝓘(ℝ,Col N) ∞ (A j))
    (hn : ∀ y j v, A j y v ∈ normalSpace (I:=IM) f (π y))
    (henergy : ∀ y j, (∑ k : Fin 4, ‖A j y (EuclideanSpace.single k 1)‖^2)=R j y^2)
    (p : Z → Y) (v : Z → «ι» → Fin 2 → Eu 4) (hp : Continuous p)
    (hv : ∀ j k, Continuous (fun z => v z j k)) (hlin : ∀ z j, LinearIndependent ℝ (v z j))
    (hcut : ∀ z j, χ j (p z)=1)
    (hrank : ∀ z j, 3≤finrank ℝ (((A j (p z)).codRestrict (normalSpace (I:=IM) f (π (p z)))
      (hn (p z) j)).toLinearMap.range))
    (elected : Set Raw) (ρ : ℝ) (hρ : 0<ρ)
    (hae : ∀ᵐ q : Raw, q∈Metric.closedBall (0 : Raw) ρ → q∈elected) :
    let Ω := referenceNormalSprayGlobalFamily (I:=IM) f π R χ A
    let e := originalSprayRawDecode «ι» N
    ∃ θ∈elected, θ∈Metric.ball (0 : Raw) ρ ∧
      let A' := fun j y => Ω (e θ) y j
      recenteredSprayAt (IM:=IM) (IY:=IY) f π R χ p v A' := by
  classical
  intro Ω e
  obtain ⟨smooth,zero,energy,normal,_⟩ := referenceNormalSprayGlobalFamily_spec (I:=IM) (IY:=IY)
    f π R χ A hf hi hπ hR hRs hχ hA hn henergy p v hlin hcut hrank
  obtain ⟨_,r,hr,rank⟩ := referenceNormalSprayGlobalFamily_exists_rank_ball (I:=IM)
    f π R χ A smooth.continuous zero normal (Set.range p) (isCompact_range hp) (by
      rintro _ ⟨z,rfl⟩ j
      exact hrank z j)
  let U : Set Raw := Metric.ball (0 : Raw) ρ ∩ e ⁻¹' Metric.ball (0 : «ι» → Col N) r
  have hU : IsOpen U := Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage e.continuous)
  have h₀ : (0 : Raw)∈U := ⟨Metric.mem_ball_self hρ,
    by
      change e 0 ∈ Metric.ball (0 : «ι» → Col N) r
      rw [map_zero]
      exact Metric.mem_ball_self hr⟩
  obtain ⟨θ,hθ,chooseθ⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae
    (hU.measure_pos volume ⟨0,h₀⟩).ne' (ae_restrict_of_ae hae)
  have chosen : θ∈elected := chooseθ (Metric.ball_subset_closedBall hθ.1)
  refine ⟨θ,chosen,hθ.1,?_⟩
  intro A'
  unfold recenteredSprayAt
  intro S
  let hn' := normal (e θ)
  have sm : ∀ j, ContMDiff IY 𝓘(ℝ,Col N) ∞ (A' j) :=
    fun j => contMDiff_pi_module_iff.1 (smooth.comp (contMDiff_const.prodMk contMDiff_id :
      ContMDiff IY (𝓘(ℝ,«ι» → Col N).prod IY) ∞ (fun y : Y => (e θ,y)))) j
  have en := energy (e θ)
  have rk (z : Z) (j : «ι») : 3≤finrank ℝ (((A' j (p z)).codRestrict (S (p z)) (hn' (p z) j)).toLinearMap.range) :=
    rank (e θ) (by
      have ht : e θ ∈ Metric.ball (0 : «ι» → Col N) r := hθ.2
      simpa only [Metric.mem_ball,dist_zero_right] using ht)
      (p z) ⟨z,rfl⟩ j
  refine ⟨hn',sm,en,rk,?_⟩
  intro Ψ
  obtain ⟨hΨ,hs,hz,he,δ,hδ,all⟩ := referenceNormalSprayGlobalFamily_exists_admissible_ball
    (I:=IM) (IY:=IY) f π R χ A' hf hi hπ hR hRs hχ sm hn' en p v hp hv hlin hcut rk
  refine ⟨hΨ,hs,hz,fun z j k => DFunLike.congr_fun (hz (p z) j) (v z j k),he,δ,hδ,?_⟩
  intro q hq z
  exact ⟨(all q hq).1 (p z) ⟨z,rfl⟩,(all q hq).2 z⟩

end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.exists_elected_recentered_normal_spray
