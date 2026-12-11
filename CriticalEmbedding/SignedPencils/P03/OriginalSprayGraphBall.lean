import CriticalEmbedding.Stress.ReferenceNormalSprayCurrentKernelGraph
import CriticalEmbedding.Stress.ReferenceNormalSprayUniformSubmersion
import CriticalEmbedding.SignedPencils.P03.RegisteredScaleElection

/-! # Original normal-spray graph submersions in the election coordinates

Use the global sphere-preserving spray at each original mark. Its first
reading is contracted with the original held rows and its second reading
is retained in full. A finite-dimensional coordinate change in the raw
rotation variables supplies one closed coordinate ball for all the marks.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.SignedPencils.P03

open Set Filter Topology Module Submodule Manifold MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress
open scoped ContDiff InnerProductSpace

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Col" N:arg => Eu 4 →L[ℝ] Eu N

/-- The inverse of the finite-basis chart on the actual rotation variables. -/
def originalSprayRawDecode («ι» : Type*) [Fintype «ι»] (N : ℕ) :
    RealChartSpace (finrank ℝ («ι» → Col N)) ≃L[ℝ] («ι» → Col N) :=
  (Module.finBasis ℝ («ι» → Col N)).equivFun.toContinuousLinearEquiv.symm

variable {«ι» V E H M EY HY Y Mark : Type*} [Fintype «ι»] {N : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {IM : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
    [BoundarylessManifold IM M] [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
    {IY : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y] [IsManifold IY 1 Y]
    [TopologicalSpace Mark]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The uniform original double-reading theorem supplies the reference
submersion at every invertible pivot of the compact core. The coordinate
radius is chosen before the held rows, right-block pivots or normal
coordinate identifications. -/
theorem original_spray_graph_closed_ball
    (K : Set Mark) (hK : IsCompact K) (f : M → Eu N) (π : Y → M) (R χ : «ι» → Y → ℝ)
    (A : «ι» → Y → Col N) (hf : ContMDiff IM 𝓘(ℝ,Eu N) ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu N) f x))
    (hπ : ContMDiff IY IM ∞ π) (hR : ∀ i y, 0<R i y)
    (hRs : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (R i)) (hχ : ∀ i, ContMDiff IY 𝓘(ℝ) ∞ (χ i))
    (hA : ∀ i, ContMDiff IY 𝓘(ℝ,Col N) ∞ (A i))
    (hn : ∀ y i u, A i y u∈normalSpace (I := IM) f (π y))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (slow : Mark → Y) (r : Mark → «ι» → Fin 2 → Eu 4)
    (hslow : ContinuousOn slow K) (hr : ∀ i k, ContinuousOn (fun z => r z i k) K)
    (hlin : ∀ z∈K, ∀ i, LinearIndependent ℝ (r z i)) (hplateau : ∀ z∈K, ∀ i, χ i (slow z)=1)
    (hrank : ∀ z∈K, ∀ i, 3≤finrank ℝ (((A i (slow z)).codRestrict (normalSpace (I := IM) f (π (slow z)))
      (hn (slow z) i)).toLinearMap.range)) :
    let Ω := referenceNormalSprayGlobalFamily (I := IM) f π R χ A
    ∃ hΩ : ∀ q y i x, Ω q y i x∈normalSpace (I := IM) f (π y), ∃ ρ>0,
      ∀ θ∈Metric.closedBall (0 : RealChartSpace (finrank ℝ («ι» → Col N))) ρ, ∀ z∈K,
      ∀ (coord : normalSpace (I := IM) f (π (slow z)) ≃L[ℝ] V)
        (Z : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
        (row : «ι» → Z →L[ℝ] ℝ), (∀ w : Z, (∀ i, row i w=0) → w=0) →
      let G := fun b i k => coord ⟨Ω (originalSprayRawDecode «ι» N b) (slow z) i (r z i k),hΩ _ _ _ _⟩
      let C := fun b => ∑ i, (row i).smulRight (G b i 0)
      ∀ (B : Z →L[ℝ] V) (hB : Function.Surjective B),
        (supportedKernelRightBlock (supportedRankKernelChartOperator B hB (C θ))).IsInvertible →
        Function.Surjective (fderiv ℝ (fun b => (supportedRankKernelGraph B hB (C b),fun i => G b i 1)) θ) := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro Ω
  obtain ⟨hΩ,ε,hε,hread⟩ := referenceNormalSprayGlobalFamily_exists_ball_surjective_doubleReadings
    (I := IM) (IY := IY) f π R χ A hf hinj hπ hR hRs hχ hA hn henergy
    (fun z : K => slow z) (fun z : K => r z) hslow.restrict (fun i k => (hr i k).restrict)
    (fun z i => hlin z z.property i) (fun z i => hplateau z z.property i) (fun z i => hrank z z.property i)
  let e := originalSprayRawDecode «ι» N
  have hnb : e ⁻¹' Metric.ball (0 : «ι» → Col N) ε ∈ 𝓝 0 :=
    e.continuous.continuousAt.preimage_mem_nhds (by simpa only [map_zero] using Metric.ball_mem_nhds (0 : «ι» → Col N) hε)
  obtain ⟨γ,hγ,hball⟩ := Metric.mem_nhds_iff.mp hnb
  refine ⟨hΩ,γ/2,half_pos hγ,?_⟩
  intro θ hθ z hz coord Z _ _ _ row detect G C B hB hpiv
  have hsmall : θ∈Metric.ball (0 : RealChartSpace (finrank ℝ («ι» → Col N))) γ := Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hθ).trans_lt (half_lt_self hγ))
  have hd := hread (e θ) (hball hsmall) (⟨z,hz⟩ : K)
  obtain ⟨P,hP⟩ := hpiv
  let Gphys := fun (b : «ι» → Col N) (i : «ι») (k : Fin 2) =>
    coord ⟨Ω b (slow z) i (r z i k),hΩ _ _ _ _⟩
  let Cphys := fun b => ∑ i, (row i).smulRight (Gphys b i 0)
  let ψ := fun b => (supportedRankKernelGraph B hB (Cphys b),fun i => Gphys b i 1)
  have hphys : HasFDerivAt ψ (fderiv ℝ ψ (e θ)) (e θ) ∧ Function.Surjective (fderiv ℝ ψ (e θ)) :=
    referenceNormalSprayGlobalFamily_hasSurjectiveFDerivAt_fixedKernelGraph_readings_inCoordinates
      (I := IM) f π R χ A (slow z) (r z) row detect (e θ)
      (fun b i k => hΩ b (slow z) i (r z i k)) coord hd B hB P hP.symm
  have hcomp : HasFDerivAt (fun b => ψ (e b)) ((fderiv ℝ ψ (e θ)).comp e.toContinuousLinearMap) θ :=
    HasFDerivAt.comp (f := (e : RealChartSpace (finrank ℝ («ι» → Col N)) → («ι» → Col N)))
      (g := ψ) θ hphys.1 e.hasFDerivAt
  have hfd : fderiv ℝ (fun b => ψ (e b)) θ = (fderiv ℝ ψ (e θ)).comp e.toContinuousLinearMap :=
    hcomp.fderiv
  change Function.Surjective (fderiv ℝ (fun b => ψ (e b)) θ)
  rw [hfd]
  exact hphys.2.comp e.surjective

end CriticalEmbedding.SignedPencils.P03
