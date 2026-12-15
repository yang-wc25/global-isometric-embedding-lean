import CriticalEmbedding.Feedback.FreshBandProjection

noncomputable section
open IsManifold Set Function Metric Filter MeasureTheory Manifold Bundle
  GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators ContDiff Topology NNReal ENNReal Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation Correction.Phase1 Convergence.Smoothing
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Correction.IntegerCarriers CriticalEmbedding.NewBatch09
open CriticalEmbedding.Installation.NativeAccelerationJets CriticalEmbedding.Coefficients.Continuation
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

variable {n stage depth m : ℕ} {idx : Type*} [Fintype idx] [DecidableEq idx]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M] [T2Space M] [CompactSpace M]
local notation "Key₀" => (ℕ ⊕ ℕ)
local notation "Site₀" => MixedPhysicalSite Key₀ idx n M
local notation "Weight₀" => MixedPhysicalWeight Key₀ n M
local notation "X₀" => CriticalEmbedding.E n
local notation "first₀" => ((0:Fin 2).castSucc)
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup


local notation "Pos₀" => {v : ℝ // 0 < v}
local notation "Y₀" => CriticalEmbedding.E (criticalDim n)



open CriticalEmbedding.Endpoint.SpatialGaussianFamily CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary GlobalEmbedding.Continuation
open GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch08 CriticalEmbedding.NewBatch06

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  {k ℓ ord : ℕ}


variable [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
local notation "IM₀" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "IY₀" => 𝓘(ℝ,CriticalEmbedding.E (criticalDim n))

/-- The vertex at the left end is the zero forced input to the marked
vacuum. The selected homogeneous column itself need not vanish. The
right end is the source *after* the final visit. -/
private theorem broad_signed_path {ℓ : ℕ} (w : ℂ) (s : Fin (ℓ + 1) → ℂ)
    (q : Fin ℓ → ℝ) (zero : s 0 = 0)
    (edge : ∀ p : Fin ℓ, q p = (w*(s p.castSucc - s p.succ)).re) :
    (∑ p, q p) = -(w*s (Fin.last ℓ)).re := by
  have tel : (∑ p : Fin ℓ, w*(s p.castSucc-s p.succ)) =
      w*(s 0-s (Fin.last ℓ)) := by
    rw [←Finset.mul_sum,Finset.sum_sub_distrib]
    exact congrArg (fun v : ℂ => w*v) (sub_eq_sub_iff_add_eq_add.mpr
      ((Fin.sum_univ_castSucc s).symm.trans (Fin.sum_univ_succ s)))
  calc
    _ = (∑ p : Fin ℓ, w*(s p.castSucc-s p.succ)).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun p _ => edge p
    _ = _ := by rw [tel,zero,zero_sub,mul_neg,Complex.neg_re]

/-- Consume the signed recurrence on the SAME packet chosen by
`PlacedReturn`. The moving kernel testing vector is pulled back to
the central kernel; replacing the moving projection by the central one
in the strain is not a valid telescoping argument. -/
theorem broad_signed_terminal (site : Site₀) (i : idx)
    (N : NormalMeanChart S k site.reference (site.chart i) site.σ)
    (z center : X₀) (d : Pos₀) {ρ u : ℝ} (pos : 0 < ρ) (thin : ρ ≤ 1) (up : 0 < u)
    (nearby : z ∈ closedBall center (4*u)) (flight : (d:ℝ)*(2/ρ) ≤ u)
    (dom : ball center (8*u) ⊆ N.domain)
    (mk : PolynomialMark (Fin 1) n (criticalDim n)) (trace : BroadTrace n)
    (f f' : M → Y₀) (mass : ℝ) {cG G₀ R₀ R_B F₀ E₀ : ℝ} :
    let e := site.chart i
    let O := ball center (8*u)
    let G := site.reference ∘ (e.symm : X₀ → M)
    let str := fun _ : X₀ => ContinuousLinearMap.id ℝ (CriticalEmbedding.E k)
    let d₀ := registeredPrimaryWidth d
    let χ := historyFineMask ℓ z d ρ
    let carrier := doubleVisitPhase d₀ z mk.frequency
    let row := physicalMaterialShapeRow N.stress site.σ G N.frame str
    PhysicalSourceRowGeometry N.stress site.σ G N.frame str O O d₀ 1 ord
      cG G₀ R₀ R_B F₀ E₀ →
    PlacedReturn (site:=site) (i:=i) N ℓ ρ O z d mk trace f f' →
    ∀ (L : X₀ → S →L[ℝ] S)
      (lifts : ∀ x∈O,∀ t, L x t ∈ (N.row z).ker ∧
        metricKernelProjection (N.metric z) (N.row x) (L x t) =
          metricKernelProjection (N.metric z) (N.row x) t),
    ∀ (bill : SchwartzMap X₀ ((N.row z).ker →L[ℝ] ℂ) → Prop),
    (∀ β A B a b, trace β A B a b →
      let read := fun p y =>
        (ordinaryReturnCovectors z d₀ β carrier (A p) (B p) (a p) (b p) y).1
      ∃ src : Fin (ℓ+1+1) → SchwartzMap X₀ ((N.row z).ker →L[ℝ] ℂ),
        src 0 = 0 ∧ bill (src (Fin.last (ℓ+1))) ∧
        ∀ p : Fin (ℓ+1), ∀ x∈O, ∀ q : (N.row z).ker,
          let y := (d₀:ℝ)⁻¹ • (x-z)
          homogeneousStress N.stress G (fun v => χ p.val v • read p.val v) x
            (metricKernelProjection (N.metric z) (N.row x) q.val) =
            (carrier x*(src p.castSucc y q-src p.succ y q)).re) →
    ∃ dst : SchwartzMap X₀ ((N.row z).ker →L[ℝ] ℂ), bill dst ∧
      ∀ x, ∀ hx : x∈O, ∀ u v : X₀,
        let t := N.stress.symm (symmetricSquareProduct X₀ u v)
        let y := (d₀:ℝ)⁻¹ • (x-z)
        let q : (N.row z).ker := ⟨L x t,(lifts x hx t).1⟩
        quarticPacketComponent e u v
            (linearStrain (I:=IM₀) site.σ site.reference (Real.sqrt mass • f)) x =
          Real.sqrt mass * (2 * -(carrier x * dst y q).re) := by
  intro e O G str d₀ χ carrier row geo placed L lifts bill recurrence
  obtain ⟨β,A,B,a,b,good,eq⟩ :=
    broad_placed_projection site i N z center d pos thin up nearby flight dom
      mk trace f f' mass geo placed
  obtain ⟨src,zero,paid,path⟩ := recurrence β A B a b good
  refine ⟨src (Fin.last (ℓ+1)),paid,?_⟩
  intro x hx u v t y q
  have hq : q.val = L x t := rfl
  have atlas : e∈maximalAtlas IM₀ ∞ M :=
    nativeChart_mem_maximalAtlas (site.atlas.smoothChart i) (site.center i) site.scale
  have regular : ContDiffAt ℝ ∞ G x :=
    ((site.smooth (e.symm x)).comp x
      (contMDiffAt_symm_of_mem_maximalAtlas atlas (N.inside (dom hx)))).contDiffAt
  have same : N.row x = row x := normalChart_physical_shape N x (dom hx) regular
  have pull : metricKernelProjection (N.metric z) (N.row x) q.val =
      metricKernelProjection (N.metric z) (row x) t := by
    rw [hq,(lifts x hx t).2,same]
  refine (eq x hx u v).trans ?_
  apply congrArg (fun r : ℝ => Real.sqrt mass * (2*r))
  refine broad_signed_path (carrier x) (fun p => src p y q) _
    (by change src 0 y q = 0; rw [zero]; rfl) ?_
  intro p
  have pe := path p x hx q
  rw [pull] at pe
  exact pe

#print axioms broad_signed_terminal

end CriticalEmbedding.Feedback.PhysicalBand
end
