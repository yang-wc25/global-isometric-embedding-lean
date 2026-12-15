import CriticalEmbedding.Feedback.FreshSurdBox

/-! A stage-dependent full angular clearance at the registered surd.
There is no irrationality assertion at a translated draw. -/
noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Installation Correction.Phase1
open Convergence Convergence.Smoothing Endpoint.PrimaryGaussianTransport CriticalEmbedding.Coefficients.Continuation
open scoped Classical ContDiff Topology BigOperators NNReal
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
open Metric GlobalEmbedding.Upgrade CriticalEmbedding.SignedPencils.P04
open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.Elementwise
open Module CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

variable {n h : ℕ} {Fibre : Type} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre]
  [FiniteDimensional ℝ Fibre]

local notation "Model" => CriticalEmbedding.E n
variable {r : ℕ} {A P K κ : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]

local notation "JOut" => CriticalEmbedding.E h
local notation "JRaw" => (A × ((Fibre →L[ℝ] JOut) × (Model →L[ℝ] Fibre →L[ℝ] JOut)))
variable (tensor : Fibre ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)) (metric : Fibre ≃L[ℝ] (StrongDual ℝ Fibre))
  (basis : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  {C₀ : Fibre →L[ℝ] (CriticalEmbedding.E h)} {dC₀ : (CriticalEmbedding.E n) →L[ℝ] Fibre →L[ℝ] (CriticalEmbedding.E h)}
  (src : NativeCubicCenter r tensor metric basis C₀ dC₀ P K κ)
  (cell : NativeMarkedCell r A P (CriticalEmbedding.E n) Fibre (CriticalEmbedding.E h) (Fin n))

private theorem fresh_template_tube (B V : Set A) (cb : IsCompact B)
    (inside : V ⊆ B) {cap : ℝ} (cp : 0 < cap) :
    ∃ I : Set A, IsCompact I ∧ (∀ w ∈ I, ∃ v ∈ V, dist w v ≤ cap) ∧
      ∀ v ∈ V, ∀ w : A, dist w v ≤ cap/2 → w ∈ I := by
  letI : ProperSpace A := FiniteDimensional.proper ℝ A
  let I := (fun p : A × A => p.1 + p.2) ''
    ((closure V) ×ˢ Metric.closedBall (0 : A) (cap/2))
  have cv : IsCompact (closure V) :=
    cb.of_isClosed_subset isClosed_closure (closure_minimal inside cb.isClosed)
  refine ⟨I,(cv.prod (isCompact_closedBall _ _)).image
    (show Continuous (fun p : A × A => p.1 + p.2) from continuous_fst.add continuous_snd),?_,?_⟩
  · rintro _ ⟨⟨x,u⟩,⟨inV,smallU⟩,rfl⟩
    have hu : ‖u‖ ≤ cap/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using smallU
    have dx : dist (x+u) x ≤ cap/2 := by simpa only [dist_eq_norm,add_sub_cancel_left] using hu
    obtain ⟨v,hv,almost⟩ := Metric.mem_closure_iff.mp inV (cap/2) (half_pos cp)
    change dist x v < cap/2 at almost
    exact ⟨v,hv,(dist_triangle (x+u) x v).trans (by linarith)⟩
  · intro v hv w hw
    refine ⟨(v,w-v),⟨subset_closure hv,?_⟩,?_⟩
    · change dist (w-v) 0 ≤ cap/2
      rw [dist_zero_right,← dist_eq_norm]
      exact hw
    · change v + (w-v) = w
      abel

/-- The family of selected live stems need not be closed. A proper
subtube of their nominal row box is nevertheless controlled before
choosing the frozen observer, the state or any price-dependent scales. -/
theorem fresh_surd_template_family
    (L₀ : Set (NativeMarkSource r cell.d)) (μ : Measure (NativeMarkSource r cell.d))
    (B V : Set JRaw) (cb : IsCompact B)
    (inside : V ⊆ B) {cap : ℝ} (cp : 0 < cap) (scale : cap ≤ cell.scale)
    (cl : IsCompact L₀)
    (paid : ∀ v ∈ V, ∀ w : JRaw, dist w v ≤ cap →
      cell.works tensor metric basis src μ L₀ w)
    (s : ℕ) (R σ : ℝ) (rp : 0 < R) (sp : 0 < σ) :
    let f := freshCellRate tensor metric basis src cell
    ∃ h₀ > (0:ℝ), ∃ floor > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) h₀,
      ∀ u ∈ Icc (0:ℝ) (R*a^σ), u ≤ cap ∧
      ∀ v ∈ V, ∀ w : JRaw, dist w v ≤ cap/2 → ∀ θ ∈ L₀,
        ContDiffAt ℝ ∞ f (u • θ,w) ∧
        ∀ i ≤ 3*s+n, ∀ j ≤ 3*s+n,
          floor ≤ |((i:ℝ)+1)*f (u • θ,w) - ((j:ℝ)+1)| := by
  intro f
  obtain ⟨I,ci,left,right⟩ := fresh_template_tube B V cb inside cp
  have works : ∀ w ∈ I, cell.works tensor metric basis src μ L₀ w := by
    intro w hw
    obtain ⟨v,hv,hwv⟩ := left w hw
    exact paid v hv w hwv
  have guard : ∀ w ∈ I, ∀ u ∈ Icc (0:ℝ) cap, ∀ θ ∈ L₀,
      (w,cell.sectionPoint w + u • θ) ∈ cell.guard := by
    intro w hw u hu θ hθ
    have good := works w hw
    by_cases zero : u = 0
    · simpa only [zero,zero_smul,add_zero] using good.1
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := good
      exact (fiber u (lt_of_le_of_ne hu.1 (Ne.symm zero)) (hu.2.trans scale)).1 hθ
  obtain ⟨h₀,hp,δ,dp,buy⟩ := freshCellRate_stage tensor metric basis src cell L₀ μ
    I ci works cap cp cl guard s R σ rp sp
  refine ⟨h₀,hp,δ,dp,?_⟩
  intro a ha u hu
  refine ⟨(buy a ha u hu).1,?_⟩
  intro v hv w hw
  apply (buy a ha u hu).2 w
  exact right v hv w hw

#print axioms fresh_surd_template_family
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
