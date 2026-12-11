import CriticalEmbedding.Coefficients.NativeHeldKernelCharts
import GlobalEmbedding.Paper.SmoothImmersionNormalProjection

/-! # Pullback of the physical weak-frame polar chart to the native marks

The open mark coordinates and the projection window only use the ambient
chart and the immersion. They are available before choosing a finite atlas
or a system of registered readers.
-/

noncomputable section

namespace CriticalEmbedding.SignedPencils.P03

open Set Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open CriticalEmbedding.Coefficients.FlagStarRows
open scoped ContDiff Topology

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ}

local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)
local notation "Marks" => HeldChartMark E (n/20)
local notation "IMark" => 𝓘(ℝ,Marks)
local notation "ISlow" => I.prod 𝓘(ℝ,ℝ)

def nativeOpenSlowPoint (c : M) (a : Marks) : M × ℝ :=
  ((extChartAt I c).symm a.1,a.2.2)

def nativeOpenMarkDomain (c : M) : Set Marks :=
  (Prod.fst : Marks → E) ⁻¹' (extChartAt I c).target

theorem nativeOpenMarkDomain_open (c : M) : IsOpen (nativeOpenMarkDomain (I := I) (n := n) c) :=
  (isOpen_extChartAt_target (I := I) c).preimage continuous_fst

theorem nativeOpenSlowPoint_smooth (c : M) :
    ContMDiffOn IMark ISlow ∞ (nativeOpenSlowPoint (I := I) (n := n) c) (nativeOpenMarkDomain (I := I) (n := n) c) := by
  have hx : ContMDiffOn IMark I ∞ (fun a : Marks => (extChartAt I c).symm a.1) (nativeOpenMarkDomain (I := I) (n := n) c) :=
    (contMDiffOn_extChartAt_symm c).comp contDiff_fst.contMDiff.contMDiffOn (fun _ ha => ha)
  exact hx.prodMk (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn

variable {N : ℕ} (f : M → Eu N)

def nativePhysicalFrameWindow (x₀ : M) : Set M :=
  {x | ‖(normalSpace (I := I) f x).starProjection-(normalSpace (I := I) f x₀).starProjection‖<1}

/-- Pull back the actual polar chart of the carried weak frame, with the
pulse left free. The smooth projection of the immersion makes this a
genuine open set through the original marked point. -/
theorem native_physical_frame_mark_patch
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hi : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (c : M) (a₀ : Marks) (ha₀ : a₀∈nativeOpenMarkDomain (I := I) (n := n) c) :
    let foot := fun a : Marks => (nativeOpenSlowPoint (I := I) (n := n) c a).1
    let W := nativePhysicalFrameWindow (I := I) f (foot a₀)
    let U := nativeOpenMarkDomain (I := I) (n := n) c∩foot ⁻¹' W
    IsOpen U ∧ a₀∈U ∧ ∀ a∈U, foot a∈W := by
  intro foot W U
  let P := fun x : M => (normalSpace (I := I) f x).starProjection
  have hproj : Continuous P :=
    (smooth_immersion_normal_projection (I := I) f hf hi).continuous
  have hW : IsOpen W := by
    change IsOpen {x : M | ‖P x - P (foot a₀)‖ < 1}
    exact isOpen_lt (hproj.sub continuous_const).norm continuous_const
  have hfoot : ContMDiffOn IMark I ∞ foot (nativeOpenMarkDomain (I := I) (n := n) c) :=
    contMDiff_fst.comp_contMDiffOn (nativeOpenSlowPoint_smooth (I := I) (n := n) c)
  refine ⟨hfoot.continuousOn.isOpen_inter_preimage
    (nativeOpenMarkDomain_open (I := I) (n := n) c) hW, ⟨ha₀, ?_⟩, fun _ h => h.2⟩
  change ‖(normalSpace (I := I) f (foot a₀)).starProjection -
    (normalSpace (I := I) f (foot a₀)).starProjection‖<1
  simp

end CriticalEmbedding.SignedPencils.P03
