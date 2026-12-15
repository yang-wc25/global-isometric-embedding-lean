import CriticalEmbedding.Endpoint.RealizedShapeHistory
import CriticalEmbedding.Coefficients.NativePrefixChartReadings

/-! Normal-frame data on the same installed post-pulse window.
Only the unweighted zeroth-order normal identity is proved here.
No shape, axis or terminal-column tariff is assumed or re-chosen. -/

noncomputable section
open Set Function Filter Manifold GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open scoped Classical BigOperators ContDiff Topology InnerProductSpace NNReal

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Endpoint Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.NativeAccelerationJets
  Installation.DonorGramJets Installation.PulseStageMetricBudget Convergence Convergence.Smoothing

variable {n m k N J q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E N
local notation "IM" => 𝓘(ℝ,X)

variable {Reg Lab Copy Rest : Type*} [Fintype Lab] [Fintype Copy] [Fintype Rest] {d : ℕ}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

/-- Both identities concern the given terminal installation and the actual
complete frame from its seed. In particular the normal plane is not chosen
using the later failed correction. -/
theorem registered_recipe_initial_normals
    (w : Window Reg Lab (Fin m) Copy n d N) {K Ω : Set X}
    {init : MainPacket.Event Lab d → ℝ} (valid : w.Valid J K Ω init)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (recipe : Recipe M m k) (χ : Fin m→M→ℝ)
    (initial : M→Y) (S : ∀ x, CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) initial x)
    (weak : Fin k→M→Y) (width : Fin m→FiniteInstallationFamily.Scale) (p : FiniteInstallationFamily.Scale)
    (e : OpenPartialHomeomorph M X) (he : e∈IsManifold.maximalAtlas IM ∞ M)
    (op : IsOpen Ω) (target : Ω ⊆ e.target)
    (dim : q+n=N) (bounded : ∀ i x, χ i x∈Icc (0:ℝ) 1)
    (bank : InitialColumns M N m k) (height : Fin m → ℝ) (u L B a column cap : ℝ)
    (bankEq : recipeInitialColumns names initial S weak = bank) :
    let data := strengthRecipe recipe χ w.C
    let st := realize (n:=n) data bank initial width height p u
    let physical := (st (m+1)).F ∘ (e.symm : X → M)
    ∀ (ok : bank.Valid (n:=n) data initial)
      (doors : ∀ j≤m,ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
    let frame := realizedRecipeFrame names recipe χ w.C initial S weak width height p u e.symm w.point
      (by change (recipeInitialColumns names initial S weak).Valid (n:=n) data initial
          rw [bankEq]; exact ok)
      (by change ∀ j≤m, ProjectionDoor (n:=n)
            (realize data (recipeInitialColumns names initial S weak) initial width height p u j).F
            (realize data (recipeInitialColumns names initial S weak) initial width height p u (j+1)).F
          rw [bankEq]; exact doors)
    PrefixChartReadings data bank initial e Ω J width p height u L B a column cap →
    w.old=nativePosition physical w.center w.scale →
    ∀ (Fout : M→Y) (offset:Y),
    EqOn (nativePosition (Fout ∘ (e.symm : X→M)) w.center w.scale)
      (fun z => (w.old+w.Z) z-offset) w.domain →
    1≤w.C ∧ ∀ y∈w.domain,
      LinearMap.range (frame.frame y).toLinearMap = firstJetNormal (fderiv ℝ w.old y) ∧
      (∀ i, frame.kind i=.ordinary → 0≤frame.cutoff i y ∧ frame.cutoff i y≤1) ∧
      fderiv ℝ (nativePosition (Fout ∘ (e.symm : X→M)) w.center w.scale) y =
        fderiv ℝ (w.old+w.Z) y := by
  subst bank
  intro data st physical ok doors frame reads old Fout offset centered
  have native := realizedRecipeFrame_native_data names recipe χ w.C initial S weak width height p u e he
    w.center w.scale ok doors
  have chart : ContDiffOn ℝ ∞ physical Ω := reads.post_smooth.congr reads.after.map_eq
  refine ⟨valid.C_ge,?_⟩
  intro y hy
  have inside := valid.material hy
  have point := target inside
  have regular : ContMDiffAt IM 𝓘(ℝ,Y) ∞ (st (m+1)).F (e.symm (w.point y)) := by
    have point' := e.map_target point
    have hit := e.right_inv point
    have localAt : ContMDiffAt IM 𝓘(ℝ,Y) ∞ physical (e (e.symm (w.point y))) :=
      hit.symm ▸ (chart.contDiffAt (op.mem_nhds inside)).contMDiffAt
    apply (localAt.comp _ (contMDiffAt_of_mem_maximalAtlas he point')).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds point'] with z hz
    simp only [physical,Function.comp_apply,e.left_inv hz]
  refine ⟨carriedFrame_range _ _ ?_ (valid.injectiveOld y hy) dim,?_,?_⟩
  · intro v
    rw [old]
    exact native.2.1 y point (regular.mdifferentiableAt (by simp)) v
  · intro i _
    cases h : names i with
    | inl j => simpa [frame,realizedRecipeFrame,recipeTerminalFrame,h] using bounded j (e.symm (w.point y))
    | inr z => simp [frame,realizedRecipeFrame,recipeTerminalFrame,h]
  · exact (centered.eventuallyEq_of_mem (valid.openDomain.mem_nhds hy)).fderiv_eq.trans
      (fderiv_sub_const offset)

#print axioms registered_recipe_initial_normals
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
