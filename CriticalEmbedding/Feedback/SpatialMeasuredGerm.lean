import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly
import CriticalEmbedding.Convergence.PhysicalIntegerPacket

/-! Transfer the measured strain defect of the original field to a
receiving chart. The chart tensor comes from the measured complex
defect. The position derivatives are accounted for separately. -/

noncomputable section
open Set Function Metric Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers CriticalEmbedding.Phase1
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {M idx : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

local notation "Pos" => {v : ℝ // 0 < v}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- The overlap used for the symbols is the whole chart. The open
set for estimating the defect may be much smaller. Both tangent
arguments are pulled back by the actual differential at the sample. -/
theorem QuarticModeGerm.measured_owner
    (V : QuarticModeField n M) (F : M → Y) (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (e ob : OpenPartialHomeomorph M (CriticalEmbedding.E n))
    (he : e ∈ maximalAtlas IM ∞ M) (ho : ob ∈ maximalAtlas IM ∞ M)
    {σ δ T total : ℝ} (w : Pos) (hσ : σ ≠ 0) (pos : 0 < δ) (tiny : δ ≤ 1)
    (ht : 0 ≤ T) (nn : 0 ≤ total)
    (carrier : CriticalEmbedding.E n → ℂ)
    (principal : CriticalEmbedding.E n → CriticalEmbedding.E n → CriticalEmbedding.E n → ℂ)
    (nz : ∀ y, carrier y ≠ 0)
    (err : CriticalEmbedding.E n → ChartForm (CriticalEmbedding.E n))
    {O : Set (CriticalEmbedding.E n)} (opened : IsOpen O)
    (regular : ContDiffOn ℝ ∞ err O)
    (defect : ∀ y ∈ O, ∀ u v, quarticPacketComponent e u v
      (linearStrain (I:=IM) σ F V.realField) y - (carrier y * principal u v y).re = err y u v)
    (k : ℕ) (source : ∀ u v, ForcingJet k w O O (fun y ↦ err y u v) (total*‖u‖*‖v‖))
    (z : CriticalEmbedding.E n) (hz : z ∈ ob.target) (hit : ob.symm z ∈ e.source)
    (sample : e (ob.symm z) ∈ O)
    (transition : ∀ p, 1 ≤ p → p ≤ k+1 →
      ‖iteratedFDeriv ℝ p ((e : M → CriticalEmbedding.E n) ∘ ob.symm) z‖ ≤ T^p)
    (a b : CriticalEmbedding.E n) :
    Nonempty (QuarticModeGerm V F ob a b z k σ δ (w:ℝ)
      ((packetTransportPrice T k * (max 1 ((δ/(w:ℝ))^k) * total))*(‖a‖*‖b‖))
      (observedIntegerCarrier e ob e.target carrier)
      (observedIntegerPrincipal e ob e.target principal a b)) := by
  classical
  have unit (y) : observedIntegerCarrier e ob e.target carrier y ≠ 0 := by
    unfold observedIntegerCarrier
    split
    · exact nz _
    · exact one_ne_zero
  apply QuarticModeGerm.of_strain_defect V F smooth ob a b z k σ δ (w:ℝ) _ _ _
    hσ w.property.ne' unit
  let f := (e : M → CriticalEmbedding.E n) ∘ (ob.symm : CriticalEmbedding.E n → M)
  let U := ob.target ∩ (ob.symm : CriticalEmbedding.E n → M) ⁻¹' e.source
  have openU : IsOpen U := ob.isOpen_inter_preimage_symm e.open_source
  have sf : ContDiffOn ℝ ∞ f U := maximalTransition_contDiffOn he ho
  let P := U ∩ f ⁻¹' O
  have op : IsOpen P := sf.continuousOn.isOpen_inter_preimage openU opened
  have here : z ∈ P := ⟨⟨hz,hit⟩,sample⟩
  have inc : P ⊆ U := inter_subset_left
  have maps : MapsTo f P O := fun _ hy ↦ hy.2
  let pulled := fun y ↦ (err (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)
  have reg := chartForm_pullback_contDiffOn (regular.comp (sf.mono inc) maps)
    (((contDiffOn_infty_iff_fderiv_of_isOpen openU).mp sf).2.mono inc)
  have eq : EqOn (fun y ↦ quarticPacketComponent ob a b (linearStrain (I:=IM) σ F V.realField) y -
      (observedIntegerCarrier e ob e.target carrier y *
        observedIntegerPrincipal e ob e.target principal a b y).re)
      (fun y ↦ pulled y a b) P := by
    intro y hy
    have overlap : y ∈ integerModeSolveOverlap e ob e.target := ⟨hy.1,e.map_source hy.1.2⟩
    have cross := quarticPacketComponent_chart_transition e ob he ho
      (linearStrain (I:=IM) σ F V.realField) y a b hy.1.1 hy.1.2
    change quarticPacketComponent ob a b (linearStrain (I:=IM) σ F V.realField) y =
      quarticPacketComponent e (fderiv ℝ f y a) (fderiv ℝ f y b)
        (linearStrain (I:=IM) σ F V.realField) (f y) at cross
    simp only [observedIntegerCarrier,observedIntegerPrincipal,if_pos overlap,cross]
    exact defect (f y) (maps hy) _ _
  refine ⟨P,op,here,?_,?_⟩
  · exact ((((reg.clm_apply contDiffOn_const).clm_apply contDiffOn_const).congr eq).of_le
      (by simp)) z here
  · rw [eq.iteratedFDerivWithin (𝕜:=ℝ) k here,iteratedFDerivWithin_of_isOpen k op here]
    have ratio : 0 ≤ max 1 ((δ/(w:ℝ))^k) := zero_le_one.trans (le_max_left _ _)
    refine packetTransport_chart_jet opened op f (sf.mono inc) maps err regular z here k
      δ T _ pos tiny ht (mul_nonneg ratio nn) transition ?_ a b
    intro q hq u v
    exact (packetTransport_width_conversion w.2 pos.le
      (mul_nonneg (mul_nonneg nn (norm_nonneg u)) (norm_nonneg v)) hq
      ((source u v).budget.2.2 q hq _ (maps here))).trans_eq (by ring)

#print axioms QuarticModeGerm.measured_owner
end CriticalEmbedding.Convergence
end
