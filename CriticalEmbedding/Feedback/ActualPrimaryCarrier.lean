import CriticalEmbedding.Coefficients.NativeSmoothedShapeElection

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Filter Function Manifold IsManifold Endpoint Convergence
open scoped Classical ContDiff Topology

variable {n : ℕ} {M L : Type*} [Fintype L] [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [T2Space M]

local notation "X" => CriticalEmbedding.E n
local notation "Letter" => (ℕ⊕ℕ)
local notation "Pos" => {d : ℝ // 0 < d}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The doubled elected letter and the forced solver use the same
carrier throughout the packet body, at the original squared width. -/
theorem registered_actual_primary_carrier
    {site : MixedPhysicalSite Letter L n M} {count : ℕ}
    (src : Fin count → FixedGaussianMaterial site)
    (other : Letter → M → ℝ) (later : Letter → ℝ) (d₀ : Pos)
    (slot : Fin count) (o : L) (c : X) (ξ : StrongDual ℝ X) (V : Set X)
    (sourceEq : (src slot).source = o) (centerEq : (src slot).center = c)
    (frequencyEq : (src slot).frequency = ξ) (home : V ⊆ (src slot).body) :
    let wave := chargedWaveRegister count d₀ later
    let actual := site.withMaterialPhases (chargedPhaseRegister src other) wave
    let key := (Sum.inl slot.val : Letter)
    EqOn (materialIntegerPhase (Finsupp.single key (2:ℤ)) (actual.phase o) (actual.wavelength o))
      (materialIntegerPhase (Finsupp.single () (2:ℤ))
        (fun _ : Unit => fun x => ξ (x-c)) (fun _ : Unit => (d₀:ℝ)^2)) V := by
  intro wave actual key
  have width : actual.wavelength o key = (d₀:ℝ)^2 := by
    change chargedWaveRegister count d₀ later (.inl slot.val) = _
    simp [chargedWaveRegister,slot.isLt]
  have chart : (src slot).chart = site.chart o := congrArg site.chart sourceEq
  intro z hz
  have germ : (src slot).extension.phase ∘ ((src slot).chart.symm : X → M) =ᶠ[𝓝 z]
      fun x => (src slot).frequency (x-(src slot).center) :=
    ((src slot).extension.body_germ (home hz)).symm
  rw [chart,frequencyEq,centerEq] at germ
  have angle : actual.phase o key z = ξ (z-c) := by
    change chargedPhaseRegister src other (.inl slot.val) ((site.chart o).symm z) = _
    simpa only [chargedPhaseRegister,dif_pos slot.isLt,Function.comp_apply] using germ.eq_of_nhds
  have support {T : Type} (a : T) : (Finsupp.single a (2:ℤ)).support = {a} := by
    simp [show (2:ℤ) ≠ 0 by norm_num]
  simp only [materialIntegerPhase,Finsupp.prod,support,Finset.prod_singleton,
    Finsupp.single_eq_same,angle,width]

#print axioms registered_actual_primary_carrier

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
