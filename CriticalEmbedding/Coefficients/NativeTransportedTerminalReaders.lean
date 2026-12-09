import CriticalEmbedding.Coefficients.NativePulseTransportRegularity
import CriticalEmbedding.Endpoint.CarriedTerminalPacket

/-! The final registered axes and the horizontal normal columns are
read by the same realized graph split. Regularity of its two blocks
follows from the physical graph polar and the post-pulse recursion. -/

noncomputable section

open Function Set Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open scoped ContDiff InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Installation Installation.FiniteInstallationFamily Endpoint Reference

variable {n d m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "V" => CriticalEmbedding.E d
local notation "Q" => CriticalEmbedding.E (m+1)
local notation "G" => CriticalEmbedding.E (d+(m+1))
local notation "IV" => 𝓘(ℝ,V)
local notation "IG" => 𝓘(ℝ,G)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (data : Recipe M m k) (f u : M → CriticalEmbedding.E d) (b : M → CriticalEmbedding.E (m+1)) (δ : ℝ)
    (hu : ContMDiff IM IV ∞ u) (hb : ContMDiff IM 𝓘(ℝ,Q) ∞ b)
    (hi : ∀ x,Injective (mfderiv IM IV u x)) (door : ProjectionDoor (n := n) f u)
    (weak : Fin k → M → CriticalEmbedding.E d)
    (mem : ∀ i x,data.weight i x≠0 → weak i x∈normalSpace (I := IM) f x)
    (val : ∀ i x,|data.weight i x|≤1)
    (unitW : ∀ i x,data.weight i x≠0 → inner ℝ (weak i x) (weak i x)=1)
    (r : Fin m → Installation.FiniteInstallationFamily.Scale) (slope : Fin m → ℝ) (rp : Installation.FiniteInstallationFamily.Scale) (up : ℝ)
local notation "init" => referenceGraph u b δ
local notation "cols" => actualGraphColumns data f u b δ hi door weak mem
local notation "rec" => realize (n := n) data cols init r slope rp up
variable (doors : ∀ j≤m,ProjectionDoor (n := n) ((rec) j).F ((rec) (j+1)).F)
local notation "L" => realizedTerminalSplit data f u b δ hu hb hi door weak mem val unitW r slope rp up doors

/-- The vertical block reads each named Gram-root axis. The horizontal
block first transports a smooth reference-normal field from the fixed
reference immersion to the later graph and then through this history. -/
theorem realized_terminal_readers_smooth
    (hf : ContMDiff IM IV ∞ f) (hfI : ∀ x,Injective (mfderiv IM IV f x))
    (amp : ∀ i,ContMDiff IM IR ∞ (data.amplitude i)) (phase : ∀ i,ContMDiff IM IR ∞ (data.phase i))
    (weight : ∀ i,ContMDiff IM IR ∞ (data.weight i))
    (hw : ∀ i,ContMDiff IM IV ∞ (fun x => data.weight i x • weak i x))
    (pulseAmp : ContMDiff IM IR ∞ data.pulseAmplitude) (pulsePhase : ContMDiff IM IR ∞ data.pulsePhase) :
    (∀ j : Fin (m+1),ContMDiff IM IG ∞ (fun x => terminalNamedAxis (L x) j)) ∧
    ∀ v : (x : M) → normalSpace (I := IM) f x,
      ContMDiff IM IV ∞ (fun x => (v x : V)) →
        ContMDiff IM IG ∞ (fun x => terminalWeakReader (L x) (v x)) := by
  have base := contMDiff_referenceGraph hu hb δ
  have baseI (x : M) : Injective (mfderiv IM IG init x) :=
    injective_mfderiv_referenceGraph ((hu x).mdifferentiableAt (by simp))
      ((hb x).mdifferentiableAt (by simp)) (hi x) δ
  have axes := actualHeightColumns_vertical_contMDiff (rfl : d+(m+1)=d+(m+1)) data f u b δ hu hb hi door weak mem
  have weakSmooth (j : Fin k) : ContMDiff IM IG ∞ (fun x => data.weight j x • (cols).weak j x) :=
    contMDiffOn_univ.mp (actualHeightColumns_weighted_weak_contMDiffOn (rfl : d+(m+1)=d+(m+1)) data f u b δ hf hfI hu hi door weak mem
      univ j (hw j).contMDiffOn)
  have valid := actualGraphColumns_valid data f u b δ hu hb hi door weak mem val unitW
  have act := post_pulse_smooth_readers (n := n) data cols init valid rp r slope up
    base baseI doors amp phase axes.1 axes.2
    weight weakSmooth pulseAmp pulsePhase
  constructor
  · intro j
    let v := fun x => principalGraphAxis (actualGraphSlope u b δ hi x) j
    have h := act v (actualPrincipalGraphAxis_contMDiff u b δ hu hb hi j)
    apply contMDiffOn_univ.mp
    apply h.contMDiffOn.congr
    intro x _
    change L x (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) j,
      (0:normalSpace (I := IM) f x))) = ((rec) (m+1)).G x (v x)
    rw [realizedTerminalSplit_apply,map_zero,add_zero,graphVerticalReader_basis]
  · intro v hv
    let T : M → V := fun x => normalTransport (n := n) f u x (v x : V)
    have hT : ContMDiff IM IV ∞ T := polar_on_smooth (n := n) door hf hu hfI (fun x => (v x : V)) hv
    let inc := (graphLeft d (m+1)).toContinuousLinearMap
    have h := act (fun x => inc (T x)) (inc.contDiff.comp_contMDiff hT)
    apply contMDiffOn_univ.mp
    apply h.contMDiffOn.congr
    intro x _
    change L x (WithLp.toLp 2 ((0:Q),v x)) = ((rec) (m+1)).G x (inc (T x))
    rw [realizedTerminalSplit_apply,map_zero,zero_add]
    apply congrArg (((rec) (m+1)).G x)
    apply congrArg (fun y : V => inc y)
    change (actualNormalPolarEquiv (normalSpace (I := IM) u x) (normalSpace (I := IM) f x)
      (door x) (v x) : V) = normalTransport (n := n) f u x (v x : V)
    unfold normalTransport
    rw [←actualNormalPolarEquiv_operator _ _ (door x)]
    simp [ContinuousLinearMap.comp_apply]

#print axioms realized_terminal_readers_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
