import CriticalEmbedding.Installation.FiniteInstallationFamily
import NormalPolar.Smooth

/-! A strict gap makes the two actual normal spaces isometric. Thus
every manifold derivative in the purchased history keeps the rank of
the initial immersion. The ordinary updates transport all smooth test
vectors, and the pulse update only uses the weighted weak vectors. -/

noncomputable section
open Function Set Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline GlobalEmbedding.NormalPolar
open scoped ContDiff InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Installation Installation.FiniteInstallationFamily

variable {n N m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "V" => CriticalEmbedding.E N
local notation "IV" => 𝓘(ℝ,V)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Equality of dimensions follows from the concrete polar equivalence
of the two orthogonal complements. No lower bound on a derivative of
the next map is assumed. -/
theorem projection_door_injective {F F' : M → V} (gap : ProjectionDoor (n := n) F F')
    (immersive : ∀ x,Injective (mfderiv IM IV F x)) : ∀ x,Injective (mfderiv IM IV F' x) := by
  intro x
  let old := (mvfderiv IM F x).toLinearMap
  let newD := (mvfderiv IM F' x).toLinearMap
  let N₀ := normalSpace (I := IM) F x
  let N₁ := normalSpace (I := IM) F' x
  have normal : Module.finrank ℝ N₀=Module.finrank ℝ N₁ :=
    (actualNormalPolarEquiv N₁ N₀ (gap x)).toLinearEquiv.finrank_eq
  have oldTotal : Module.finrank ℝ old.range+Module.finrank ℝ N₀=Module.finrank ℝ V :=
    old.range.finrank_add_finrank_orthogonal
  have newTotal : Module.finrank ℝ newD.range+Module.finrank ℝ N₁=Module.finrank ℝ V :=
    newD.range.finrank_add_finrank_orthogonal
  have full : Module.finrank ℝ old.range=Module.finrank ℝ (TangentSpace IM x) :=
    LinearMap.finrank_range_of_inj (f := old) ((NormedSpace.fromTangentSpace (F x)).injective.comp (immersive x))
  have balance := newD.finrank_range_add_finrank_ker
  have zero : Module.finrank ℝ newD.ker=0 := by omega
  have mono := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp zero : newD.ker=⊥)
  intro v w same
  exact mono (congrArg (NormedSpace.fromTangentSpace (F' x)) same)

theorem polar_on_smooth {F F' : M → V} (gap : ProjectionDoor (n := n) F F')
    (reg : ContMDiff IM IV ∞ F) (next : ContMDiff IM IV ∞ F') (inj : ∀ x,Injective (mfderiv IM IV F x))
    (v : M → V) (hv : ContMDiff IM IV ∞ v) :
    ContMDiff IM IV ∞ (fun x => normalTransport (n := n) F F' x (v x)) := by
  have left : ContMDiffOn IM 𝓘(ℝ,V →L[ℝ] V) ∞
      (fun x => (normalSpace (I := IM) F' x).starProjection) univ :=
    (smooth_immersion_normal_projection (I := IM) F' next (projection_door_injective gap inj)).contMDiffOn
  have right : ContMDiffOn IM 𝓘(ℝ,V →L[ℝ] V) ∞
      (fun x => (normalSpace (I := IM) F x).starProjection) univ :=
    (smooth_immersion_normal_projection (I := IM) F reg inj).contMDiffOn
  have hT := contMDiffOn_actualPolarOperator IM _ _ univ left right (fun x _ => gap x)
  exact (contMDiffOn_univ.mp hT).clm_apply hv

private theorem circle_on_smooth (a b v : M → V) (θ : M → ℝ)
    (ha : ContMDiff IM IV ∞ a) (hb : ContMDiff IM IV ∞ b) (hv : ContMDiff IM IV ∞ v)
    (hθ : ContMDiff IM IR ∞ θ) :
    ContMDiff IM IV ∞ (fun x => circleRotation (a x) (b x) (θ x) (v x)) := by
  have ca := Real.contDiff_cos.comp_contMDiff hθ
  have sn := Real.contDiff_sin.comp_contMDiff hθ
  have av : ContMDiff IM IR ∞ (fun x => inner ℝ (a x) (v x)) :=
    (contDiff_inner (𝕜 := ℝ)).comp_contMDiff (ha.prodMk_space hv)
  have bv : ContMDiff IM IR ∞ (fun x => inner ℝ (b x) (v x)) :=
    (contDiff_inner (𝕜 := ℝ)).comp_contMDiff (hb.prodMk_space hv)
  exact (hv.add (av.smul (((ca.smul ha).add (sn.smul hb)).sub ha))).add
    (bv.smul (((sn.neg.smul ha).add (ca.smul hb)).sub hb))

def HistoryReadsSmooth (st : State M N) : Prop :=
  ∀ v : M → V,ContMDiff IM IV ∞ v → ContMDiff IM IV ∞ (st.read v)

variable (data : Recipe M m k) (cols : InitialColumns M N m k) (F : M → CriticalEmbedding.E N)
  (r : Fin m → Scale) (slope : Fin m → ℝ) (rp : Scale) (up : ℝ)
local notation "run" => realize (n := n) data cols F r slope rp up

/-- Both the original and the new normal come from the actual stored
state. The pulse slot is included in the rank induction. -/
theorem realized_history_immersions (base : ∀ x,Injective (mfderiv IM IV F x))
    (gap : ∀ j≤m,ProjectionDoor (n := n) ((run) j).F ((run) (j+1)).F) :
    ∀ j≤m+1,∀ x,Injective (mfderiv IM IV ((run) j).F x) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [realize_zero]
    exact base
  | succ j ih =>
    intro bounds
    exact projection_door_injective (gap j (by omega)) (ih (by omega))

/-- Each ordinary update carries arbitrary smooth vector fields smoothly. -/
theorem ordinary_history_smooth_readers (base : ContMDiff IM IV ∞ F)
    (inj : ∀ x,Injective (mfderiv IM IV F x))
    (gap : ∀ j≤m,ProjectionDoor (n := n) ((run) j).F ((run) (j+1)).F)
    (amp : ∀ i,ContMDiff IM IR ∞ (data.amplitude i)) (phase : ∀ i,ContMDiff IM IR ∞ (data.phase i))
    (measured : ∀ i,ContMDiff IM IV ∞ (cols.measured i)) (spare : ContMDiff IM IV ∞ cols.spare)
    (j : ℕ) : j≤m → ContMDiff IM IV ∞ ((run) j).F ∧ HistoryReadsSmooth (n := n) ((run) j) := by
  have immersive := realized_history_immersions data cols F r slope rp up inj gap
  induction j with
  | zero =>
    intro _
    rw [realize_zero]
    exact ⟨base,fun v hv => hv⟩
  | succ j ih =>
    intro hj
    let i : Fin m := ⟨j,by omega⟩
    let st := (run) j
    obtain ⟨hF,read⟩ := ih (by omega)
    have hs := realize_ordinary (n := n) data cols F r slope rp up i
    have next : ContMDiff IM IV ∞ ((run) (j+1)).F := by
      rw [hs]
      exact ordinaryStep_smooth_of_support data cols st i (r i) (slope i) hF
        (fun x _ => (contMDiff_const.mul (amp i)) x) (fun x _ => phase i x)
        (fun x _ => (read (cols.measured i) (measured i)) x) (fun x _ => (read cols.spare spare) x)
    refine ⟨next,?_⟩
    intro v hv
    let θ := fun x => (r i : ℝ)⁻¹*data.phase i x
    let moved := fun x => circleRotation (st.read (cols.measured i) x) (st.read cols.spare x) (θ x) (st.read v x)
    have hmoved : ContMDiff IM IV ∞ moved := circle_on_smooth _ _ _ θ
      (read _ (measured i)) (read _ spare) (read _ hv) (contMDiff_const.mul (phase i))
    have newRead := polar_on_smooth (gap j (by omega)) hF next (immersive j (by omega)) moved hmoved
    rw [hs] at newRead ⊢
    exact newRead

/-- Smoothness of every ordinary position and of the actual pulse
position. The directions in the weak patch family may have no smooth
unweighted global extensions. -/
theorem realized_history_maps_smooth (base : ContMDiff IM IV ∞ F)
    (inj : ∀ x,Injective (mfderiv IM IV F x))
    (gap : ∀ j≤m,ProjectionDoor (n := n) ((run) j).F ((run) (j+1)).F)
    (amp : ∀ i,ContMDiff IM IR ∞ (data.amplitude i)) (phase : ∀ i,ContMDiff IM IR ∞ (data.phase i))
    (measured : ∀ i,ContMDiff IM IV ∞ (cols.measured i)) (spare : ContMDiff IM IV ∞ cols.spare)
    (weight : ∀ i,ContMDiff IM IR ∞ (data.weight i))
    (weak : ∀ i,ContMDiff IM IV ∞ (fun x => data.weight i x • cols.weak i x))
    (pulseAmp : ContMDiff IM IR ∞ data.pulseAmplitude) (pulsePhase : ContMDiff IM IR ∞ data.pulsePhase) :
    ∀ j≤m+1,ContMDiff IM IV ∞ ((run) j).F := by
  have immersive := realized_history_immersions data cols F r slope rp up inj gap
  have ordinary := ordinary_history_smooth_readers data cols F r slope rp up base inj gap amp phase measured spare
  intro j bound
  by_cases isOrd : j≤m
  · exact (ordinary j isOrd).1
  have last : j=m+1 := by omega
  subst j
  let st := (run) m
  obtain ⟨hF,read⟩ := ordinary m le_rfl
  have weighted (i : Fin k) : ContMDiff IM IV ∞ (fun x => data.weight i x • st.read (cols.weak i) x) := by
    have original := read (fun x => data.weight i x • cols.weak i x) (weak i)
    change ContMDiff IM IV ∞ (fun x => st.G x (data.weight i x • cols.weak i x)) at original
    simpa only [State.read,map_smul] using original
  rw [realize_pulse]
  exact pulseStep_smooth data cols st rp up hF (immersive m (by omega)) (read _ spare) weight weighted pulseAmp pulsePhase

#print axioms projection_door_injective
#print axioms realized_history_maps_smooth
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
