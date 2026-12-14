import CriticalEmbedding.Feedback.HistoryFineReturnMode

/-! # Read either orientation of the same harmonic solve

The affine chart belongs to the letter. Changing its orientation conjugates
the velocity pair in every chart, keeps the real field, and preserves both
the native packet fee and the two supports. -/

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology ComplexConjugate
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open CriticalEmbedding.Phase1
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option backward.isDefEq.respectTransparency false

variable {«ι» M : Type*} {n : ℕ}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
local notation "Pos" => {s : ℝ // 0 < s}
local notation "Letter" => ((ℕ⊕ℕ) →₀ ℤ)

variable (site : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M)
  (phase : (ℕ⊕ℕ) → M → ℝ) (wave : (ℕ⊕ℕ) → ℝ)

def historyOrientedMode (label s : Letter) (p : QuarticModeField n M) :=
  if label = s then p else p.registered_neg_imag

theorem history_fine_return_imaginary (o : «ι») (s : Letter) (p : QuarticModeField n M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ p.imagField) (z : X) :
    let original := historyModeVelocity site phase wave o s p z
    historyModeVelocity site phase wave o (-s) p.registered_neg_imag z =
      (original.1,-original.2) := by
  intro original
  let e := site.chart o
  let live := site.withMaterialPhases phase wave
  have ph : materialIntegerPhase (-s) (live.phase o) (live.wavelength o) z =
      conj (materialIntegerPhase s (live.phase o) (live.wavelength o) z) := by
    simpa only [zero_sub,materialIntegerPhase_zero,mul_one] using
      materialIntegerPhase_sub s 0 (live.phase o) (live.wavelength o) z
  have neg : actualVelocity (I:=IM) (-p.imagField) (e.symm z) =
      -actualVelocity (I:=IM) p.imagField (e.symm z) := by
    have vel : actualVelocity (I:=IM) (fun x => (-1:ℝ) • p.imagField x) (e.symm z) =
        (-1:ℝ) • actualVelocity (I:=IM) p.imagField (e.symm z) :=
      const_smul_mfderiv (smooth.mdifferentiable (by simp) (e.symm z)) (-1:ℝ)
    have eq : (fun x => (-1:ℝ) • p.imagField x) = -p.imagField := by funext x; simp
    rw [eq] at vel
    apply ContinuousLinearMap.ext
    intro u
    simpa using congrArg (fun d => d u) vel
  have comp (f : TangentSpace IM (e.symm z) →L[ℝ] Y) :
      (-f).comp (inverseChartTangent e z) = -(f.comp (inverseChartTangent e z)) := by
    ext
    simp
  dsimp only [original,historyModeVelocity,QuarticModeField.registered_neg_imag]
  rw [ph,← map_inv₀,Complex.conj_re,Complex.conj_im,neg,comp]
  apply Prod.ext <;> dsimp only <;> module

theorem history_fine_return_signed (label s : Letter)
    (orientation : label = s ∨ label = -s) (p : QuarticModeField n M)
    (smooth : ContMDiff IM 𝓘(ℝ,Y) ∞ p.imagField) :
    let P := historyOrientedMode label s p
    P.realField = p.realField ∧ ContMDiff IM 𝓘(ℝ,Y) ∞ P.imagField ∧
    tsupport P.imagField = tsupport p.imagField ∧
    (∀ (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (δ fee : ℝ), z ∈ e.target →
      NativePacketBound e z m δ p.imagField fee → NativePacketBound e z m δ P.imagField fee) ∧
    ∀ (o : «ι») (m : ℕ) (v : Pos) (Ω sample : Set X) (fee : ℝ),
      let row := historyModeVelocity site phase wave o s p
      let paid := historyModeVelocity site phase wave o label P
      IsOpen Ω → sample ⊆ Ω →
      ForcingJet (m+2) v Ω sample (fun z => (row z).1) fee →
      ForcingJet (m+2) v Ω sample (fun z => (row z).2) fee →
      ForcingJet (m+2) v Ω sample (fun z => (paid z).1) fee ∧
      ForcingJet (m+2) v Ω sample (fun z => (paid z).2) fee := by
  dsimp only [historyOrientedMode]
  by_cases same : label = s
  · rw [if_pos same,same]
    exact ⟨rfl,smooth,rfl,fun _ _ _ _ _ _ h => h,
      fun _ _ _ _ _ _ _ _ left right => ⟨left,right⟩⟩
  rw [if_neg same,orientation.resolve_left same]
  refine ⟨rfl,?_,?_,fun _ _ _ _ _ hz h => h.registered_neg hz,?_⟩
  · have zero : ContMDiff IM 𝓘(ℝ,Y) ∞ (fun _ : M => (0:Y)) := contMDiff_const
    have eq : (fun x => (0:Y) - p.imagField x) = -p.imagField := by funext x; simp
    change ContMDiff IM 𝓘(ℝ,Y) ∞ (-p.imagField)
    rw [← eq]
    exact zero.sub smooth
  · change tsupport (-p.imagField) = tsupport p.imagField
    exact congrArg closure (show Function.support (-p.imagField) = Function.support p.imagField by
      ext x; simp [Function.mem_support])
  · intro o m v Ω sample fee op sub left right
    have eq := history_fine_return_imaginary site phase wave o s p smooth
    have re : (fun z => (historyModeVelocity site phase wave o (-s) p.registered_neg_imag z).1) =
        (fun z => (historyModeVelocity site phase wave o s p z).1) :=
      funext fun z => by
        have first := congrArg Prod.fst (eq z)
        exact first
    have im : (fun z => (historyModeVelocity site phase wave o (-s) p.registered_neg_imag z).2) =
        -(fun z => (historyModeVelocity site phase wave o s p z).2) :=
      funext fun z => by
        have second := congrArg Prod.snd (eq z)
        exact second
    rw [re,im]
    exact ⟨left,ForcingJet.neg op sub right⟩

#print axioms historyOrientedMode
#print axioms history_fine_return_imaginary
#print axioms history_fine_return_signed

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
