import CriticalEmbedding.Coefficients.OriginalFourierPacketColumns
import CriticalEmbedding.Coefficients.NativeMainlineElection
import CriticalEmbedding.Installation.FiniteInstallationFamily
import CriticalEmbedding.Installation.PulseWindowReserve

/-! # The physical pulse coordinate of the original terminal packet

The spare pulse has slow amplitude one. Its coefficient in the held
row is the length of the acceleration in the incoming ordinary state,
at the pulse stage's own phase and width. A pair of bounds chosen from
the finite waveform before the material election covers every such
reading. The terminal harmonics retain their own physical width.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

/-- The bounds are shared by every ambient dimension and every source
point. Their angular margin also applies to the carried minimal rotation. -/
theorem exists_waveform_prices (k : ℕ) :
    ∃ bounds : ℝ × ℝ × ℝ, 0 < bounds.1 ∧ bounds.1 < bounds.2.1 ∧ 0 < bounds.2.2 ∧
      ∀ N (p : CriticalEmbedding.E N) (weight : Fin k → ℝ) (v : Fin k → CriticalEmbedding.E N),
        inner ℝ p p = 1 → (∀ i, |weight i| ≤ 1) →
        (∀ i, weight i ≠ 0 → inner ℝ p (v i) = 0 ∧ inner ℝ (v i) (v i) = 1) →
        ∀ t, let K := PulseWindowAcceleration.acceleration p weight v t
          bounds.1 < ‖K‖ ∧ ‖K‖ < bounds.2.1 ∧ bounds.2.2 ≤ 1 + inner ℝ p K / ‖K‖ := by
  obtain ⟨c,hc,B,_,η,hη,reserve⟩ := PulseWindowReserve.exists_uniform_reserves k
  refine ⟨(c/2,max B c+1,η),half_pos hc,?_,hη,?_⟩
  · have := le_max_right B c
    dsimp only
    linarith
  · intro N p weight v hp hw hv t K
    obtain ⟨hsep,hK,angle⟩ := reserve (CriticalEmbedding.E N) p weight v hp hw hv t
    have lower : c ≤ ‖K‖ := by simpa only [zero_smul,sub_zero] using hsep 0 le_rfl
    exact ⟨(half_lt_self hc).trans_le lower,hK.trans_lt (by linarith [le_max_left B c]),angle⟩

def materialPulseLower (k : ℕ) : ℝ := (exists_waveform_prices k).choose.1
def materialPulseUpper (k : ℕ) : ℝ := (exists_waveform_prices k).choose.2.1
def materialPulseTurn (k : ℕ) : ℝ := (exists_waveform_prices k).choose.2.2

theorem materialPulseInterval (k : ℕ) :
    0 < materialPulseLower k ∧ materialPulseLower k < materialPulseUpper k ∧ 0 < materialPulseTurn k :=
  ⟨(exists_waveform_prices k).choose_spec.1,(exists_waveform_prices k).choose_spec.2.1,
    (exists_waveform_prices k).choose_spec.2.2.1⟩

section History

variable {n N m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]

/-- Normal transport through the preceding stages preserves exactly the
unit and perpendicularity conditions required by the waveform producer. -/
theorem incomingPulse_bounds (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → CriticalEmbedding.E N) (st : State M N)
    (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st) (x : M) (t : ℝ) :
    let K := pulseK data cols st (x,t)
    materialPulseLower k < ‖K‖ ∧ ‖K‖ < materialPulseUpper k ∧
      materialPulseTurn k ≤ 1 + inner ℝ (st.read cols.spare x) K / ‖K‖ := by
  let p := st.read cols.spare x
  let weights (j : Fin k) := data.weight j x
  let v (j : Fin k) := st.read (cols.weak j) x
  have hp : inner ℝ p p = 1 :=
    (carry.inner_eq x _ _ (valid.spare_mem x) (valid.spare_mem x)).trans (valid.spare_inner x)
  have hv (j : Fin k) (hj : weights j ≠ 0) : inner ℝ p (v j)=0 ∧ inner ℝ (v j) (v j)=1 :=
    ⟨(carry.inner_eq x _ _ (valid.spare_mem x) (valid.weak_mem j x hj)).trans (valid.spare_weak j x hj),
     (carry.inner_eq x _ _ (valid.weak_mem j x hj) (valid.weak_mem j x hj)).trans (valid.weak_inner j x hj)⟩
  exact (exists_waveform_prices k).choose_spec.2.2.2 N p weights v hp (fun i => valid.weight_abs i x) hv t

/-- The actual scalar read by the old pulse row, in the interval that
was available before the ordinary widths or the terminal radius. -/
def incomingPulseMark (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → CriticalEmbedding.E N) (st : State M N)
    (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st) (rp : FiniteInstallationFamily.Scale) (x : M) :
    Icc (materialPulseLower k) (materialPulseUpper k) :=
  let t := (rp:ℝ)⁻¹ * data.pulsePhase x
  let h := incomingPulse_bounds data cols F st valid carry x t
  ⟨‖pulseK data cols st (x,t)‖,h.1.le,h.2.1.le⟩

theorem incomingPulseMark_interior (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → CriticalEmbedding.E N) (st : State M N)
    (valid : cols.Valid (n := n) data F) (carry : Carries (n := n) F st) (rp : FiniteInstallationFamily.Scale) (x : M) :
    let t := (rp:ℝ)⁻¹ * data.pulsePhase x
    let p := incomingPulseMark data cols F st valid carry rp x
    p.val ∈ Ioo (materialPulseLower k) (materialPulseUpper k) ∧
      0 < 1 + inner ℝ (st.read cols.spare x) (pulseK data cols st (x,t))/p.val := by
  intro t p
  have h := incomingPulse_bounds data cols F st valid carry x t
  exact ⟨⟨h.1,h.2.1⟩,(materialPulseInterval k).2.2.trans_le h.2.2⟩

/-- Both the interval coordinate and the slow mean are supplied by one
recursive sequence of maps. The mean can be computed before the
ordinary rotations using the initial angular curve. -/
theorem realizedPulse_measurements (data : Recipe M m k) (cols : InitialColumns M N m k)
    (F : M → CriticalEmbedding.E N) (r : Fin m → FiniteInstallationFamily.Scale) (μ : Fin m → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
    (valid : cols.Valid (n := n) data F)
    (doors : ∀ j ≤ m, ProjectionDoor (n := n) (realize (n := n) data cols F r μ rp up j).F
      (realize (n := n) data cols F r μ rp up (j+1)).F) (x : M) :
    let st := realize (n := n) data cols F r μ rp up m
    let carry := realize_carries data cols F r μ rp up valid doors m
    let p := incomingPulseMark data cols F st valid carry rp x
    p.val ∈ Ioo (materialPulseLower k) (materialPulseUpper k) ∧
      (∀ period, PulseCompanion.energy period (fun t => pulseK data cols st (x,t)) =
        PulseCompanion.energy period (fun t => pulseK data cols (start F) (x,t))) := by
  intro st carry p
  exact ⟨(incomingPulseMark_interior data cols F st valid carry rp x).1,
    pulseEnergy_from_initial data cols F st valid carry x⟩

end History

variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance originalPulseMarkedPacketCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : NormedAddCommGroup (SymmetricSquare V) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations V)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))

local notation "target₀" => upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n))
local notation "layout₀" => CoupledQuint.measuring pos «D».name target₀ (paidSiteColor (n := n))
local notation "base₀" => fun (x : M) (i : Fin («D».beforePulse+1)) =>
  restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
local notation "angles₀" s:max x:max => physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) s x

/-- All paid phases and amplitudes used in the recursive installation.
The spare's unit amplitude is prescribed directly in this recipe. -/
def originalPulseRecipe {k : ℕ} (strength : ℝ) (weight : Fin k → M → ℝ) : Recipe M «D».beforePulse k where
  amplitude i := physicalDonorWeight ds target₀ strength i.castSucc
  phase i x := solvedScalarFamily layout₀ ds base₀ ε x i.castSucc
  pulseAmplitude _ := 1
  pulsePhase x := solvedScalarFamily layout₀ ds base₀ ε x (Fin.last «D».beforePulse)
  weight := weight

variable {N k : ℕ} (strength : ℝ) (weight : Fin k → M → ℝ)
local notation "data₀" => originalPulseRecipe «D» raw z m ρ θ ds ε strength weight

/-- The radial factor used by the physical `OldFrame.modelWeight`
at the actual incoming angle; its spare amplitude and its independent
terminal scale are determined by different stages. -/
theorem originalPulseRecipe_radial (cols : InitialColumns M N «D».beforePulse k)
    (F : M → CriticalEmbedding.E N) (st : State M N) (valid : cols.Valid (n := n) data₀ F)
    (carry : Carries (n := n) F st) (rp : FiniteInstallationFamily.Scale) (x : M) :
    let phase := solvedScalarFamily layout₀ ds base₀ ε x (Fin.last «D».beforePulse)
    let p := incomingPulseMark data₀ cols F st valid carry rp x
    (data₀).pulseAmplitude x * ‖pulseK data₀ cols st (x,(rp:ℝ)⁻¹*phase)‖ = p.val ∧
      p.val ∈ Ioo (materialPulseLower k) (materialPulseUpper k) := by
  intro phase p
  exact ⟨one_mul _,(incomingPulseMark_interior data₀ cols F st valid carry rp x).1⟩

/-- Use the ordinary weights and the spare amplitude from the applied
recipe itself. The angular mean is transported from the initial graph. -/
def originalHistoryDebit (cols : InitialColumns M N «D».beforePulse k)
    (F : M → CriticalEmbedding.E N) (ordinaryRatio : Fin «D».beforePulse → ℝ)
    (pulseRatio terminalRatio : ℝ) :=
  nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ordinaryRatio pulseRatio terminalRatio
    (data₀).amplitude (data₀).pulseAmplitude (fun x =>
      PulseCompanion.energy (2*Real.pi) (fun t => pulseK data₀ cols (start F) (x,t)))

variable (cols : InitialColumns M N «D».beforePulse k) (F : M → CriticalEmbedding.E N)
  (radii : Fin «D».beforePulse → FiniteInstallationFamily.Scale) (slopes : Fin «D».beforePulse → ℝ) (rp : FiniteInstallationFamily.Scale) (up : ℝ)
  (valid : cols.Valid (n := n) (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) F)

local notation "steps₀" => realize (n := n) data₀ cols F radii slopes rp up

variable (doors : ∀ j ≤ «D».beforePulse,
  let history := realize (n := n) (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
    cols F radii slopes rp up
  ProjectionDoor (n := n) (history j).F (history (j+1)).F)

local notation "prior₀" => steps₀ «D».beforePulse
local notation "carry₀" => realize_carries data₀ cols F radii slopes rp up valid doors «D».beforePulse
local notation "pulse₀" => incomingPulseMark data₀ cols F prior₀ valid carry₀ rp

variable (ordinaryRatio : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio : ℝ)

local notation "debit₀" => originalHistoryDebit «D» raw z m ρ sf θ d ds ε δ C code strength weight
  cols F ordinaryRatio pulseRatio terminalRatio

include valid doors in
/-- Both coefficients entering the debit at the pulse stage are read
from the same physical recipe and the same angular curve. -/
theorem originalHistoryDebit_pulse (x : M) :
    (debit₀).pulseAmplitude x = 1 ∧
    (debit₀).pulsePhase x = (data₀).pulsePhase x ∧
    (debit₀).pulseEnergy x =
      PulseCompanion.energy (2*Real.pi) (fun t => pulseK data₀ cols prior₀ (x,t)) := by
  exact ⟨rfl,rfl,(pulseEnergy_from_initial data₀ cols F prior₀ valid carry₀ x (2*Real.pi)).symm⟩

/-- The paid diagonal can be evaluated without a separate interval
coordinate. The first phase uses the terminal width for the torus.
The last diagonal uses the angular speed of the previously performed pulse. -/
theorem realizedPulse_installedAcceleration (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (a : NormalCoefficientParameters n) (c : M) (center : Model) (s : FiniteInstallationFamily.Scale) (y v w : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target)
    (place : (r : Model) → Nrm ((extChartAt IM c).symm r) →ₗᵢ[ℝ] CriticalEmbedding.E N)
    (axis : Fin («D».beforePulse+1) → Model → CriticalEmbedding.E N) :
    let inv := (extChartAt IM c).symm
    let r := center+(s:ℝ) • y
    let x := inv r
    let hx : x∈(extChartAt IM c).source := (extChartAt IM c).map_target hy
    let tangent := (chart_tangent_equiv hx).choose.symm
    let Q := stressProductProbe x (tangent v) (tangent w)
    let pulse := pulse₀
    let mark : PaidMark n M (materialPulseLower k) (materialPulseUpper k) := (x,angles₀ s x,pulse x)
    let G := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark
    let B := fun l => (terminalSpray seed inv (pulse ∘ inv) a l r).toLinearMap
    let R := originalFourierResidual «D» raw z sf ds x B mark.2.1
    let T := selectedPacketTable «D» raw z seed inv (pulse ∘ inv) a
    let H := materialChartDebit debit₀ inv
    let p := (data₀).pulseAmplitude x * ‖pulseK data₀ cols prior₀ (x,(rp:ℝ)⁻¹*(data₀).pulsePhase x)‖
    let solved (i : Fin («D».beforePulse+1)) (u : M) := solvedScalarFamily layout₀ ds base₀ ε u i
    let diag (i : Fin («D».beforePulse+1)) := pulseDiagonal (Fin.last «D».beforePulse) p i *
      originalSquare (I := IM) x (mvfderiv IM (solved i) x) Q
    installedAcceleration T H place axis center s y v w + (∑ i, diag i • axis i r) =
      place r (R Q) + ∑ i, G i (tangent v) (tangent w) • axis i r := by
  intro inv r x hx tangent Q pulse mark G B R T H p solved diag
  have h := installedAcceleration_gamma «D» raw z seed sf ds pulse a m ρ θ d δ C code ε
    ordinaryRatio pulseRatio terminalRatio (data₀).amplitude (data₀).pulseAmplitude
    (fun x => PulseCompanion.energy (2*Real.pi) (fun t => pulseK data₀ cols (start F) (x,t)))
    hf c center s y v w hy (pulse x) place axis
  have hp : p = (pulse x).val := one_mul _
  simpa only [diag,hp,solved,T,H,originalHistoryDebit,R,B,G,mark,Q,tangent,hx,x,r,inv] using h

/-- Use the common positive coupling and the original stress geometry
at the physical coordinate read by this history. The statement keeps
the same metric, genuine tangent spaces, raw tuple and receiver code. -/
theorem realizedPulse_originalRanks (b : Basis (Fin n) ℝ Model)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _)) (κ : ℝ)
    (geom : NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g
      (materialPulseLower k) (materialPulseUpper k) δ C code ε κ) (s : FiniteInstallationFamily.Scale) (x : M) :
    let mark : PaidMark n M (materialPulseLower k) (materialPulseUpper k) :=
      (x,angles₀ s x,pulse₀ x)
    let L := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
    Module.finrank ℝ (TangentSpace IM x →L[ℝ] ℝ) = n ∧
      Module.finrank ℝ (originalHeldForms x L) = 2*n-1 ∧ OriginalPencilRanks «D» raw b x L :=
  geom.2.2 _

section HeightGraph

variable (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin k → M → ReferenceAmbient n)
  (hw : ∀ i x, weight i x ≠ 0 → weak i x ∈ normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x) (hw₁ : ∀ i x, |weight i x| ≤ 1)
  (hunit : ∀ i x, weight i x ≠ 0 → inner ℝ (weak i x) (weak i x) = 1)

local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₀ f u height h₀ hi door weak hw
local notation "graphValid" => actualGraphColumns_valid data₀ f u height h₀ hu hh hi door weak hw hw₁ hunit
local notation "graphSteps" => realize (n := n) data₀ graphCols graph₀ radii slopes rp up

variable (gap : ∀ j ≤ «D».beforePulse,
  let recipe := originalPulseRecipe «D» raw z m ρ θ ds ε strength weight
  let columns := actualGraphColumns recipe f u height h₀ hi door weak hw
  let history := realize (n := n) recipe columns (Reference.referenceGraph u height h₀) radii slopes rp up
  ProjectionDoor (n := n) (history j).F (history (j+1)).F)

local notation "graphPulse" => incomingPulseMark data₀ graphCols graph₀ (graphSteps «D».beforePulse)
  graphValid (realize_carries data₀ graphCols graph₀ radii slopes rp up graphValid gap «D».beforePulse) rp
local notation "endState" => graphSteps («D».beforePulse+1)
local notation "endCarry" => realize_carries data₀ graphCols graph₀ radii slopes rp up graphValid gap («D».beforePulse+1)
local notation "graphDebit" => originalHistoryDebit «D» raw z m ρ sf θ d ds ε δ C code strength weight
  graphCols graph₀ ordinaryRatio pulseRatio terminalRatio

/-- First insert the horizontal reference normal in the very graph
built with the elected height. Its image is then carried through the
ordinary maps and the working pulse before the terminal installation. -/
def originalGraphWeakColumn (x : M) : Nrm x →ₗᵢ[ℝ] normalSpace (I := IM) graph₀ x :=
  let T := actualGraphSlope u height h₀ hi x
  let P := horizontalPolarReader f u door x
  let H := graphHorizontalReader («D».beforePulse+1) P
  let S := normalSpace (I := IM) graph₀ x
  let h : ∀ v : Nrm x, H v ∈ S := by
    intro v
    have hv := graphSplitReader_mem T P (WithLp.toLp 2 ((0 : CriticalEmbedding.E («D».beforePulse+1)),v))
    rw [graphSplitReader_parts,map_zero,zero_add] at hv
    have space : S = (Reference.graphTangentPlane T)ᗮ :=
      actualGraphNormal_eq (n := n) (d := 2*n-1) (m := «D».beforePulse) u height h₀ hu hh hi x
    exact (congrArg (fun U : Submodule ℝ (CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))) =>
      H v ∈ U) space).mpr hv
  (H.toLinearMap.codRestrict S h).isometryOfInner (fun v w => H.inner_map_map v w)

set_option maxRecDepth 4096 in
/-- The exact original product identity on the realized finite graph.
The target columns are fixed by both blocks of its actual normal. The
weak placement comes through the horizontal graph polar. Each named
slot, including the last spare, is read from the same post-pulse state. -/
theorem graphPulse_installedAcceleration (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (a : NormalCoefficientParameters n) (c : M) (center : Model) (s : FiniteInstallationFamily.Scale) (y v w : Model)
    (hy : center+(s:ℝ) • y ∈ (extChartAt IM c).target) :
    let inv := (extChartAt IM c).symm
    let r := center+(s:ℝ) • y
    let x := inv r
    let hx : x∈(extChartAt IM c).source := (extChartAt IM c).map_target hy
    let tangent := (chart_tangent_equiv hx).choose.symm
    let Q := stressProductProbe x (tangent v) (tangent w)
    let pulse := graphPulse
    let mark : PaidMark n M (materialPulseLower k) (materialPulseUpper k) := (x,angles₀ s x,pulse x)
    let G := nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark
    let B := fun l => (terminalSpray seed inv (pulse ∘ inv) a l r).toLinearMap
    let R := originalFourierResidual «D» raw z sf ds x B mark.2.1
    let T := selectedPacketTable «D» raw z seed inv (pulse ∘ inv) a
    let H := materialChartDebit graphDebit inv
    let place (b : Model) : Nrm (inv b) →ₗᵢ[ℝ] CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1)) :=
      LinearIsometry.comp (σ₁₂ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) (σ₁₃ := RingHom.id ℝ)
        ((endCarry).normalIsometry (inv b))
        (originalGraphWeakColumn (f := f) «D» u height h₀ hu hh hi door (inv b))
    let axis (i : Fin («D».beforePulse+1)) (b : Model) :=
      (endState).read (Fin.lastCases (graphCols).spare (graphCols).measured i) (inv b)
    let p := (data₀).pulseAmplitude x *
      ‖pulseK data₀ graphCols (graphSteps «D».beforePulse) (x,(rp:ℝ)⁻¹*(data₀).pulsePhase x)‖
    let solved (i : Fin («D».beforePulse+1)) (u : M) := solvedScalarFamily layout₀ ds base₀ ε u i
    let diag (i : Fin («D».beforePulse+1)) := pulseDiagonal (Fin.last «D».beforePulse) p i *
      originalSquare (I := IM) x (mvfderiv IM (solved i) x) Q
    installedAcceleration T H place axis center s y v w + (∑ i, diag i • axis i r) =
      place r (R Q) + ∑ i, G i (tangent v) (tangent w) • axis i r := by
  intro inv r x hx tangent Q pulse mark G B R T H place axis p solved diag
  exact realizedPulse_installedAcceleration «D» raw z seed m ρ sf θ d ds ε δ C code strength weight
    graphCols graph₀ radii slopes rp up graphValid gap ordinaryRatio pulseRatio terminalRatio hf a
    c center s y v w hy place axis

end HeightGraph

include seed in
/-- Four weak material fields and a smooth partition on the actual
horizontal reference. The nonzero column patches cover the whole
source by the exact coefficient energy identity. Only the weighted
unit fields must extend smoothly through the zero sets. -/
theorem referencePulse_materials :
    ∃ (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n),
      (∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight j)) ∧
      (∀ j x, 0 ≤ weight j x ∧ |weight j x| ≤ 1) ∧ (∀ x, ∑ j, weight j x = 1) ∧
      (∀ j x, weak j x ∈ Nrm x) ∧
      (∀ j x, weight j x ≠ 0 → inner ℝ (weak j x) (weak j x) = 1) ∧
      (∀ j, ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ (fun x => weight j x • weak j x)) := by
  classical
  let v (j : Fin 4) (x : M) := seed.columns x (EuclideanSpace.single j (1:ℝ))
  let U (j : Fin 4) := {x : M | 0 < ‖v j x‖}
  have hs (j : Fin 4) : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ (v j) :=
    seed.smooth.clm_apply (contMDiff_const (c := EuclideanSpace.single j (1:ℝ)))
  have opened (j : Fin 4) : IsOpen (U j) := isOpen_lt continuous_const (hs j).continuous.norm
  have cover : (univ : Set M) ⊆ ⋃ j, U j := by
    intro x _
    apply mem_iUnion.mpr
    by_contra h
    have hn (j : Fin 4) : ‖v j x‖ = 0 :=
      le_antisymm (le_of_not_gt (fun hj => h ⟨j,hj⟩)) (norm_nonneg _)
    have he : (∑ j : Fin 4, ‖v j x‖^2) = 1 := seed.energy x
    have hzero : (0:ℝ) = 1 := by simpa [hn] using he
    exact zero_ne_one hzero
  obtain ⟨χ,hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate IM isClosed_univ U opened cover
  let weak (j : Fin 4) (x : M) := ‖v j x‖⁻¹ • v j x
  have total (x : M) : ∑ j, χ j x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using χ.sum_eq_one (mem_univ x)
  have bound (j : Fin 4) (x : M) : |χ j x| ≤ 1 := by
    rw [abs_of_nonneg (χ.nonneg j x),← total x]
    exact Finset.single_le_sum (f := fun i => χ i x) (fun i _ => χ.nonneg i x) (Finset.mem_univ j)
  refine ⟨fun j x => χ j x,weak,fun j => (χ j).contMDiff,fun j x => ⟨χ.nonneg j x,bound j x⟩,
    total,fun j x => (Nrm x).smul_mem _ (seed.normal x _),?_,?_⟩
  · intro j x h
    have hn : 0 < ‖v j x‖ := hχ j (subset_tsupport _ h)
    change inner ℝ (‖v j x‖⁻¹ • v j x) (‖v j x‖⁻¹ • v j x) = 1
    rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn.ne',one_pow]
  · intro j x
    by_cases hx : x ∈ tsupport (χ j : M → ℝ)
    · have hn : 0 < ‖v j x‖ := hχ j hx
      have hnorm : ContMDiffAt IM 𝓘(ℝ,ℝ) ∞ (fun y => ‖v j y‖) x :=
        ContDiffAt.comp_contMDiffAt (f := v j) (g := (norm : ReferenceAmbient n → ℝ)) (x := x)
          (contDiffAt_norm ℝ (norm_pos_iff.mp hn)) (hs j x)
      have hinv : ContMDiffAt IM 𝓘(ℝ,ℝ) ∞ (fun y => ‖v j y‖⁻¹) x :=
        ((contMDiffAt_const (c := (1:ℝ))).div₀ hnorm hn.ne').congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y => by simp [Pi.div_apply, one_div])
      exact ((χ j).contMDiff x).smul (hinv.smul (hs j x))
    · apply (contMDiffAt_const (c := (0 : ReferenceAmbient n))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change χ j y • weak j y = 0
      rw [show χ j y = 0 from hy,zero_smul]

/-- The election uses the waveform interval before any raw parameter,
integer character, receiver code or preterminal scale is selected.
The finite reference construction uses precisely four local modes. -/
theorem exists_original_pulse_mainline (hn : nativeBasicRankThreshold ≤ n)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M → Type _))
    (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) (Nmin : Fin 2 → ℕ) :
    ∃ hpos : 0<n, ∃ «D» : NativeInventory IM M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ U c) ∧
      let hd : Module.finrank ℝ Model = n := finrank_euclideanSpace_fin
      let b := (Module.finBasis ℝ Model).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := IM) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (Incidence.FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          NativeMainlineFiber «D» Nmin f₀ t b g old bank w region (materialPulseLower 4) (materialPulseUpper 4) C := by
  exact exists_native_mainline hn finrank_euclideanSpace_fin g U hU Nmin (materialPulseLower 4) (materialPulseUpper 4)
    (materialPulseInterval 4).1

#print axioms incomingPulse_bounds
#print axioms referencePulse_materials
#print axioms exists_original_pulse_mainline
#print axioms graphPulse_installedAcceleration
#print axioms realizedPulse_originalRanks

end CriticalEmbedding.Coefficients.NativeStress
