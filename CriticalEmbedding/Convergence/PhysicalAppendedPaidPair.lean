import CriticalEmbedding.Convergence.PhysicalAppendedTemplateProbe

/-! One ordered pair of *different* station/node addresses.  The two
templates share the stress tensor, not their arities or their raw
jets.  The second chart is transported to the first.  The Hessian
basis is frozen before the registered inverse and gain are priced. -/
noncomputable section
open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct NNReal ENNReal
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Module MeasureTheory MeasureTheory.Measure
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence GlobalEmbedding.Offline
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.NewBatch07.Sublevel
open scoped MeasureTheory
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] mixedMarkHaar
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.NewBatch06 GlobalEmbedding.Upgrade CriticalEmbedding.NewBatch01
open MeasuredCluster
open NativeStress GlobalEmbedding.Paper.SymmetricSquareNorms
variable {n h m N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
variable {A S F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Yout" => CriticalEmbedding.E h
local notation "RawOut" => (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)
variable {f : M → CriticalEmbedding.E N} {B : Set A} {mat : A → M}
    {names : Fin h ≃ Fin m ⊕ (Unit ⊕ Fin (N-n))}

namespace ReferenceOutputRoom.SamplingTemplate

variable {i : ReferenceOutputRoom f B mat names}
    {j : S ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n)} {metric : S ≃L[ℝ] StrongDual ℝ S}
    {e : Basis (Fin n) ℝ (CriticalEmbedding.E n)} {packet : A → S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)}
    {angular : A → (CriticalEmbedding.E n) →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)}
    {σ : A → S} {sg : A → ℝ} {μ : B → ∀ d,Measure (NativeMarkSource 96 d)}
    {L : B → ∀ d,Set (NativeMarkSource 96 d)} {ρ : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ L ρ)
local notation "ProbeRaw" => (A × (Yout →L[ℝ] Yout)) ×
  ((S →L[ℝ] Yout) × (Model →L[ℝ] S →L[ℝ] Yout))


variable {i' : ReferenceOutputRoom f B mat names}
    {metric' : S ≃L[ℝ] StrongDual ℝ S}
    {e' : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {packet' : A → S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)}
    {angular' : A → (CriticalEmbedding.E n) →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (m+1) × CriticalEmbedding.E N)}
    {σ' : A → S} {sg' : A → ℝ} {μ' : B → ∀ d,Measure (NativeMarkSource 96 d)}
    {L' : B → ∀ d,Set (NativeMarkSource 96 d)} {ρ' : ℝ}
    (U : ReferenceOutputRoom.SamplingTemplate i' j metric' e' packet' angular' σ' sg' μ' L' ρ')
    (drawing : ∀ k, NativeMarkSource 96 (k+1) ≃L[ℝ] NativeMarkSource 96 k × ℝ)

abbrev probeArity {b : ℕ} (tag : Fin b → T.centers) (l : Fin b) := (T.cell (tag l)).d

/-- At the live bank the measurable extension is equal to the original
frequency at the chosen physical angular and radial coordinate. -/
def probeNode {b : ℕ} (tag : Fin b → T.centers) (l : Fin b) (w : ProbeRaw) (scale : ℝ)
    (z : mixedClusterBody drawing (T.probeArity tag)) : StrongDual ℝ Model :=
  let x := drawing (T.probeArity tag l) (z.val l)
  (1+scale*(x.2+1/2)) • T.measuredProbe (tag l) w scale x.1

theorem probeNode_read {b : ℕ} (tag : Fin b → T.centers) (l : Fin b)
    (w : ProbeRaw) (hw : w ∈ T.probeDomain (tag l)) (scale : ℝ)
    (pos : 0 < scale) (ok : scale ≤ ρ)
    (unit : L (T.probeSheet (tag l)) (T.probeArity tag l) =
      nativeSamplingUnitBall (T.probeArity tag l))
    (z : mixedClusterBody drawing (T.probeArity tag)) :
    let x := drawing (T.probeArity tag l) (z.val l)
    T.probeNode drawing tag l w scale z = (1+scale*(x.2+1/2)) •
      T.probeAngular (tag l) w scale x.1 := by
  intro x
  have hit : x.1 ∈ nativeSamplingUnitBall (T.probeArity tag l) :=
    (show x ∈ (nativeSamplingUnitBall (T.probeArity tag l)) ×ˢ mixedRadialInterval
      from z.property l (mem_univ l)).1
  exact congrArg (fun a : StrongDual ℝ Model => (1+scale*(x.2+1/2)) • a)
    ((T.probe_continuous (tag l) w hw scale pos ok unit).2 _ hit)
#print axioms probeNode_read

theorem mixed_actual_pair [FiniteDimensional ℝ A] {b c : ℕ}
    (first : Fin b → T.centers) (second : Fin c → U.centers)
    (l : Fin b) (r : Fin c) (two : 2 ≤ n)
    (paid : T.QuadraticWindows) (paid' : U.QuadraticWindows)
    (haar : ∀ y d, (μ' y d).IsAddHaarMeasure)
    (unit : L (T.probeSheet (first l)) (T.probeArity first l) =
        nativeSamplingUnitBall (T.probeArity first l))
    (unit' : L' (U.probeSheet (second r)) (U.probeArity second r) =
        nativeSamplingUnitBall (U.probeArity second r))
    (law : μ' (U.probeSheet (second r)) (U.probeArity second r) = volume) :
    ∃ β : Basis (Fin n) ℝ (StrongDual ℝ Model),
    ∃ rows : Basis (Fin n) ℝ (T.nominatedShape (first l)).ker,
    ∃ order : ℕ, 0 < order ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ inverseBound R gain : ℝ, 0 ≤ inverseBound → 0 < R → 0 ≤ gain →
    ∃ angleFee radiusFee : ℝ, 0 ≤ angleFee ∧ 0 ≤ radiusFee ∧
    ∀ stage : ℕ, ∀ K : ℝ, ∀ hk : 0 ≤ K,
    (12*(n:ℝ)+1+finrank ℝ (NativeMarkSource 96 (U.probeArity second r)))*order ≤ K →
    let par := physicalSamplingParameters n stage K hk
    ∀ a : ℝ, 0 < a → a ≤ 1 → a^(par.η/2) < ε →
    R*a^par.β ≤ ρ → R*a^par.β ≤ ρ' →
    ∀ w ∈ T.probeDomain (first l), ∀ y ∈ U.probeDomain (second r),
    ∀ transport : StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
      ‖transport.symm.toContinuousLinearMap‖ ≤ inverseBound →
    let rows' := fun k => rankQKernelGraph (T.nominatedShape (first l)) w.2.1 (rows k)
    let v₁ := T.probeNode drawing first l w (R*a^par.β)
    let v₂ := transport ∘ U.probeNode drawing second r y (R*a^par.β)
    (rankQBlockA (T.nominatedShape (first l)) w.2.1).IsInvertible ∧
    Measurable v₁ ∧ Measurable v₂ ∧
    ∀ c₁ c₂ : ℝ, 1 ≤ |c₁| → a^(2*fourthExitSlope stage) ≤ |c₂| →
    ∀ shift : StrongDual ℝ Model,
    ((mixedClusterHaar drawing (T.probeArity first)).prod
      (mixedClusterHaar drawing (U.probeArity second))).real
      {z | |(nativeRegisteredPencilMatrix j β rows'
        (shift + c₁ • v₁ z.1 + c₂ • v₂ z.2)).det| ≤ gain*a^(par.η+4*fourthExitSlope stage)} ≤
      angleFee*a^((12*(n:ℝ)+1)*par.β) + radiusFee*a^(par.η/(4*(n:ℝ))-2*par.β) := by
  obtain ⟨β,rows,test⟩ := T.probe_hessian (first l) paid unit
  obtain ⟨C,ε,order,cp,ep,op,angularBound⟩ :=
    U.probe_directional (second r) paid' haar unit' law
  refine ⟨β,rows,order,op,ε,ep,?_⟩
  intro inverseBound R gain ib rp gp
  let secondChart := (U.source (second r).val).chart
  obtain ⟨κ,kp,uniform⟩ := test secondChart inverseBound ib
  let m₁ := T.probeArity first l
  let m₂ := U.probeArity second r
  let dim := finrank ℝ (NativeMarkSource 96 m₂)
  let v := (volume : Measure (NativeMarkSource 96 m₁)).real (nativeSamplingUnitBall m₁)
  let u := (volume : Measure (NativeMarkSource 96 m₂)).real (nativeSamplingUnitBall m₂)
  let mass := (mixedClusterRest drawing (T.probeArity first) l).toReal *
    (mixedClusterRest drawing (U.probeArity second) r).toReal
  have mp : 0 ≤ mass := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  let C₀ := bivariateCoefficientLengthConstant n (1+R) (1+R)
  have co : 0 < C₀ := bivariateCoefficientLengthConstant_pos n
    (by linarith : 0 < 1+R) (by linarith : 0 < 1+R)
  have vp : 0 ≤ v := measureReal_nonneg
  have up : 0 ≤ u := measureReal_nonneg
  refine ⟨mass*(v*((R^dim)⁻¹*C)),
    mass*(v*u*(R⁻¹^2*(C₀*gain/κ)^(((2*n:ℕ):ℝ)⁻¹))), by positivity, by positivity,?_⟩
  intro stage K hk invoice par a ap small tested one₀ two₀ w hw y hy transport invCap rows' v₁ v₂
  let scale := R*a^par.β
  have sp : 0 < scale := mul_pos rp (Real.rpow_pos_of_pos ap _)
  let raw₁ := T.measuredProbe (first l) w scale
  let raw₂ := transport ∘ U.measuredProbe (second r) y scale
  have meas₁ : Measurable raw₁ := (T.probe_continuous (first l) w hw scale sp one₀ unit).1
  have meas₂ : Measurable raw₂ := transport.continuous.measurable.comp
    (U.probe_continuous (second r) y hy scale sp two₀ unit').1
  obtain ⟨pivot,lower⟩ := uniform transport invCap w hw
  have radial : Measurable (fun t : ℝ => (1:ℝ)+scale*(t+1/2)) :=
    (show Continuous (fun t : ℝ => (1:ℝ)+scale*(t+1/2)) by fun_prop).measurable
  have freq₁ : Measurable v₁ := by
    have read : Measurable (fun z : mixedClusterBody drawing (T.probeArity first) =>
        drawing m₁ (z.val l)) :=
      (drawing m₁).continuous.measurable.comp ((measurable_pi_apply (X:=fun i => NativeMarkSource 96 (T.probeArity first i+1)) l).comp measurable_subtype_coe)
    exact (radial.comp read.snd).smul (meas₁.comp read.fst)
  have freq₂ : Measurable v₂ := by
    have read : Measurable (fun z : mixedClusterBody drawing (U.probeArity second) =>
        drawing m₂ (z.val r)) :=
      (drawing m₂).continuous.measurable.comp ((measurable_pi_apply (X:=fun i => NativeMarkSource 96 (U.probeArity second i+1)) r).comp measurable_subtype_coe)
    exact transport.continuous.measurable.comp ((radial.comp read.snd).smul ((U.probe_continuous (second r) y hy scale sp two₀ unit').1.comp read.fst))
  refine ⟨pivot,freq₁,freq₂,?_⟩
  intro c₁ c₂ c₃ c₄ shift
  have paidK : (12*(Fintype.card (Fin n):ℝ)+1+finrank ℝ (NativeMarkSource 96 m₂))*order ≤ K := by
    simpa only [Fintype.card_fin] using invoice
  have card : 2 ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using two
  have cost := mixed_registered_power drawing (T.probeArity first) (U.probeArity second) l r
    j β rows' card raw₁ raw₂ meas₁ meas₂ (secondChart.trans transport) (stage:=stage)
    K hk c₁ c₂ ap small rp kp gp c₃ c₄ (ε:=ε) cp.le op paidK
  rw [Fintype.card_fin n] at cost
  have exactFee := (cost tested (angularBound y hy scale sp two₀ transport)
    (lower scale sp one₀)).2.2 shift
  simpa only [v₁,v₂,probeNode,Function.comp_def,raw₁,raw₂,map_smul,
    mixedClusterSheet] using exactFee

#print axioms mixed_actual_pair
end ReferenceOutputRoom.SamplingTemplate
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
