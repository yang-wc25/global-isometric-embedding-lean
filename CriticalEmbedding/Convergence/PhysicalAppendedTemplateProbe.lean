import CriticalEmbedding.Convergence.PhysicalAppendedRawPower

/-! The real template price is taken at the given raw jet, not at the
central jet.  Zero extension is made only outside the Haar sampling
support. The first chart and second chart may have unrelated arities. -/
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


abbrev probeDomain (k : T.centers) : Set ProbeRaw :=
  nativeRawCoverBody (outputOrbitShape (i.shape packet)) (outputOrbitJet (i.jet angular))
    (T.window k) ρ

abbrev probeSheet (k : T.centers) : B := ⟨k.val.val.1,i.subset k.val.property.1⟩

abbrev probeAngular (k : T.centers) (w : ProbeRaw) (a : ℝ)
    (t : NativeMarkSource 96 (T.cell k).d) : StrongDual ℝ Model :=
  let cell := T.cell k
  (T.source k.val).chart (1,cell.angle (w,cell.sectionPoint w + a • t))

/-- The Borel version for the raw event. No extension of the derivative
or of the rank assertion beyond the nominated window is used. -/
def measuredProbe (k : T.centers) (w : ProbeRaw) (a : ℝ) :
    NativeMarkSource 96 (T.cell k).d → StrongDual ℝ Model :=
  (nativeSamplingUnitBall (T.cell k).d).piecewise (T.probeAngular k w a) (fun _ => 0)

theorem probe_continuous (k : T.centers) (w : ProbeRaw) (hw : w ∈ T.probeDomain k)
    (a : ℝ) (ha : 0 < a) (small : a ≤ ρ)
    (unit : L (T.probeSheet k) (T.cell k).d = nativeSamplingUnitBall (T.cell k).d) :
    Measurable (T.measuredProbe k w a) ∧
    ∀ t ∈ nativeSamplingUnitBall (T.cell k).d,
      T.measuredProbe k w a t = (T.source k.val).chart
        (1,(T.cell k).angle (w,(T.cell k).sectionPoint w + a • t)) := by
  let K := nativeSamplingUnitBall (T.cell k).d
  let read := fun t : NativeMarkSource 96 (T.cell k).d =>
    (w,(T.cell k).sectionPoint w + a • t)
  obtain ⟨_,_,cap,_,_,smooth,work⟩ := T.paid k
  obtain ⟨z,hz,hp,hc,hd⟩ := hw
  have bought := (work z hz w.1 hp w.2.1 hc w.2.2 hd
    (outputOrbitStress (i.shape packet) (i.stress packet σ T.null) z : S)
      (by simpa only [sub_self,norm_zero] using T.positive.le)
    (sg z.val.1) (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := bought
  have inside : MapsTo read K (T.cell k).guard := by
    intro t ht
    have ht' : t ∈ L (T.probeSheet k) (T.cell k).d := by rw [unit]; exact ht
    exact (fiber a ha (small.trans cap)).1 ht'
  have reg : Continuous read :=
    continuous_const.prodMk (continuous_const.add (continuous_const.smul continuous_id))
  have cont : ContinuousOn (T.probeAngular k w a) K :=
    (T.source k.val).chart.continuous.comp_continuousOn
      (continuousOn_const.prodMk (smooth.2.2.2.continuousOn.comp reg.continuousOn inside))
  refine ⟨cont.measurable_piecewise continuousOn_const
    (nativeSamplingUnitBall_compact (T.cell k).d).measurableSet,?_⟩
  intro t ht
  simp [measuredProbe, Set.piecewise, ht, probeAngular]

/-- A fixed real basis and the transported Hessian floor are chosen
before the late raw row, radius, and direction. -/
theorem probe_hessian (k : T.centers) (paid : T.QuadraticWindows)
    (unit : L (T.probeSheet k) (T.cell k).d = nativeSamplingUnitBall (T.cell k).d) :
    ∃ β : Basis (Fin n) ℝ (StrongDual ℝ Model),
    ∃ rows : Basis (Fin n) ℝ (T.nominatedShape k).ker,
    ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
    ∀ other : (ℝ × W) ≃L[ℝ] StrongDual ℝ Model, ∀ cap : ℝ, 0 ≤ cap →
    ∃ κ > 0, ∀ transport : StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
    ‖transport.symm.toContinuousLinearMap‖ ≤ cap →
    ∀ w ∈ T.probeDomain k, (rankQBlockA (T.nominatedShape k) w.2.1).IsInvertible ∧
    ∀ a : ℝ, 0 < a → a ≤ ρ → ∀ t ∈ nativeSamplingUnitBall (T.cell k).d,
      let p := fun ξ => (nativeRegisteredPencilMatrix j β
        (fun l => rankQKernelGraph (T.nominatedShape k) w.2.1 (rows l)) ξ).det
      let Q := LinearMap.BilinMap.toQuadraticMap
        (fderiv ℝ (fderiv ℝ p) (T.measuredProbe k w a t)).toLinearMap₁₂
      2*κ ≤ homogeneousCoefficientNorm (Q.comp (other.trans transport).toLinearMap) := by
  obtain ⟨β,rows,price⟩ := T.registered_hessian_prices_transport paid k
  refine ⟨β,rows,?_⟩
  intro W _ _ _ other cap nonneg
  obtain ⟨κ,pos,all⟩ := price other cap nonneg
  refine ⟨κ,pos,?_⟩
  intro transport bound w hw
  obtain ⟨pivot,floor⟩ := all transport bound w hw
  refine ⟨pivot,?_⟩
  intro a ha small t ht
  rw [(T.probe_continuous k w hw a ha small unit).2 t ht]
  exact floor a ha.le small t (by rw [← unit] at ht; exact ht)

theorem probe_directional [FiniteDimensional ℝ A] (k : T.centers)
    (paid : T.QuadraticWindows) (haar : ∀ w d,(μ w d).IsAddHaarMeasure)
    (unit : L (T.probeSheet k) (T.cell k).d = nativeSamplingUnitBall (T.cell k).d)
    (law : μ (T.probeSheet k) (T.cell k).d = volume) :
    ∃ C ε : ℝ, ∃ order : ℕ, 0<C ∧ 0<ε ∧ 0<order ∧
    ∀ w ∈ T.probeDomain k, ∀ a : ℝ, 0 < a → a ≤ ρ →
    ∀ transport : StrongDual ℝ Model ≃L[ℝ] StrongDual ℝ Model,
    ∀ Q : QuadraticForm ℝ (StrongDual ℝ Model),
      homogeneousCoefficientNorm (Q.comp ((T.source k.val).chart.trans transport).toLinearMap)=1 →
    ∀ t : ℝ, 0<t → t<ε →
      volume {z ∈ nativeSamplingUnitBall (T.cell k).d |
        |Q (transport (T.measuredProbe k w a z))| ≤ t} ≤
      ENNReal.ofReal ((a^finrank ℝ (NativeMarkSource 96 (T.cell k).d))⁻¹) *
        ENNReal.ofReal (C*t^((order:ℝ)⁻¹)) := by
  obtain ⟨C,ε,order,cpos,ep,op,price⟩ := T.quadratic_cell_price paid haar k
  refine ⟨C,ε,order,cpos,ep,op,?_⟩
  intro w hw a ha small transport Q normalized t tp inside
  have event := price w hw a ha small (Q.comp transport.toLinearMap) normalized t tp inside
  rw [← law,← unit]
  refine (measure_mono ?_).trans event
  rintro z ⟨hz,h⟩
  have hz' : z ∈ nativeSamplingUnitBall (T.cell k).d := by rw [← unit]; exact hz
  rw [(T.probe_continuous k w hw a ha small unit).2 z hz'] at h
  exact ⟨hz,h⟩

#print axioms probe_continuous
#print axioms probe_hessian
#print axioms probe_directional
end ReferenceOutputRoom.SamplingTemplate
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
