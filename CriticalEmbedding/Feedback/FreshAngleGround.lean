import CriticalEmbedding.Feedback.FreshCenterFlight
import CriticalEmbedding.Feedback.FreshAngleOrigin

noncomputable section
open Set Function Filter Manifold MeasureTheory Metric GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology BigOperators ENNReal NNReal Matrix ComplexOrder MatrixOrder InnerProductSpace
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.NewBatch09
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open Endpoint.PrimaryGaussianTransport Endpoint.PhysicalSiteSampling
open Matrix
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 180000

variable {n h : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
variable {F : M → CriticalEmbedding.E (criticalDim n)}
  {chart : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {σ : ℝ}
  {N : NormalMeanChart S h F chart σ} {o : CriticalEmbedding.E n}
  {c : KernelAtlasChart N.row (N.row o).ker o}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {κ ν τ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] [Fintype τ]
local notation "X" => CriticalEmbedding.E n
local notation "AmbientY" => CriticalEmbedding.E (criticalDim n)
local notation "ColX" => Fin n → MvPolynomial (Fin n) ℂ
local notation "e₀" => EuclideanSpace.basisFun (Fin n) ℝ
local notation "std" => EuclideanSpace.equiv (Fin n) ℝ


variable {V Θ:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [SecondCountableTopology Θ]
local notation "Pos₀" => {v:ℝ // 0<v}
local notation "T₀" => (((ℝ × (X × V)) × X) × X)

/-- Every centre in the support of the original square has the elected
ordinary history, including boundary points. Off that support the price
is identically zero. The equality is on the whole open receiving domain
and hence accounts for all observed derivatives. -/
theorem fresh_origin_flight
    (law:Measure Θ) [IsFiniteMeasure law]
    (ambient : Module.Basis τ ℝ S) (T:OrdinaryRecursionMaterial N c Z)
    (basis : Module.Basis κ ℝ (N.row o).ker) (probe : Matrix ν κ ℂ)
    (cols : Matrix (Fin n) ν ℂ) (s : ℕ)
    (sub : c.domain ⊆ N.domain) (regular : ContDiffOn ℝ ∞ (F ∘ (chart.symm : X → M)) N.domain)
    (w:Pos₀) (H:X × V→Matrix (Fin n) (Fin n) ℂ) (ξ:X × V→StrongDual ℝ X)
    (fs:List (X × V→ColX)) (i l:Fin n)
    (q:X→Θ→Z)
    (a f:X→ℝ) (sa:ContDiff ℝ ∞ a) (sf:ContDiff ℝ ∞ f) (x₀:X) (t₀:ℝ) (small:0<t₀)
    (support:tsupport a ⊆ closedBall x₀ (t₀/8))
    (P:Set V) (point:Θ→V) (pt:Continuous point) (marked:∀ θ,point θ∈P)
    (O:Set X) (op:IsOpen O) :
    let p:=fun (z:X) (θ:Θ)=>(z,(w:ℝ) • point θ)
    let raw := ratioReceiverEnergy ambient N.stress σ (F ∘ (chart.symm : X → M))
      N.frame (fun _=>ContinuousLinearMap.id ℝ (CriticalEmbedding.E h))
      H ξ fs (fun _=>(w:ℝ)) (fun _=>1) (3*s) i l
    let mark := fun z θ=> N.complexColumnMark z (T.frequency (q z θ)) (T.rightMark (q z θ) 0)
      (T.rightMark (q z θ) 1) (nativeGaussianMass (markHessianForm (T.hessian (q z θ)) std Complex.imCLM))
    let ground:=fun z=>a z^2*f z*∫ θ,N.primaryIntegrand z (mark z θ) (N.stress.symm
      (symmetricSquareProduct X (e₀ i) (e₀ l))) ∂law
    let integral:=fun (b:ℝ) (z:X)=>∫ v,freshCenterFlight raw w w point a f b v z
      ∂((volume:Measure X).prod law)
    (∀ z∈tsupport a, ∀ θ,∃ hq:q z θ∈T.domain, T.center (q z θ)=z ∧
      H (p z θ)=T.hessian (q z θ) ∧ ξ (p z θ)=T.frequency (q z θ) ∧
      fs.map (fun r=>r (p z θ)) = normalizeHistory ((w:ℝ):ℂ)
        (T.history basis probe cols s (q z θ) hq)) →
    ∀ (E:T₀→ℝ) (A γ:ℝ),0 ≤ A → 0 < γ →
      (∀ b : X × V, b.1∈closedBall x₀ (3*(3*t₀/16)/4) → (w:ℝ)⁻¹ • b.2 ∈ P →
        ∀ (h:ℝ) (x Y:X),E =ᶠ[𝓝 (((h,b),x),Y)] raw) →
      (∀ x∈O,∀ b:X × V,∀ Y,ContDiffAt ℝ ∞ E (((0,b),x),Y)) →
      (∀ x∈O,∀ b:X × V,∀ Y,‖E (((0,b),x),Y)‖ ≤ A * Real.exp (-γ*‖Y‖^2)) →
      EqOn (integral 0) ground O ∧
      ∀ x∈O,∀ d:ℝ,∀ k:ℕ,iteratedFDeriv ℝ k (integral d-integral 0) x =
        iteratedFDeriv ℝ k (integral d-ground) x := by
  intro p raw mark ground integral registered E A γ an gp flat smooth paid
  have same:EqOn (integral 0) ground O := by
    intro z hz
    by_cases hit:z∈tsupport a
    · have clean: (fun v:X × Θ=>freshCenterFlight raw w w point a f 0 v z) =
          (fun v=>a z^2*f z*raw (((0,p z v.2),z),v.1)) := by
        funext v
        simp only [freshCenterFlight,zero_mul,zero_smul,sub_zero,p]
      have billed := fresh_center_flight_integrable (b:=(w:ℝ)) small w.property pt marked law sa sf
        support flat an gp (smooth z hz) (paid z hz)
      change (∫ v,freshCenterFlight raw w w point a f 0 v z ∂((volume:Measure X).prod law))=_
      rw [clean] at billed ⊢
      choose onData rows using registered z hit
      exact fresh_origin_integral law ambient T basis probe cols s sub regular z (q z)
        onData (fun θ=>(rows θ).1) w H ξ fs (p z) (fun θ=>(rows θ).2.1)
        (fun θ=>(rows θ).2.2.1) (fun θ=>(rows θ).2.2.2) i l _ billed
    · simp [integral,ground,freshCenterFlight,image_eq_zero_of_notMem_tsupport hit]
  refine ⟨same,?_⟩
  intro x hx d k
  have germ : integral d-integral 0 =ᶠ[𝓝 x] integral d-ground := by
    filter_upwards [op.mem_nhds hx] with z hz
    rw [Pi.sub_apply,Pi.sub_apply,same hz]
  exact (germ.iteratedFDeriv ℝ k).eq_of_nhds

/-- Convert the density paid outside the common angular probability to
the actual projected sheet law. Neither the area nor the gain is repeated. -/
theorem fresh_origin_density (law:Measure Θ) (density:ℝ≥0)
    (gain:ℝ) (gp:0<gain) (a t:ℝ) (f:Θ→ℝ) :
    gain*(a^2*((density:ℝ)*(t/gain))*(∫ θ,f θ ∂law)) =
      a^2*t*(∫ θ,f θ ∂(law.withDensity (fun _=>(density:ℝ≥0∞)))) := by
  rw [withDensity_const,integral_smul_measure,show (density:ℝ≥0∞).toReal=(density:ℝ) by simp,smul_eq_mul]
  field_simp
  <;> ring

/-- Symmetry holds before any averaging or choice of a representative
in a chart. Both rows use exactly the same electrode and phase. -/
theorem fresh_flight_symmetric (law:Measure Θ) (ambient:Module.Basis τ ℝ S)
    (j:S≃ₗ[ℝ]SymmetricSquare X) (scale:ℝ) (B:X→AmbientY) (frame:X→CriticalEmbedding.E h→L[ℝ]AmbientY)
    (strength:X→CriticalEmbedding.E h→L[ℝ]CriticalEmbedding.E h)
    (w:Pos₀) (H:X × V→Matrix (Fin n) (Fin n) ℂ) (ξ:X × V→StrongDual ℝ X)
    (fs:List (X × V→ColX)) (s:ℕ) (i l:Fin n)
    (a f:X→ℝ) (point:Θ→V) (b:ℝ) (x:X) :
    let E₁:=ratioReceiverEnergy ambient j scale B frame strength H ξ fs
      (fun _=>(w:ℝ)) (fun _=>1) (3*s)
    let eval:=fun (u v:Fin n)=>∫ p,freshCenterFlight (E₁ u v) w w point a f b p x
      ∂((volume:Measure X).prod law)
    eval i l = eval l i := by
  intro E₁ eval
  have equal:E₁ i l=E₁ l i:=by
    funext p
    simp only [E₁,ratioReceiverEnergy,mixedSlowEnergy,mul_comm]
  unfold eval
  rw [equal]

#print axioms fresh_origin_density
#print axioms fresh_flight_symmetric
#print axioms fresh_origin_flight
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

