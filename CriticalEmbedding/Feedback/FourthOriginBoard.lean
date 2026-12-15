import CriticalEmbedding.Feedback.FreshAngleGround
import CriticalEmbedding.Endpoint.GaussianMaterialCoefficients
import CriticalEmbedding.Convergence.PhysicalMixedFourierRemainder

noncomputable section
open Set Filter MeasureTheory Metric
open scoped BigOperators ContDiff Topology MatrixOrder ComplexOrder
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.Installation
open CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.NewBatch09 CriticalEmbedding.Installation.NativeAccelerationJets
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

section RawColumn
variable {n m : ℕ} {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "X₀" => CriticalEmbedding.E n
local notation "Jₜ" => (((ℝ × Z) × X₀) × X₀)
local notation "Pos₀" => {v : ℝ // 0 < v}


variable {V Θ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ] [SecondCountableTopology Θ]

local notation "T₀" => (((ℝ × (X₀ × Z)) × X₀) × X₀)
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

/-- The zero-width room price comes from the *same* cut-board. No
estimate for a positive-width integral is inferred backwards. -/
theorem fourth_unweighted_column (w : Pos₀)
    {c A : ℝ} (cp : 0 < c) (an : 0 ≤ A)
    (O : Set X₀) (oo : IsOpen O)
    (ν : Measure Θ) [IsFiniteMeasure ν] (point : Θ → Z) (pt : Continuous point)
    {o : X₀} {b : ℝ} {P : Set Z} (marked : ∀ θ, point θ ∈ P)
    (inside : O ⊆ closedBall o (3*(3*(32*b)/16)/4))
    (E E₀ : T₀ → ℝ)
    (plateau : ∀ z : X₀ × Z, z.1 ∈ closedBall o (3*(3*(32*b)/16)/4) → (w:ℝ)⁻¹ • z.2 ∈ P →
      ∀ (h:ℝ) (x Y:X₀), E =ᶠ[𝓝 (((h,z),x),Y)] E₀)
    (regular : ∀ x ∈ O, ∀ h ∈ Icc (0:ℝ) 1, ∀ p : X₀ × Z, ∀ Y : X₀,
      ContDiffAt ℝ ∞ E (((h,p),x),Y))
    (joint : ∀ x ∈ O, ∀ p : X₀ × Z, ∀ h ∈ Icc (0:ℝ) 1, ∀ v : X₀ × Z, ∀ Y : X₀, ∀ i ≤ m,
      ‖iteratedFDeriv ℝ i (freshCenterZoom E w x p) (((h,v),0),Y)‖ ≤ A*Real.exp (-c*‖Y‖^2)) :
    let law := (volume : Measure X₀).prod ν
    let integral := fun z ↦ ∫ p:X₀ × Θ, E₀ (((0,(z,(w:ℝ) • point p.2)),z),p.1) ∂law
    let A₁ := A*Real.exp (1+1/(2*c))
    let c₁ := c/2
    ∀ x∈O, Integrable (fun p:X₀ × Θ ↦ E₀ (((0,(x,(w:ℝ) • point p.2)),x),p.1)) law ∧
    ∀ k ≤ m, (w:ℝ)^k * ‖iteratedFDeriv ℝ k integral x‖ ≤
      A₁ * (∫ Y:X₀, Real.exp (-c₁*‖Y‖^2)) * ν.real univ := by
  intro law integral A₁ c₁ x hx
  let key := fun θ => ((0:X₀),(w:ℝ) • point θ)
  let L := ContinuousLinearMap.inl ℝ X₀ Z
  have ct : Continuous key := continuous_const.prodMk (pt.const_smul _)
  have size : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro y
    change ‖(y,(0:Z))‖ ≤ 1*‖y‖
    simp only [Prod.norm_def,norm_zero,one_mul,max_eq_left (norm_nonneg y),le_refl]
  let rows := freshCenterRow E L key 0 0
  let decay := fun y:X₀ => Real.exp (-c₁*‖y‖^2)
  have wp := w.property
  have prices (p:X₀ × Θ) : ForcingJet m w O O (rows p) (A₁ * decay p.1) := by
    have h₀ : (0:ℝ)∈Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    have sm : ContDiffOn ℝ ∞ (rows p) O := by
      intro z hz
      exact ((fresh_center_row E L key ct 0 0 z 0
        (fun q y => regular z hz 0 h₀ q y)).1 p).contDiffWithinAt
    have basic : A*Real.exp (-c*‖p.1‖^2) ≤ A₁ * decay p.1 := by
      unfold A₁ decay c₁
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
      · exact le_mul_of_one_le_right an (by simpa only [Real.exp_zero] using
          (Real.exp_le_exp.mpr (show (0:ℝ) ≤ 1+1/(2*c) by positivity)))
      · exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    refine ⟨sm,sm.of_le (by simp : (m : ℕ∞ω) ≤ ∞),le_trans (by positivity) basic,?_⟩
    intro k hk z hz
    let t := key p.2 + L z
    let rot := freshCenterZoom E w z t
    let q₀ : T₀ := (((0,0),0),p.1)
    have reg : ContDiffAt ℝ ∞ rot q₀ := by
      let g := fun s : T₀ => (((s.1.1.1,t + (w:ℝ) • s.1.1.2),z + (w:ℝ) • s.1.2),s.2)
      have ok : ContDiffAt ℝ ∞ E (g q₀) := by
        simp only [g,q₀,smul_zero,add_zero]
        exact regular z hz 0 h₀ t p.1
      exact ok.comp q₀ (show ContDiffAt ℝ ∞ g q₀ by unfold g; fun_prop)
    have eq : (fun u:X₀ => rows p (z+(w:ℝ) • u)) =
        fun u => rot ((((0:ℝ),(0:X₀ × Z)+L u),(0:X₀)+u),p.1) := by
      funext u
      simp [rows,freshCenterRow,t,rot,freshCenterZoom,map_add,map_smul,add_assoc]
    rw [← norm_material_dilated_jet (rows p) z w k]
    change ‖iteratedFDeriv ℝ k (fun u:X₀ => rows p (z+(w:ℝ) • u)) 0‖ ≤ _
    rw [eq,fresh_center_movie L rot 0 0 p.1 0 k reg]
    have fd := fresh_center_price L size k (iteratedFDeriv ℝ k rot q₀) 0
    have az : (0:T₀ [×k]→L[ℝ] ℝ).compContinuousLinearMap
        (fun _ => freshCenterTangent L) = 0 := by ext; simp
    rw [az,sub_zero,sub_zero] at fd
    exact fd.trans ((joint z hz t 0 h₀ 0 p.1 k hk).trans basic)
  have bound (p:X₀ × Θ) (z:X₀) (hz:z∈O) (i:ℕ) (hi:i≤m) :
      (w:ℝ)^i * ‖iteratedFDeriv ℝ i (rows p) z‖ ≤ A₁ * decay p.1 :=
    (prices p).budget.2.2 i hi z hz
  have envelope : Integrable (fun p:X₀ × Θ => A₁ * decay p.1) law :=
    ((integrable_floor_gaussian n (half_pos cp)).const_mul _).comp_fst ν
  have purchase : MaterialIntegralRows m w O law rows := {
    openDomain := oo
    regular := ae_of_all _ fun p => (prices p).smooth
    measurable := fun i _ z hz =>
      (fresh_center_row E L key ct 0 0 z i
        (fun q y => regular z hz 0 ⟨le_rfl,zero_le_one⟩ q y)).2.1.aestronglyMeasurable
    envelope := fun _ p => A₁ * decay p.1
    integrable := fun _ _ => envelope
    nonnegative := fun _ _ => ae_of_all _ fun p => by unfold A₁ decay; positivity
    bound := fun i hi => ae_of_all _ fun p z hz => bound p z hz i hi }
  have shift (z:X₀) (hz:z∈O) :
      (fun p:X₀ × Θ ↦ E₀ (((0,(z,(w:ℝ) • point p.2)),z),p.1)) = fun p => rows p z := by
    funext p
    have held := plateau (z,(w:ℝ) • point p.2) (inside hz)
      (by change (w:ℝ)⁻¹ • ((w:ℝ) • point p.2) ∈ P; rw [inv_smul_smul₀ wp.ne']; exact marked p.2) 0 z p.1
    change _ = E (((0,((0:X₀),(w:ℝ) • point p.2)+(z,(0:Z))-L ((0:ℝ) • p.1)),z),p.1)
    simp only [zero_smul,map_zero,sub_zero,show ((0:X₀),(w:ℝ) • point p.2)+(z,(0:Z))=(z,(w:ℝ) • point p.2) from Prod.ext (zero_add _) (add_zero _)]
    exact held.eq_of_nhds.symm
  refine ⟨by rw [shift x hx];exact purchase.value_integrable hx,?_⟩
  intro k hk
  have eq : integral =ᶠ[𝓝 x] fun z => ∫ p, rows p z ∂law := by
    filter_upwards [oo.mem_nhds hx] with z hz
    exact integral_congr_ae (ae_of_all _ (congrFun (shift z hz)))
  rw [(eq.iteratedFDeriv ℝ k).eq_of_nhds,purchase.integral_jet hk hx]
  have norm_eq (v : X₀ [×k]→L[ℝ] ℝ) : ‖(w:ℝ)^k • v‖ = (w:ℝ)^k*‖v‖ := by
    rw [norm_smul,Real.norm_of_nonneg (pow_nonneg wp.le k)]
  rw [← norm_eq,← integral_smul]
  apply (norm_integral_le_of_norm_le envelope
    (ae_of_all _ fun p => by rw [norm_eq]; exact bound p x hx k hk)).trans_eq
  change (∫ p : X₀ × Θ, (fun Y => A₁*decay Y) p.1 ∂(volume : Measure X₀).prod ν) = _
  rw [integral_fun_fst (μ := volume) (ν := ν) (fun Y : X₀ => A₁*decay Y),
    smul_eq_mul,integral_const_mul,mul_comm]

end RawColumn

open Set Function Filter Manifold MeasureTheory Metric GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped Classical ContDiff Topology BigOperators ENNReal NNReal Matrix ComplexOrder MatrixOrder InnerProductSpace
open CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence
open CriticalEmbedding.Convergence.Smoothing CriticalEmbedding.NewBatch09
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open Endpoint.PrimaryGaussianTransport Endpoint.PhysicalSiteSampling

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

/-- This is the measured primary column, before multiplying by a gate
or by any Picard iterate. The market law already includes its coordinate
projection density; in this estimate that density is not multiplied again. -/
theorem fourth_origin_column {J : ℕ}
    (law:Measure Θ) [IsFiniteMeasure law]
    (ambient : Module.Basis τ ℝ S) (T:OrdinaryRecursionMaterial N c Z)
    (basis : Module.Basis κ ℝ (N.row o).ker) (probe : Matrix ν κ ℂ)
    (cols : Matrix (Fin n) ν ℂ) (s : ℕ)
    (sub : c.domain ⊆ N.domain) (regular : ContDiffOn ℝ ∞ (F ∘ (chart.symm : X → M)) N.domain)
    (w:Pos₀) (H:X × V→Matrix (Fin n) (Fin n) ℂ) (ξ:X × V→StrongDual ℝ X)
    (fs:List (X × V→ColX)) (i l:Fin n)
    (q:X→Θ→Z)
    (x₀ : X) (b:ℝ)
    (P:Set V) (point:Θ→V) (pt:Continuous point) (marked:∀ θ,point θ∈P)
    (O:Set X) (op:IsOpen O)
    (inside : O ⊆ closedBall x₀ (3*(3*(32*b)/16)/4))
    (emitted : X → Θ → MeanAngularMark n)
    (finite : ∀ z∈O, Integrable (fun θ => N.primaryIntegrand z (emitted z θ)) law)
    (smooth : ContDiffOn ℝ ∞ (fun z => N.primaryColumn z law (emitted z)) O) :
    let p:=fun (z:X) (θ:Θ)=>(z,(w:ℝ) • point θ)
    let raw := ratioReceiverEnergy ambient N.stress σ (F ∘ (chart.symm : X → M))
      N.frame (fun _=>ContinuousLinearMap.id ℝ (CriticalEmbedding.E h))
      H ξ fs (fun _=>(w:ℝ)) (fun _=>1) (3*s) i l
    let mark := fun z θ=> N.complexColumnMark z (T.frequency (q z θ)) (T.rightMark (q z θ) 0)
      (T.rightMark (q z θ) 1) (nativeGaussianMass (markHessianForm (T.hessian (q z θ)) std Complex.imCLM))
    (∀ z∈O, ∀ θ,∃ hq:q z θ∈T.domain, T.center (q z θ)=z ∧
      H (p z θ)=T.hessian (q z θ) ∧ ξ (p z θ)=T.frequency (q z θ) ∧
      fs.map (fun r=>r (p z θ)) = normalizeHistory ((w:ℝ):ℂ)
        (T.history basis probe cols s (q z θ) hq)) →
    (∀ z∈O, ∀θ,N.primaryIntegrand z (emitted z θ) = N.primaryIntegrand z (mark z θ)) →
    ∀ (E:T₀→ℝ) (A γ:ℝ),0 ≤ A → 0 < γ →
      (∀ t : X × V, t.1∈closedBall x₀ (3*(3*(32*b)/16)/4) → (w:ℝ)⁻¹ • t.2∈P →
        ∀ (h:ℝ) (x Y:X),E =ᶠ[𝓝 (((h,t),x),Y)] raw) →
      (∀ x ∈ O, ∀ h ∈ Icc (0:ℝ) 1, ∀ p : X × V, ∀ Y : X,
        ContDiffAt ℝ ∞ E (((h,p),x),Y)) →
      (∀ x ∈ O, ∀ p : X × V, ∀ h ∈ Icc (0:ℝ) 1, ∀ v : X × V, ∀ Y : X, ∀ r ≤ J,
        ‖iteratedFDeriv ℝ r (freshCenterZoom E w x p) (((h,v),0),Y)‖ ≤ A*Real.exp (-γ*‖Y‖^2)) →
      let slot:=N.stress.symm (symmetricSquareProduct X (e₀ i) (e₀ l))
      let fee := A*Real.exp (1+1/(2*γ)) * (∫ Y:X, Real.exp (-(γ/2)*‖Y‖^2)) * law.real univ
      ForcingJet J w O O (fun z => N.primaryColumn z law (emitted z) slot) fee := by
  intro p raw mark registered same E A γ an gp plateau reg joint slot fee
  let value := fun z => ∫ y:X × Θ, raw (((0,p z y.2),z),y.1) ∂((volume:Measure X).prod law)
  have paid := fourth_unweighted_column (m:=J) w gp an O op law point pt marked inside E raw plateau reg joint
  have eq (z : X) (hz : z∈O) : N.primaryColumn z law (emitted z) slot = value z := by
    choose onData rows using registered z hz
    have bill := (paid z hz).1
    have compare := fresh_origin_integral law ambient T basis probe cols s sub regular z (q z)
      onData (fun θ=>(rows θ).1) w H ξ fs (p z) (fun θ=>(rows θ).2.1)
      (fun θ=>(rows θ).2.2.1) (fun θ=>(rows θ).2.2.2) i l 1
    simp only [one_mul] at compare
    have integralEq : value z = ∫ θ, N.primaryIntegrand z (mark z θ) slot ∂law := compare bill
    rw [integralEq,NormalMeanChart.primaryColumn,ContinuousLinearMap.integral_apply (finite z hz)]
    exact integral_congr_ae (ae_of_all _ fun θ => congrArg (fun f : StrongDual ℝ S => f slot) (same z hz θ))
  have normed : 0 ≤ fee := by
    have h : 0 ≤ ∫ Y:X, Real.exp (-(γ/2)*‖Y‖^2) := integral_nonneg (fun _ => (Real.exp_pos _).le)
    unfold fee
    exact mul_nonneg (mul_nonneg (mul_nonneg an (Real.exp_pos _).le) h) (measureReal_nonneg)
  have sm : ContDiffOn ℝ ∞ (fun z => N.primaryColumn z law (emitted z) slot) O :=
    smooth.clm_apply contDiffOn_const
  refine ⟨sm,sm.of_le (by simp),normed,?_⟩
  intro r hr x hx
  have germ : (fun z => N.primaryColumn z law (emitted z) slot) =ᶠ[𝓝 x] value :=
    Filter.eventually_of_mem (op.mem_nhds hx) eq
  rw [(germ.iteratedFDeriv ℝ r).eq_of_nhds]
  exact (paid x hx).2 r hr

/-- The original law is charged once, and only once. The unmasked
input is taken on the live set from fourth_unweighted_column. No
off-chart or global smoothness of the bare signed strength is needed. -/
theorem fourth_masked_origin
    (law:Measure Θ) [IsFiniteMeasure law]
    (ambient : Module.Basis τ ℝ S) (T:OrdinaryRecursionMaterial N c Z)
    (basis : Module.Basis κ ℝ (N.row o).ker) (probe : Matrix ν κ ℂ)
    (cols : Matrix (Fin n) ν ℂ) (s : ℕ)
    (sub : c.domain ⊆ N.domain) (regular : ContDiffOn ℝ ∞ (F ∘ (chart.symm : X → M)) N.domain)
    (w:Pos₀) (H:X × V→Matrix (Fin n) (Fin n) ℂ) (ξ:X × V→StrongDual ℝ X)
    (fs:List (X × V→ColX)) (i l:Fin n)
    (q:X→Θ→Z)
    (point:Θ→V) (emitted : X → Θ → MeanAngularMark n)
    (α f rate₀:X→ℝ) (gain:ℝ) (gp:0<gain) (ρ:ℝ≥0)
    (sameBill:∀z∈tsupport α,f z=(ρ:ℝ)*(rate₀ z/gain)) :
    let p:=fun (z:X) (θ:Θ)=>(z,(w:ℝ) • point θ)
    let raw := ratioReceiverEnergy ambient N.stress σ (F ∘ (chart.symm : X → M))
      N.frame (fun _=>ContinuousLinearMap.id ℝ (CriticalEmbedding.E h))
      H ξ fs (fun _=>(w:ℝ)) (fun _=>1) (3*s) i l
    let mark := fun z θ=> N.complexColumnMark z (T.frequency (q z θ)) (T.rightMark (q z θ) 0)
      (T.rightMark (q z θ) 1) (nativeGaussianMass (markHessianForm (T.hessian (q z θ)) std Complex.imCLM))
    let slot:=N.stress.symm (symmetricSquareProduct X (e₀ i) (e₀ l))
    (∀ z∈tsupport α, ∀ θ,∃ hq:q z θ∈T.domain, T.center (q z θ)=z ∧
      H (p z θ)=T.hessian (q z θ) ∧ ξ (p z θ)=T.frequency (q z θ) ∧
      fs.map (fun r=>r (p z θ)) = normalizeHistory ((w:ℝ):ℂ)
        (T.history basis probe cols s (q z θ) hq)) →
    (∀ z∈tsupport α, ∀θ,N.primaryIntegrand z (emitted z θ) = N.primaryIntegrand z (mark z θ)) →
    (∀ z∈tsupport α, Integrable (fun y:X × Θ ↦ raw (((0,p z y.2),z),y.1))
      ((volume:Measure X).prod law)) →
    ∀ z, gain*(∫ y, freshCenterFlight raw w w point α f 0 y z ∂((volume:Measure X).prod law)) =
      α z^2 * rate₀ z * (∫ θ, N.primaryIntegrand z (emitted z θ) slot
        ∂(law.withDensity (fun _=>(ρ:ℝ≥0∞)))) := by
  intro p raw mark slot registered same paid z
  by_cases hit:z∈tsupport α
  · choose onData rows using registered z hit
    have compare := fresh_origin_integral law ambient T basis probe cols s sub regular z (q z)
      onData (fun θ=>(rows θ).1) w H ξ fs (p z) (fun θ=>(rows θ).2.1)
      (fun θ=>(rows θ).2.2.1) (fun θ=>(rows θ).2.2.2) i l 1
    simp only [one_mul] at compare
    have eq : (∫ y:X × Θ, raw (((0,p z y.2),z),y.1) ∂((volume:Measure X).prod law)) =
        ∫ θ,N.primaryIntegrand z (emitted z θ) slot ∂law := by
      refine (compare (paid z hit)).trans ?_
      exact integral_congr_ae (ae_of_all _ fun θ =>
        congrArg (fun u : StrongDual ℝ S => u slot) (same z hit θ).symm)
    have clean : (fun y:X × Θ => freshCenterFlight raw w w point α f 0 y z) =
        (fun y => α z^2 * f z * raw (((0,p z y.2),z),y.1)) := by
      funext y
      simp only [freshCenterFlight,zero_mul,zero_smul,sub_zero,p]
    rw [clean, integral_const_mul, eq, sameBill z hit]
    exact fresh_origin_density law ρ gain gp (α z) (rate₀ z)
      (fun θ => N.primaryIntegrand z (emitted z θ) slot)
  · simp [freshCenterFlight,image_eq_zero_of_notMem_tsupport hit]

/-- Every uncorrected zero slot needed by the finite-halo iteration
is smooth on the entire receiving patch. We divide by the positive
projection density, not by a cutoff or by a signed strength. -/
theorem fourth_origin_smooth {U:Set X} {w:Pos₀} {J:ℕ} {A:ℝ}
    (α f rate V₀:X→ℝ) (gain ρ:ℝ) (gp:0<gain) (rp:0<ρ)
    (bill:∀z∈tsupport α,f z=ρ*(rate z/gain))
    (paid:ForcingJet J w univ univ (fun z=>α z^2*f z) A)
    (law:Measure Θ) (mark:X→Θ→MeanAngularMark n) (slot:S)
    (finite:∀z∈U,Integrable (fun θ=>N.primaryIntegrand z (mark z θ)) law)
    (smooth:ContDiffOn ℝ ∞ (fun z=>N.primaryColumn z law (mark z)) U)
    (origin:∀z∈U,gain*V₀ z= α z^2 * rate z *
       (∫ θ,N.primaryIntegrand z (mark z θ) slot ∂law)) :
    ContDiffOn ℝ ∞ V₀ U := by
  have sm : ContDiffOn ℝ ∞ (fun z=>N.primaryColumn z law (mark z) slot) U :=
    smooth.clm_apply contDiffOn_const
  refine (((paid.smooth.mono (Set.subset_univ U)).mul sm).const_smul ρ⁻¹).congr ?_
  intro z hz
  change V₀ z = ρ⁻¹*((α z^2*f z)*N.primaryColumn z law (mark z) slot)
  have eq:=origin z hz
  rw [NormalMeanChart.primaryColumn,ContinuousLinearMap.integral_apply (finite z hz)]
  by_cases hit:z∈tsupport α
  · rw [bill z hit]
    apply (mul_left_cancel₀ gp.ne')
    rw [eq]
    field_simp <;> ring
  · rw [image_eq_zero_of_notMem_tsupport hit] at eq ⊢
    apply (mul_left_cancel₀ gp.ne')
    rw [eq]
    ring

open Continuation CriticalEmbedding.Installation.NativeAccelerationJets
local notation "B₀" => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance nativeOriginDualXNorm {n : ℕ} : NormedAddCommGroup (CriticalEmbedding.E n →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeOriginDualXSpace {n : ℕ} : NormedSpace ℝ (CriticalEmbedding.E n →L[ℝ] ℝ) := inferInstance
private local instance nativeOriginChartFormNorm {n : ℕ} : NormedAddCommGroup (ChartForm (CriticalEmbedding.E n)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance nativeOriginChartFormSpace {n : ℕ} : NormedSpace ℝ (ChartForm (CriticalEmbedding.E n)) := inferInstance

private def columnStamp (a l : Fin n) : ℝ →L[ℝ] ChartForm X :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight
    (((B₀).coord a).toContinuousLinearMap.smulRight ((B₀).coord l).toContinuousLinearMap)

def columnSlotCost (n : ℕ) : ℝ := ∑ a : Fin n, ∑ l : Fin n, ‖columnStamp a l‖

/-- The actual column on all stresses, with only the original fixed
stress basis cost, even when the chart changes its moving frame. -/
theorem fourth_columns_assembled (R:NormalMeanChart S h F chart σ)
    {J:ℕ} {w:Pos₀} {U:Set X} (op:IsOpen U) (tensor:S≃ₗ[ℝ]SymmetricSquare X) (same:R.stress=tensor)
    (Q:X→StrongDual ℝ S) (fee:ℝ)
    (slots:∀ a l, ForcingJet J w U U
      (fun z=> Q z (R.stress.symm (symmetricSquareProduct X (B₀ a) (B₀ l)))) fee) :
    ForcingJet J w U U Q (‖integerFeedbackStressRead tensor‖ * (columnSlotCost n * fee)) := by
  let slot (a l : Fin n) := fun z ↦ Q z (R.stress.symm (symmetricSquareProduct X (B₀ a) (B₀ l)))
  have col (a l : Fin n) := ForcingJet.linear op Subset.rfl (columnStamp a l) (slots a l)
  have agg : ForcingJet J w U U
      (fun y ↦ ∑ a, ∑ l, columnStamp a l (slot a l y))
      (∑ a, ∑ l, ‖columnStamp a l‖ * fee) :=
    ForcingJet.sum op Subset.rfl Finset.univ
      (fun a y ↦ ∑ l, columnStamp a l (slot a l y)) (fun a ↦ ∑ l, ‖columnStamp a l‖ * fee)
      (fun a _ ↦ ForcingJet.sum op Subset.rfl Finset.univ
        (fun l y ↦ columnStamp a l (slot a l y)) (fun l ↦ ‖columnStamp a l‖ * fee)
        (fun l _ ↦ col a l))
  simp only [← Finset.sum_mul] at agg
  rw [←same]
  refine (ForcingJet.linear op Subset.rfl (integerFeedbackStressRead R.stress) agg).congr op Subset.rfl ?_
  intro z _
  let W := ∑ a, ∑ l, columnStamp a l (slot a l z)
  have onPair (i l : Fin n) : W (B₀ i) (B₀ l) = slot i l z := by
    simp [W,columnStamp,ContinuousLinearMap.smulRight_apply,Module.Basis.coord_apply]
  apply R.nativeSlotMap_injective
  funext p
  rcases p with ⟨a,l⟩
  change slot a l z = integerFeedbackStressRead R.stress W
    (R.stress.symm (symmetricSquareProduct X (B₀ a) (B₀ l)))
  rw [integerFeedbackStressRead_product,onPair,onPair]
  have swap : slot l a z = slot a l z := by
    unfold slot
    rw [symmetricSquareProduct_comm X (B₀ l) (B₀ a)]
  rw [swap]
  ring

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
