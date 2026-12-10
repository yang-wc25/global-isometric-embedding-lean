import CriticalEmbedding.Coefficients.OriginalPacketRankStrata
import CriticalEmbedding.Coefficients.SlowCompressionPersistence
import CriticalEmbedding.Coefficients.Continuation.FiniteOrderBounds

/-! # Local rank of the actual paid and horizontal packet

All tensor coordinates in a patch use its single deformation of the
reference Fourier fields. The radial parameter ranges over the full
incoming interval, and the torus coordinate ranges over all angles.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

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

private local instance originalPacketRankWindowsCompactAngle : CompactSpace Real.Angle := by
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
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

/-- Assemble the original paid operator and all weak tests into the
chosen full ordering. This is a linear map on original stresses. -/
def completePacketOperator {q m r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (Γ : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W) : V →ₗ[ℝ] (Fin q → ℝ) :=
  LinearMap.pi fun j => match names j with
    | .inl i => (LinearMap.proj i.castSucc).comp Γ
    | .inr (.inl _) => (LinearMap.proj (Fin.last m)).comp Γ
    | .inr (.inr i) => (innerSL ℝ (b ((EuclideanSpace.basisFun (Fin r) ℝ) i))).toLinearMap.comp R

theorem completePacketOperator_ker {q m r : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (Γ : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W) :
    (completePacketOperator names b Γ R).ker = Γ.ker ⊓ R.ker := by
  exact packetStratumRows_ker names b Γ R

section Rows

variable {q m r : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Solve all paid coordinates first and solve the remaining equations
using the original held kernel. No new perturbation of the paid rows
is introduced at this second step. -/
theorem completePacketOperator_onto
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W)
    (hG : Surjective G) (hR : Surjective (R.domRestrict G.ker)) :
    Surjective (completePacketOperator names b G R) := by
  exact packetStratumRows_onto names b G R hG hR

/-- A genuine right inverse and a finite operator-norm bound, for the
whole physical reading including its pulse and weak columns. -/
theorem completePacketOperator_rightInverse
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W)
    (hG : Surjective G) (hR : Surjective (R.domRestrict G.ker)) :
    let full := completePacketOperator names b G R
    ∃ lift : (Fin q → ℝ) →L[ℝ] V, ∃ price : ℝ, 0<price ∧
      (∀ y, full (lift y)=y) ∧ ∀ y, ‖lift y‖ ≤ price*‖y‖ := by
  intro full
  have onto := completePacketOperator_onto names b G R hG hR
  obtain ⟨L,hL⟩ := full.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let lift := L.toContinuousLinearMap
  refine ⟨lift,‖lift‖+1,by positivity,?_,?_⟩
  · intro y
    exact LinearMap.congr_fun hL y
  · intro y
    exact (lift.le_opNorm y).trans (mul_le_mul_of_nonneg_right (by linarith : ‖lift‖≤‖lift‖+1) (norm_nonneg y))

theorem completePacketOperator_rank
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (b : CriticalEmbedding.E r ≃ₗᵢ[ℝ] W)
    (G : V →ₗ[ℝ] (Fin (m+1) → ℝ)) (R : V →ₗ[ℝ] W)
    (hG : Surjective G) (hR : Surjective (R.domRestrict G.ker)) :
    let full := completePacketOperator names b G R
    Module.finrank ℝ full.range=q ∧ Module.finrank ℝ full.ker+r=Module.finrank ℝ G.ker := by
  intro full
  have whole : full.range=⊤ := LinearMap.range_eq_top.mpr (completePacketOperator_onto names b G R hG hR)
  have paid : G.range=⊤ := LinearMap.range_eq_top.mpr hG
  have size := Fintype.card_congr names
  simp only [Fintype.card_fin,Fintype.card_sum,Fintype.card_unit] at size
  have total := full.finrank_range_add_finrank_ker
  have paidRankNullity := G.finrank_range_add_finrank_ker
  rw [whole,finrank_top,Module.finrank_fin_fun] at total
  rw [paid,finrank_top,Module.finrank_fin_fun] at paidRankNullity
  exact ⟨by rw [whole,finrank_top,Module.finrank_fin_fun],by omega⟩

end Rows

section Material

variable (b : Basis (Fin n) ℝ (CriticalEmbedding.E n)) (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi : ℝ)
local notation "Par" => NormalCoefficientParameters n
local notation "Ang" => Fin (n/20) → Real.Angle
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Gop" => nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
local notation "Rop" a:max x:max angle:max => originalFourierResidual (I := IM) «D» raw z sf ds x (fun l => seed.parameterNormal x (a l)) angle
local notation "compression" => originalSlowCompression seed «D» raw z m ρ sf θ d ds lo hi ε δ C code

/-- The marked compression uses the held rows and residual which appear
in the complete physical contraction. The parameter in the chart
primitive is unchanged by the angle representative and the pulse
coordinate supplied to its packet table. -/
theorem installedSpray_compression {X Y : Type*} (point : X → M) (p : X → Y)
    (a : Par) (u : X) (angle : Ang) (pulse : Icc lo hi) :
    let mark : PaidMark n M lo hi := (point u,angle,pulse)
    let R := originalFourierResidual (I := IM) «D» raw z sf ds (point u)
      (fun l => (terminalSpray seed point p a l u).toLinearMap) angle
    R.domRestrict (Gop mark).ker = compression a mark := by
  intro mark R
  exact rfl

/-- At any slow point of full compression, every possible complete
orthonormal output frame gives the same kernel dimension and a
surjective old-stress operator. -/
theorem originalPacket_rank_at (a : Par) (mark : PaidMark n M lo hi)
    (hG : NativeExactHeldAt «D» raw z m ρ θ d ds b g δ C code ε mark)
    (hc : Surjective (compression a mark))
    {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Rest))
    (frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm mark.1) :
    let full := completePacketOperator names frame (Gop mark) (Rop a mark.1 mark.2.1)
    Surjective full ∧ Module.finrank ℝ full.ker=n ∧
      ∃ lift : (Fin q → ℝ) →L[ℝ] Old mark.1, ∃ price : ℝ, 0<price ∧
        (∀ y, full (lift y)=y) ∧ ∀ y, ‖lift y‖ ≤ price*‖y‖ := by
  intro full
  have held : ExactHeldMap n (Gop mark) := hG.1
  have hr : Surjective ((Rop a mark.1 mark.2.1).domRestrict (Gop mark).ker) := hc
  have rank := completePacketOperator_rank names frame (Gop mark) (Rop a mark.1 mark.2.1) held.1 hr
  have hdim : Module.finrank ℝ full.ker + ((2*n-1)-n) = Module.finrank ℝ (Gop mark).ker := rank.2
  rw [held.2.1] at hdim
  exact ⟨completePacketOperator_onto names frame (Gop mark) (Rop a mark.1 mark.2.1) held.1 hr,by omega,
    completePacketOperator_rightInverse names frame (Gop mark) (Rop a mark.1 mark.2.1) held.1 hr⟩

/-- Produce the compact slow buffers for the complete physical operator.
The same old field, coupling and integer list apply on every buffer.
An individual buffer retains one parameter for its entire closure. -/
theorem finite_compact_packet_rank_windows
    (hfRef : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 100≤n) (r κ : ℝ)
    (hrank : ∀ a∈Metric.closedBall (0 : Par) r, ∀ i x, 3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (hf : ∀ i, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (frames : NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (exactHeld : ∀ mark : PaidMark n M lo hi, NativeExactHeldAt «D» raw z m ρ θ d ds b g δ C code ε mark)
    {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] Par) (P : Set (Fin k → ℝ)) (hP : 0<volume P)
    (hsub : ∀ u∈P, coord u∈Metric.closedBall (0 : Par) r) :
    ∃ (t : Finset (M×Icc lo hi)) (V : t → Set (M×Icc lo hi)) (sel : t → Fin k → ℝ),
      (univ : Set (M×Icc lo hi)) ⊆ ⋃ i,V i ∧
      ∀ i, IsOpen (V i) ∧ IsCompact (closure (V i)) ∧ sel i∈P ∧
        ∀ y∈closure (V i), ∀ ζ : Ang, ∀ {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Rest))
          (frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm y.1),
          let a := coord (sel i)
          let mark : PaidMark n M lo hi := (y.1,ζ,y.2)
          let full := completePacketOperator names frame (Gop mark) (Rop a y.1 ζ)
          Surjective full ∧ Module.finrank ℝ full.ker=n ∧
            ∃ lift : (Fin q → ℝ) →L[ℝ] Old y.1, ∃ price : ℝ, 0<price ∧
              (∀ z, full (lift z)=z) ∧ ∀ z, ‖lift z‖ ≤ price*‖z‖ := by
  obtain ⟨t,V,sel,cover,sound⟩ := finite_slow_compression_buffers seed «D» raw z m ρ sf θ d ds b g lo hi ε δ C code
    hfRef hiRef hn r κ hrank hf hs frames coord P hP hsub
  refine ⟨t,V,sel,cover,?_⟩
  intro i
  obtain ⟨h₀,h₁,h₂,onto⟩ := sound i
  refine ⟨h₀,h₁,h₂,?_⟩
  intro y hy ζ q names frame a mark full
  exact originalPacket_rank_at «D» raw z seed m ρ sf θ d ds ε δ C code b g lo hi a mark (exactHeld mark)
    (onto y hy ζ) names frame

local notation "Angles" => Fin (n/20) → ℝ
local notation "liftAngles" v:max => (fun j : Fin (n/20) => ((v j : ℝ) : Real.Angle))
local notation "StressCoord" => StressCoordinateModel n

variable (a : NormalCoefficientParameters n) (c x : M) (hx : x ∈ (extChartAt 𝓘(ℝ,CriticalEmbedding.E n) c).source) (pulse : Icc lo hi)
  {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2*n-1)-n)))
  (frame : CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x)

private def paidProjection (i : Fin («D».beforePulse+1)) : CriticalEmbedding.E («D».beforePulse+1) →L[ℝ] ℝ :=
  innerSL ℝ ((EuclideanSpace.basisFun (Fin («D».beforePulse+1)) ℝ) i)

local notation "atLift" v:max => (extChartAt IM c x,v,pulse.val)
local notation "chartG" => nativeIntegerHeldChart (I := IM) b c «D» raw z m ρ θ d ds δ C code ε
local notation "eOld" => originalStressFrame (I := IM) b c x hx

set_option maxHeartbeats 1600000 in
/-- All paid rows and every residual coordinate, in the actual source
stress chart and a fixed frame of this reference normal. The angular
lift varies freely on the entire real parameter space. -/
def fixedAnglePacketChart (v : Angles) : StressCoord →L[ℝ] CriticalEmbedding.E q :=
  stackEuclidean fun j => match names j with
    | .inl i => (paidProjection «D» i.castSucc).comp (chartG (atLift v))
    | .inr (.inl _) => (paidProjection «D» (Fin.last «D».beforePulse)).comp (chartG (atLift v))
    | .inr (.inr i) => ∑ l : OldLine n,
        (inner ℝ (frame ((EuclideanSpace.basisFun Rest ℝ) i))
          ((show FourEnergy →ₗ[ℝ] Nrm x from seed.parameterNormal x (a l))
            (integerEnergyValue z.oldRows (liftAngles v) l) : Nrm x) : ℝ) •
          (originalMaskedOptional (I := IM) «D» raw z sf ds x l).comp (eOld).toContinuousLinearMap

local notation "Hangle" => fixedAnglePacketChart «D» raw z seed m ρ sf θ d ds ε δ C code b
  lo hi a c x hx pulse names frame

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
theorem fixedAnglePacketChart_read
    (hf : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (v : Angles) (Q : StressCoord) :
    let mark : PaidMark n M lo hi := (x,liftAngles v,pulse)
    let full := completePacketOperator names frame (Gop mark) (Rop a x (liftAngles v))
    ∀ j, Hangle v Q j = full (eOld Q) j := by
  intro mark full j
  have paid (i : Fin («D».beforePulse+1)) := nativeIntegerHeldChart_original (I := IM) b c «D» raw z m ρ θ d ds δ C code ε
    hf hs x hx v pulse Q i
  obtain ⟨i,rfl⟩ := names.symm.surjective j
  rcases i with i | (⟨⟩ | i)
  · simp only [full,mark,fixedAnglePacketChart,stackEuclidean_apply,names.apply_symm_apply,paidProjection,
      ContinuousLinearMap.comp_apply,innerSL_apply_apply,EuclideanSpace.basisFun_inner,
      completePacketOperator,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    exact paid i.castSucc
  · simp only [full,mark,fixedAnglePacketChart,stackEuclidean_apply,names.apply_symm_apply,paidProjection,
      ContinuousLinearMap.comp_apply,innerSL_apply_apply,EuclideanSpace.basisFun_inner,
      completePacketOperator,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply]
    exact paid (Fin.last «D».beforePulse)
  · simp only [fixedAnglePacketChart,stackEuclidean_apply,names.apply_symm_apply,ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,full,completePacketOperator,LinearMap.pi_apply,
      LinearMap.comp_apply,ContinuousLinearMap.coe_coe,innerSL_apply_apply,originalFourierResidual,
      LinearMap.sum_apply,LinearMap.smulRight_apply,inner_sum,real_inner_smul_right,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro l _
    exact mul_comm _ _

theorem fixedAnglePacketChart_smooth
    (hf : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hd : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε)) :
    ContDiff ℝ ∞ Hangle := by
  let atMark := fun v : Angles => atLift v
  have here : ContDiff ℝ ∞ atMark := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have held : ContDiffOn ℝ ∞ (chartG ∘ atMark) univ :=
    (nativeIntegerHeldChart_smooth (I := IM) b c «D» raw z m ρ θ d ds δ C code ε hf hd hs).comp here.contDiffOn
      (fun _ _ => ⟨(extChartAt IM c).map_source hx,mem_univ _⟩)
  apply contDiffOn_univ.mp
  unfold fixedAnglePacketChart
  apply stackEuclidean_smooth
  intro j
  obtain ⟨i,rfl⟩ := names.symm.surjective j
  rcases i with i | (⟨⟩ | i)
  · simpa only [names.apply_symm_apply,Function.comp_apply,atMark] using
      (contDiffOn_const (c := paidProjection «D» i.castSucc)).clm_comp held
  · simpa only [names.apply_symm_apply,Function.comp_apply,atMark] using
      (contDiffOn_const (c := paidProjection «D» (Fin.last «D».beforePulse))).clm_comp held
  · simp only [names.apply_symm_apply]
    apply ContDiffOn.sum
    intro l _
    have val := ((seed.parameterNormal x (a l)).toContinuousLinearMap.contDiff).comp
      (integerEnergyValue_lift_smooth z.oldRows l)
    exact ((contDiff_const.inner ℝ val).smul contDiff_const).contDiffOn

/-- Compact angular sets have a finite collection of smooth exact
solves and actual orthogonal kernel projections. Every derivative
order has a common price over every patch of this fixed angle family. -/
theorem fixedAnglePacket_inverse_windows
    (hf : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hd : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (held : ∀ ζ : Ang, NativeExactHeldAt «D» raw z m ρ θ d ds b g δ C code ε (x,ζ,pulse))
    (onto : ∀ ζ : Ang, Surjective (compression a (x,ζ,pulse)))
    (K : Set Angles) (hK : IsCompact K) :
    ∃ (t : Finset K) (O B : t → Set Angles) (J : t → Angles → CriticalEmbedding.E q →L[ℝ] StressCoord),
      K ⊆ ⋃ i, interior (B i) ∧
      (∀ i, IsOpen (O i) ∧ IsCompact (B i) ∧ B i ⊆ O i) ∧
      (∀ i, ContDiffOn ℝ ∞ (J i) (O i) ∧
        ContDiffOn ℝ ∞ (fun v => (Hangle v).ker.starProjection) (O i)) ∧
      (∀ i v, v∈O i → (Hangle v).comp (J i v)=ContinuousLinearMap.id ℝ _ ∧
        (Hangle v).ker.starProjection.range=(Hangle v).ker) ∧
      ∀ j : ℕ, ∃ price>0, ∀ i k, k≤j → ∀ v∈B i,
        ‖iteratedFDeriv ℝ k (J i) v‖≤price ∧
        ‖iteratedFDeriv ℝ k (fun v => (Hangle v).ker.starProjection) v‖≤price := by
  classical
  have hH := fixedAnglePacketChart_smooth «D» raw z seed m ρ sf θ d ds ε δ C code b
    lo hi a c x hx pulse names frame hf hd hs
  have sur (v : Angles) : Surjective (Hangle v) := by
    let ζ := liftAngles v
    let mark : PaidMark n M lo hi := (x,ζ,pulse)
    have full := (originalPacket_rank_at «D» raw z seed m ρ sf θ d ds ε δ C code b g lo hi a mark
      (held ζ) (onto ζ) names frame).1
    intro h
    obtain ⟨Q,hQ⟩ := full (fun i => h i)
    refine ⟨(eOld).symm Q,?_⟩
    ext i
    have read := fixedAnglePacketChart_read «D» raw z seed m ρ sf θ d ds ε δ C code b lo hi a c x hx pulse
      names frame hf hs v ((eOld).symm Q) i
    rw [(eOld).apply_symm_apply] at read
    exact read.trans (congrFun hQ i)
  choose U hU inside _ J hJ solve proj range using fun v : K =>
    local_smooth_kernel_chart Hangle univ isOpen_univ hH.contDiffOn v.val (mem_univ _) (sur v.val)
  have cover : K ⊆ ⋃ k : K, U k := fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,inside ⟨y,hy⟩⟩
  obtain ⟨t,V,cover,hV,hVU,compact⟩ := Continuation.existsFiniteBufferedRefinement K hK U hU cover
  refine ⟨t,fun i => U i.val,fun i => closure (V i),fun i => J i.val,?_,
    fun i => ⟨hU i.val,compact i,hVU i⟩,fun i => ⟨hJ i.val,proj i.val⟩,
    fun i y hy => ⟨solve i.val y hy,range i.val y hy⟩,?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hy)
    exact mem_iUnion.mpr ⟨i,(hV i).subset_interior_closure hi⟩
  · intro j
    obtain ⟨p,hp,price⟩ := Continuation.compactChartFiniteOrders (I := t) j (fun i => J i.val)
      (fun i => closure (V i)) (fun i => U i.val) compact (fun i => hU i.val) hVU
      (fun i => (hJ i.val).of_le (by simp))
    obtain ⟨p',hp',price'⟩ := Continuation.compactChartFiniteOrders (I := t) j
      (fun (_ : t) (v : Angles) => (Hangle v).ker.starProjection)
      (fun i => closure (V i)) (fun i => U i.val) compact (fun i => hU i.val) hVU
      (fun i => (proj i.val).of_le (by simp))
    exact ⟨max p p',hp.trans_le (le_max_left _ _),
      fun i k hk v hv => ⟨(price i k hk v hv).trans (le_max_left _ _),
        (price' i k hk v hv).trans (le_max_right _ _)⟩⟩

/-- The integer geometry supplies the full positive rank-three ball,
the exact paid operator and the optional frames for the slow election.
The selector on each buffered closure lies in that original ball. -/
theorem ElectedPulseGeometry.local_compression_windows (weight : Fin 4 → M → ℝ)
    {rad : ℝ} (hr : 0<rad) (hn : 100≤n)
    (hfRef : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x))
    (hf : ∀ j, ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j))
    (hs : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad) :
    let interval := Icc (materialPulseLower 4) (materialPulseUpper 4)
    ∃ (t : Finset (M×interval)) (U : t → Set (M×interval)) (a : t → Par),
      (univ : Set (M×interval)) ⊆ ⋃ i,U i ∧
      ∀ i, IsOpen (U i) ∧ IsCompact (closure (U i)) ∧ a i∈Metric.ball (0 : Par) rad ∧
        ∀ y∈closure (U i), ∀ ζ : Ang, let mark : PaidMark n M (materialPulseLower 4) (materialPulseUpper 4) := (y.1,ζ,y.2)
          NativeExactHeldAt «D» raw z m ρ θ d ds b g δ C code ε mark ∧
          Surjective (originalSlowCompression seed «D» raw z m ρ sf θ d ds (materialPulseLower 4) (materialPulseUpper 4)
            ε δ C code (a i) mark) := by
  intro interval
  obtain ⟨κ,hκ,geo,every,_,fields⟩ := geom
  let coords := (Module.finBasis ℝ Par).equivFun.symm.toContinuousLinearEquiv
  let P := coords ⁻¹' Metric.ball (0 : Par) rad
  have hP : 0<volume P := (Metric.isOpen_ball.preimage coords.continuous).measure_pos volume
    ⟨0,by change coords 0∈Metric.ball (0 : Par) rad; rw [map_zero]; exact Metric.mem_ball_self hr⟩
  let fixed : M → interval := fun _ => ⟨materialPulseLower 4,le_rfl,(materialPulseInterval 4).2.1.le⟩
  have rank (a : Par) (ha : a∈Metric.closedBall (0 : Par) rad) (i : OldLine n) (x : M) :
      3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range := by
    have receipt := (fields a ha).1 1 le_rfl fixed (fun _ => 0) 0 0 (fun _ => 1) (fun _ => 0)
    exact (receipt.2.2.2.2.1 i x).1
  obtain ⟨t,U,a,cover,pick⟩ := finite_slow_compression_buffers seed «D» raw z m ρ sf θ d ds b g
    (materialPulseLower 4) (materialPulseUpper 4) ε δ C code hfRef hiRef hn rad κ rank hf hs geo.2.1
    coords P hP (fun _ hp => Metric.ball_subset_closedBall hp)
  refine ⟨t,U,fun i => coords (a i),cover,?_⟩
  intro i
  obtain ⟨ho,hc,ha,all⟩ := pick i
  exact ⟨ho,hc,ha,fun y hy ζ => ⟨(every (y.1,ζ,y.2)).1,all y hy ζ⟩⟩

end Material


#print axioms ElectedPulseGeometry.local_compression_windows
#print axioms finite_compact_packet_rank_windows
#print axioms fixedAnglePacket_inverse_windows

end CriticalEmbedding.Coefficients.NativeStress
