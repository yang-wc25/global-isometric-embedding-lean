import CriticalEmbedding.Coefficients.NativeMaterialHaarJointPrice
import CriticalEmbedding.Coefficients.NativeNominalStressCoordinates
import CriticalEmbedding.Coefficients.NativeAngularSheetMeans
import CriticalEmbedding.Coefficients.NativeUnitKernelTransport
import CriticalEmbedding.Feedback.MeanStressExt
import CriticalEmbedding.Feedback.NormalPriceRows
import CriticalEmbedding.Endpoint.PhysicalAngularSpatialQuadrature
import CriticalEmbedding.Endpoint.FixedMomentPrimary
import CriticalEmbedding.Endpoint.MeanModeAssembly
import CriticalEmbedding.Endpoint.MaterialTargetJets
import CriticalEmbedding.Endpoint.NativeMeanGraphSelection
import CriticalEmbedding.Convergence.PhysicalPacketTransitions
import GlobalEmbedding.Paper.SmoothSymmetricSquareTransport
import GlobalEmbedding.Paper.SymmetricSquareMapProduct

/-!
# Radial Field, Material Haar Room Readings & Observer Stress Helpers

Extracted cleanly from `NativeMeasuredSmoothedShape.lean` (zero dependence on
`NativePurchasedShapeHistory`, `NativeOriginalMaterialSpectralRoom`, or `OriginalTerminalTemplates`),
preserving exact namespaces and signatures.
-/

noncomputable section

set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false

open Set Function Filter Bundle Manifold Matrix MeasureTheory Module GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle NNReal ENNReal Matrix.Norms.Elementwise

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
  GlobalEmbedding.Offline GlobalEmbedding.Upgrade _root_.CriticalEmbedding.Installation
  _root_.CriticalEmbedding.Installation.NativeAccelerationJets
  _root_.CriticalEmbedding.Installation.DonorGramJets
  _root_.CriticalEmbedding.NewBatch01 _root_.CriticalEmbedding.NewBatch06
  _root_.CriticalEmbedding.SignedPencils.P04

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Target" => CriticalEmbedding.E (criticalDim n)

section MeanObserverHelpers

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]

/-- Change the two tangent slots together before evaluating a stress in the
owning chart. Both coordinate isomorphisms belong to the actual charts. -/
def meanObserverStressMap (j₀ j₁ : Fibre≃ₗ[ℝ] SymmetricSquare Model) (J : Model→L[ℝ] Model) :
    Fibre→L[ℝ] Fibre :=
  j₁.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((symmetricSquareMapL J).comp j₀.toContinuousLinearEquiv.toContinuousLinearMap)

theorem mean_observer_stress_product (j₀ j₁ : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    (J : Model→L[ℝ] Model) (u v : Model) :
    meanObserverStressMap j₀ j₁ J (j₀.symm (symmetricSquareProduct Model u v)) =
      j₁.symm (symmetricSquareProduct Model (J u) (J v)) := by
  change j₁.symm (symmetricSquareMapL J (j₀ (j₀.symm _)))=_
  rw [j₀.apply_symm_apply,symmetricSquareMapL_product]

/-- Transporting the full dual demand between the observer and the owner
commutes with the prescribed material tensor at every point in their
overlap. No symmetry of the input bilinear form is required. -/
theorem mean_observer_tensor_read (j₀ j₁ : Fibre≃ₗ[ℝ] SymmetricSquare Model)
    (obs own : OpenPartialHomeomorph M Model)
    (ho : obs∈IsManifold.maximalAtlas IM ∞ M) (he : own∈IsManifold.maximalAtlas IM ∞ M)
    (T : TensorSection (I:=IM) (M:=M)) (y : Model) (hy : y∈obs.target) (hit : obs.symm y∈own.source) :
    let R := (own:M→Model) ∘ (obs.symm:Model→M)
    (integerFeedbackStressRead j₁ (chartTensorField own T (R y))).comp
      (meanObserverStressMap j₀ j₁ (fderiv ℝ R y)) =
      integerFeedbackStressRead j₀ (chartTensorField obs T y) := by
  intro R
  apply mean_stress_read_ext j₀
  intro u v
  rw [ContinuousLinearMap.comp_apply,mean_observer_stress_product,
    integerFeedbackStressRead_product,integerFeedbackStressRead_product]
  have slot (s t : Model) :
      chartTensorField obs T y s t = chartTensorField own T (R y) (fderiv ℝ R y s) (fderiv ℝ R y t) :=
    quarticPacketComponent_chart_transition own obs he ho T y s t hy hit
  rw [slot u v,slot v u]


end MeanObserverHelpers

section FundedRadialRoom

variable {«ι» : Type*} [Fintype «ι»] {qFrame : ℕ}
  {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)}
  {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}
local notation "ObsOut" => CriticalEmbedding.E qFrame

/-- Packages an estimate with the tensor estimate transported by the same room.
The ordinary statement is recovered by choosing the first projection. -/
def MaterialEstimateWithRows (keepRows : Bool) (estimate rows : Prop) : Prop :=
  if keepRows then estimate ∧ rows else estimate

theorem MaterialEstimateWithRows.of_pair {estimate rows : Prop} (keepRows : Bool)
    (h : estimate) (price : rows) : MaterialEstimateWithRows keepRows estimate rows := by
  cases keepRows
  · exact h
  · exact ⟨h, price⟩

theorem PurchasedNormalRowBounds.section_at {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    {N : NormalMeanChart Vg qFrame F e σ} {metric : Vg ≃L[ℝ] StrongDual ℝ Vg}
    {J : ℕ} {room : Set Model} {t R K : ℝ}
    (price : PurchasedNormalRowBounds N metric J room t R K) {z : Model} (inside : z ∈ room) :
    Function.RightInverse (metricRowRightInverse metric (N.row z)) (N.row z) ∧
      ‖metricRowRightInverse metric (N.row z)‖ ≤ K :=
  ⟨(price.1 z inside).2.1, (price.1 z inside).2.2.1⟩

theorem PurchasedNormalRowBounds.unweighted_first {F : M → Target} {e : OpenPartialHomeomorph M Model} {σ : ℝ}
    {N : NormalMeanChart Vg qFrame F e σ} {metric : Vg ≃L[ℝ] StrongDual ℝ Vg}
    {J : ℕ} {room : Set Model} {t R K : ℝ}
    (price : PurchasedNormalRowBounds N metric J room t R K) (ht : 0 < t) {Z : Set Model} (inside : Z ⊆ room) :
    WeightedJetBound 1 ⟨1,zero_lt_one⟩ Z N.row R := by
  obtain ⟨rows, derivatives, _⟩ := price.2 ⟨t, ht⟩ (by linarith only [ht]) Z inside
  refine ⟨rows.1, ?_⟩
  intro k hk z hz
  have order : k=0 ∨ k=1 := by omega
  rcases order with rfl | rfl
  · simpa only [pow_zero, one_mul] using rows.2 0 (Nat.zero_le _) z hz
  · simpa only [one_pow, one_mul, norm_iteratedFDeriv_one, pow_zero, norm_iteratedFDeriv_zero] using
      derivatives.2 0 (Nat.zero_le _) z hz


section RadialField

variable {Z₀ : Type*} [NormedAddCommGroup Z₀] [NormedSpace ℝ Z₀] [FiniteDimensional ℝ Z₀]
  [MeasurableSpace Z₀] [BorelSpace Z₀]
  (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)
  {eb₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)}
  {dRow : CriticalEmbedding.E n → CriticalEmbedding.E n →L[ℝ] Vg →L[ℝ] CriticalEmbedding.E qFrame}
  {ξ₀ : CriticalEmbedding.E n × Z₀ → StrongDual ℝ (CriticalEmbedding.E n)}
  {o₀ : CriticalEmbedding.E n × Z₀}

private abbrev radialBasePoint (p : Model × (Z₀ × ℝ)) : Model × Z₀ := (p.1,p.2.1)

private abbrev radialFactor (p : Model × (Z₀ × ℝ)) : ℝ := 1+p.2.2

/-- The native physical pencil on the product of its angular chart and
one independent positive radial coordinate. The Hessian dilates with
the phase. A reciprocal change of the two real kernel frames keeps the
position matrix fixed. -/
def radialAngularField (G : NativeAngularField N eb₀ dRow ξ₀ o₀)
    (coeff : Model × (Z₀ × ℝ) → ℝ)
    (reg : ContDiffOn ℝ ∞ coeff (radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p}))
    (nz : ∀ p ∈ radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p},coeff p ≠ 0) :
    NativeAngularField N eb₀ dRow (fun p => radialFactor p • ξ₀ (radialBasePoint p))
      (o₀.1,(o₀.2,0)) := by
  let base := fun p : Model × (Z₀ × ℝ) => radialBasePoint p
  let a := fun p : Model × (Z₀ × ℝ) => radialFactor p
  let O := base ⁻¹' G.guard ∩ {p | 0 < a p}
  have bs : ContDiff ℝ ∞ base := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have asmo : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_snd.comp contDiff_snd)
  have maps : MapsTo base O G.guard := fun _ hp => hp.1
  have hFace : ContDiffOn ℝ ∞ (fun p => a p • ξ₀ (base p)) O :=
    asmo.contDiffOn.smul (G.face.comp bs.contDiffOn maps)
  have hRight (l : Fin 2) : ContDiffOn ℝ ∞ (fun p => coeff p • G.right (base p) l) O :=
    reg.smul ((G.smoothRight l).comp bs.contDiffOn maps)
  have hLeft (l : Fin 2) : ContDiffOn ℝ ∞ (fun p => (coeff p)⁻¹ • G.left (base p) l) O :=
    (reg.inv nz).smul ((G.smoothLeft l).comp bs.contDiffOn maps)
  have hHess : ContDiffOn ℝ ∞ (fun p => a p • G.hessian (base p)) O :=
    asmo.contDiffOn.smul (G.smoothHessian.comp bs.contDiffOn maps)
  exact
    { guard := O
      isOpen_guard := (G.isOpen_guard.preimage bs.continuous).inter (isOpen_lt continuous_const asmo.continuous)
      anchor := ⟨G.anchor, by show (0 : ℝ) < 1 + 0; norm_num⟩
      inDomain := fun p hp => G.inDomain (base p) hp.1
      right := fun p l => coeff p • G.right (base p) l
      left := fun p l => (coeff p)⁻¹ • G.left (base p) l
      hessian := fun p => a p • G.hessian (base p)
      face := hFace
      smoothRight := hRight
      smoothLeft := hLeft
      smoothHessian := hHess
      physical := fun p hp => (native_sample_radial N.stress (N.metric p.1) eb₀ (N.row p.1)
        (dRow p.1) (ξ₀ (base p)) (G.right (base p)) (G.left (base p)) (G.hessian (base p))
        (G.physical (base p) hp.1) (a p) (coeff p) hp.2 (nz p hp)).1 }

/-- Joint angular-radial source with the original full covector as its
pointwise unit mean. The rescaling uses the two actual Gaussian masses,
so the radial law may be any fixed probability on the admitted interval. -/
theorem exists_balanced_radial_field_with_frames (G : NativeAngularField N eb₀ dRow ξ₀ o₀) :
    ∃ R : NativeAngularField N eb₀ dRow (fun p => radialFactor p • ξ₀ (radialBasePoint p))
        (o₀.1,(o₀.2,0)),
      (∀ p,let gain:=radialGroundGain n (radialFactor p)/(radialFactor p)
        R.right p=(fun i=>gain • G.right (radialBasePoint p) i) ∧
        R.left p=(fun i=>gain⁻¹ • G.left (radialBasePoint p) i)) ∧
      R.guard = radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p} ∧
      (∀ p, R.hessian p = radialFactor p • G.hessian (radialBasePoint p)) ∧
      (∀ p,0<radialFactor p → ∀l:Fin 2,R.realGround l p =
        radialGroundGain n (radialFactor p) • G.realGround l (radialBasePoint p)) ∧
      ∀ p ∈ R.guard, R.unitColumn p = G.unitColumn (radialBasePoint p) ∧
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (radialFactor p • ξ₀ (radialBasePoint p)) (R.right p) (R.left p) (R.hessian p) =
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (ξ₀ (radialBasePoint p)) (G.right (radialBasePoint p))
          (G.left (radialBasePoint p)) (G.hessian (radialBasePoint p)) := by
  classical
  let base := fun p : Model × (Z₀ × ℝ) => radialBasePoint p
  let a := fun p : Model × (Z₀ × ℝ) => radialFactor p
  let O := base ⁻¹' G.guard ∩ {p | 0 < a p}
  have bs : ContDiff ℝ ∞ base := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have asmo : ContDiff ℝ ∞ a := contDiff_const.add (contDiff_snd.comp contDiff_snd)
  have maps : MapsTo base O G.guard := fun _ hp => hp.1
  let plain := radialAngularField N G (fun _ => 1) contDiffOn_const (fun _ _ => one_ne_zero)
  have op : plain.guard = O := rfl
  let m := fun p => G.gaussianMass (base p)
  let m' := plain.gaussianMass
  have hmass (p) (hp : p ∈ O) : 0 < m p :=
    nativeGaussianMass_pos _ (G.damping_definite _ hp.1)
  have hmass' (p) (hp : p ∈ O) : 0 < m' p :=
    nativeGaussianMass_pos _ (plain.damping_definite _ (op.symm ▸ hp))
  let c := fun p => radialGroundGain n (a p)/(a p)
  have cpos (p) (hp:p∈O) : 0<c p := div_pos (radialGroundGain_pos n hp.2) hp.2
  have reg : ContDiffOn ℝ ∞ c O :=
    ((radialGroundGain_smooth n).comp asmo.contDiffOn (fun p hp=>hp.2)).div
      asmo.contDiffOn (fun p hp=>hp.2.ne')
  let R := radialAngularField N G c reg (fun p hp => (cpos p hp).ne')
  refine ⟨R,fun _=>⟨rfl,rfl⟩,rfl,fun _ => rfl,?_,?_⟩
  · intro p pos l
    change N.groundVector p.1 (a p • ξ₀ (base p)) (c p • G.right (base p) l)=_
    have gain : a p*c p=radialGroundGain n (a p) := by dsimp only [c]; exact mul_div_cancel₀ _ pos.ne'
    rw [←gain]
    simp [NativeAngularField.realGround,NormalMeanChart.groundVector,
      metricRowCoefficient,mixedStressCovector,ContinuousLinearMap.smul_comp,smul_smul,mul_comm]
    rfl
  intro p hp
  have hpO : p ∈ O := hp
  have ht : 0 < a p := hpO.2
  have hc := cpos p hpO
  let orig := ξ₀ (base p)
  let b := G.right (base p)
  have mixed (t s : ℝ) (ξ β : StrongDual ℝ Model) :
      mixedStressCovector N.stress (t • ξ) (s • β) = (t*s) • mixedStressCovector N.stress ξ β := by
    ext q
    simp [mixedStressCovector,ContinuousLinearMap.comp_apply,mul_assoc]
    ring
  have ground (l : Fin 2) : N.groundVector p.1 (a p • orig) (c p • b l) =
      (a p*c p) • N.groundVector p.1 orig (b l) := by
    simp only [NormalMeanChart.groundVector,mixed,metricRowCoefficient,
      ContinuousLinearMap.smul_comp,map_smul]
  have energy : N.groundEnergy p.1 (a p • orig) (c p • b 0) (c p • b 1) =
      (a p*c p)^2 * N.groundEnergy p.1 orig (b 0) (b 1) := by
    simp only [NormalMeanChart.groundEnergy,ground,norm_smul,Real.norm_eq_abs,
      abs_of_pos (mul_pos ht hc)]
    ring
  have balance : m' p * ((a p)^2 * c p)^2 = m p := by
    let H₀:=G.hessian (base p)
    have mass := nativeHessian_standard_mass H₀ (G.physical (base p) hpO.1).2.2.1
      (G.physical (base p) hpO.1).2.2.2.2.1
    have mass' := nativeHessian_standard_mass (plain.hessian p) (plain.physical p hp).2.2.1
      (plain.physical p hp).2.2.2.2.1
    change m p = _ at mass
    change m' p = _ at mass'
    have matrix : realDampingMatrix (plain.hessian p) = a p • realDampingMatrix H₀ := by
      ext i j
      change ((a p) • H₀ i j).im=a p*(H₀ i j).im
      simp [Complex.real_smul]
    have scaled : m' p * Real.sqrt ((a p)^n)=m p := by
      rw [mass,mass',matrix,Matrix.det_smul,Fintype.card_fin,Real.sqrt_mul (pow_nonneg ht.le n)]
      have hdet := (realDampingMatrix_pos H₀ (G.physical (base p) hpO.1).2.2.1
        (G.physical (base p) hpO.1).2.2.2.2.1).det_pos
      field_simp [(Real.sqrt_pos.mpr (pow_pos ht n)).ne',(Real.sqrt_pos.mpr hdet).ne']
    have gain : (a p)^2*c p=Real.sqrt (Real.sqrt ((a p)^n)) := by
      dsimp only [c,radialGroundGain]
      rw [div_div, ← sq, mul_div_cancel₀ _ (pow_ne_zero 2 ht.ne')]
    rw [gain,Real.sq_sqrt (Real.sqrt_nonneg _),scaled]
  constructor
  · change (m' p*(1/2:ℝ)*N.groundEnergy p.1 (a p • orig) (c p • b 0) (c p • b 1)) •
        mixedStressCovector N.stress (a p • orig) (a p • orig) =
      (m p*(1/2:ℝ)*N.groundEnergy p.1 orig (b 0) (b 1)) • mixedStressCovector N.stress orig orig
    rw [energy,mixed,smul_smul,← balance]
    congr 1
    ring
  · exact (native_sample_radial N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
      (ξ₀ (base p)) (G.right (base p)) (G.left (base p)) (G.hessian (base p))
      (G.physical (base p) hpO.1) (a p) (c p) ht hc.ne').2

theorem exists_balanced_radial_field_with_ground (G : NativeAngularField N eb₀ dRow ξ₀ o₀) :
    ∃ R : NativeAngularField N eb₀ dRow (fun p => radialFactor p • ξ₀ (radialBasePoint p))
        (o₀.1,(o₀.2,0)),
      R.guard = radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p} ∧
      (∀ p, R.hessian p = radialFactor p • G.hessian (radialBasePoint p)) ∧
      (∀ p,0<radialFactor p → ∀l:Fin 2,R.realGround l p =
        radialGroundGain n (radialFactor p) • G.realGround l (radialBasePoint p)) ∧
      ∀ p ∈ R.guard, R.unitColumn p = G.unitColumn (radialBasePoint p) ∧
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (radialFactor p • ξ₀ (radialBasePoint p)) (R.right p) (R.left p) (R.hessian p) =
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (ξ₀ (radialBasePoint p)) (G.right (radialBasePoint p))
          (G.left (radialBasePoint p)) (G.hessian (radialBasePoint p)) := by
  obtain ⟨R,_,ground⟩:=exists_balanced_radial_field_with_frames N G
  exact ⟨R,ground⟩

/-- Forget only the explicit formula for the two ground polarizations. -/
theorem exists_balanced_radial_field (G : NativeAngularField N eb₀ dRow ξ₀ o₀) :
    ∃ R : NativeAngularField N eb₀ dRow (fun p => radialFactor p • ξ₀ (radialBasePoint p))
        (o₀.1,(o₀.2,0)),
      R.guard = radialBasePoint ⁻¹' G.guard ∩ {p | 0 < radialFactor p} ∧
      (∀ p, R.hessian p = radialFactor p • G.hessian (radialBasePoint p)) ∧
      ∀ p ∈ R.guard, R.unitColumn p = G.unitColumn (radialBasePoint p) ∧
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (radialFactor p • ξ₀ (radialBasePoint p)) (R.right p) (R.left p) (R.hessian p) =
        nativePhysicalRatio N.stress (N.metric p.1) eb₀ (N.row p.1) (dRow p.1)
          (ξ₀ (radialBasePoint p)) (G.right (radialBasePoint p))
          (G.left (radialBasePoint p)) (G.hessian (radialBasePoint p)) := by
  obtain ⟨R,guard,hessian,_,law⟩:=exists_balanced_radial_field_with_ground N G
  exact ⟨R,guard,hessian,law⟩

end RadialField

private theorem radialHessianForm_smul (α : ℝ) (H : Matrix (Fin n) (Fin n) ℂ)
    (part : ℂ →L[ℝ] ℝ) :
    markHessianForm (α • H) (EuclideanSpace.equiv (Fin n) ℝ) part =
      α • markHessianForm H (EuclideanSpace.equiv (Fin n) ℝ) part := by
  ext u v
  let coord : Model → (Fin n → ℝ) := fun x => (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap x
  change part (materialPhaseBilinear (α • H) (coord u) (coord v)) =
    α * part (materialPhaseBilinear H (coord u) (coord v))
  rw [materialPhaseBilinear_apply, materialPhaseBilinear_apply]
  have hSm : (fun i => (coord u i : ℂ)) ⬝ᵥ
      ((α • H) *ᵥ fun j => (coord v j : ℂ)) =
      α • ((fun i => (coord u i : ℂ)) ⬝ᵥ
        (H *ᵥ fun j => (coord v j : ℂ))) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hSm, map_smul, smul_eq_mul]

def nativeRadialAngularKey {k : ℕ} (K : Set (NativeMarkSource 96 k)) (t : nativeRadialBody K) : K :=
  ⟨(nativeRadialSourceSplit k t.val).1,t.property.1⟩

theorem nativeRadialAngularKey_continuous {k : ℕ} (K : Set (NativeMarkSource 96 k)) :
    Continuous (nativeRadialAngularKey K) :=
  (continuous_fst.comp ((nativeRadialSourceSplit k).continuous.comp continuous_subtype_val)).subtype_mk _

/-- The newly elected sheet has precisely the product of the original
angular Haar measure and Lebesgue measure on the fixed radial interval.
In particular its angular marginal has the original unnormalised mass. -/
theorem nativeRadialLaw_joint {k : ℕ} (μ : Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure]
    (K : Set (NativeMarkSource 96 k)) (hK : IsCompact K) :
    (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)).map
      (fun t : nativeRadialBody K => nativeRadialSourceSplit k t.val) =
      (μ.restrict K).prod ((volume : Measure ℝ).restrict nativeRadialInterval) := by
  letI := nativeRadialLaw_haar μ
  let L := nativeRadialSourceSplit k
  have whole := (compactMaterialHaar_spec (nativeRadialBody K) (nativeRadialLaw μ)
    (nativeRadialBody_compact hK)).2
  have pre : L.symm ⁻¹' nativeRadialBody K = K ×ˢ nativeRadialInterval := by
    ext p
    simp [nativeRadialBody,L]
  rw [show (fun t : nativeRadialBody K => nativeRadialSourceSplit k t.val) =
      (L : _ → _) ∘ Subtype.val from rfl,
    ←Measure.map_map L.continuous.measurable measurable_subtype_coe,whole]
  change ((Measure.map L.symm (μ.prod volume)).restrict (nativeRadialBody K)).map L = _
  rw [Measure.restrict_map L.symm.continuous.measurable (nativeRadialBody_compact hK).measurableSet,
    pre,Measure.map_map L.continuous.measurable L.symm.continuous.measurable,
    show (L : _ → _) ∘ L.symm = id from funext L.apply_symm_apply,Measure.map_id,
    Measure.prod_restrict]

theorem nativeRadialLaw_angular {k : ℕ} (μ : Measure (NativeMarkSource 96 k)) [μ.IsAddHaarMeasure]
    (K : Set (NativeMarkSource 96 k)) (hK : IsCompact K) :
    (compactMaterialHaar (nativeRadialBody K) (nativeRadialLaw μ)).map (nativeRadialAngularKey K) =
      compactMaterialHaar K μ := by
  have embed := MeasurableEmbedding.subtype_coe hK.measurableSet
  apply embed.map_injective
  rw [Measure.map_map embed.measurable (nativeRadialAngularKey_continuous K).measurable,
    (compactMaterialHaar_spec K μ hK).2]
  change Measure.map (Prod.fst ∘ (fun t : nativeRadialBody K => nativeRadialSourceSplit k t.val)) _ = _
  rw [show (Prod.fst ∘ (fun t : nativeRadialBody K => nativeRadialSourceSplit k t.val)) =
      Prod.fst ∘ ((nativeRadialSourceSplit k : _ → _) ∘ Subtype.val) from rfl,
    ←Measure.map_map measurable_fst ((nativeRadialSourceSplit k).continuous.measurable.comp measurable_subtype_coe),
    show ((nativeRadialSourceSplit k : _ → _) ∘ Subtype.val) =
      (fun t : nativeRadialBody K => nativeRadialSourceSplit k t.val) from rfl,
    nativeRadialLaw_joint μ K hK,Measure.map_fst_prod,Measure.restrict_apply_univ,
    nativeRadialInterval_mass,one_smul]

/-- Elect the joint sheet before the spatial Gaussian plans are selected.
Its column descends pointwise to the old angular mark, while its phase
runs over an actual interval of length `r` on every directional fiber. -/
theorem MaterialHaarField.radial_parameters_with_pair {eb : Basis (Fin n) ℝ Model} {k : ℕ}
    {K : Set (NativeMarkSource 96 k)} {O : Set Model} {r : ℝ} (hr : 0<r)
    {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {mark : Model→K→MeanAngularMark n}
    (shader : MaterialHaarField N eb k K O r mark) :
    ∃ mark' : Model→nativeRadialBody K→MeanAngularMark n,
      ∃ shader' : MaterialHaarField N eb (k+1) (nativeRadialBody K) O r mark',
        (∀z:Model,∀shift:NativeMarkSource 96 (k+1),
          let read:=nativeRadialSourceSplit k shift
          let α:=1+r/2+read.2
          0<α → shader'.gaussianParameters z shift =
            radialGaussianParameters n α (shader.gaussianParameters z read.1) ∧
            let oldPair:=shader.physicalPairAtShift z read.1
            shader'.physicalPairAtShift z shift=((oldPair.1.1,α • oldPair.1.2),α • oldPair.2)) ∧
        ∀z∈O,∀t:nativeRadialBody K,
          let key := nativeRadialAngularKey K t
          let old := (z,shader.offset z+r • key.val)
          let node := (z,shader'.offset z+r • t.val)
          let α := 1+r*((nativeRadialSourceSplit k t.val).2+1/2)
          shader'.frequency node=α • shader.frequency old ∧
          shader'.angular.hessian node=α • shader.angular.hessian old ∧
          N.primaryIntegrand z (mark' z t)=N.primaryIntegrand z (mark z key) ∧
          nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
            (shader'.frequency node) (shader'.angular.right node) (shader'.angular.left node)
            (shader'.angular.hessian node) =
          nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
            (shader.frequency old) (shader.angular.right old) (shader.angular.left old)
            (shader.angular.hessian old) := by
  classical
  let L := nativeRadialSourceSplit k
  let point := fun p : Model × NativeMarkSource 96 (k+1) => (p.1,L p.2)
  have sPoint : ContDiff ℝ ∞ point := contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)
  obtain ⟨R,frames,guard,hessian,ground,column⟩ := exists_balanced_radial_field_with_frames N shader.angular
  let anchor := (shader.anchor.1,L.symm (shader.anchor.2,0))
  let frequency := fun p => radialFactor (point p) • shader.frequency (radialBasePoint (point p))
  have atAnchor : point anchor = (shader.anchor.1,(shader.anchor.2,0)) := by simp [point,anchor]
  let field : NativeAngularField N eb (fderiv ℝ N.row) frequency anchor :=
    { guard := point ⁻¹' R.guard
      isOpen_guard := R.isOpen_guard.preimage sPoint.continuous
      anchor := by show point anchor ∈ R.guard; rw [atAnchor]; exact R.anchor
      inDomain := fun p hp => R.inDomain (point p) hp
      right := fun p => R.right (point p)
      left := fun p => R.left (point p)
      hessian := fun p => R.hessian (point p)
      face := R.face.comp sPoint.contDiffOn (fun _ hp => hp)
      smoothRight := fun j => (R.smoothRight j).comp sPoint.contDiffOn (fun _ hp => hp)
      smoothLeft := fun j => (R.smoothLeft j).comp sPoint.contDiffOn (fun _ hp => hp)
      smoothHessian := R.smoothHessian.comp sPoint.contDiffOn (fun _ hp => hp)
      physical := fun p hp => R.physical (point p) hp }
  let off := fun z => L.symm (shader.offset z,r/2)
  let eval := fun z (t:nativeRadialBody K) => (z,off z+r • t.val)
  let val := fun z (t:nativeRadialBody K) => (z,shader.offset z+r • (nativeRadialAngularKey K t).val)
  let α := fun (t:nativeRadialBody K) => 1+r*((L t.val).2+1/2)
  have base (z : Model) (t:nativeRadialBody K) : radialBasePoint (point (eval z t))=val z t := by
    simp [radialBasePoint,point,eval,val,off,nativeRadialAngularKey,L]
  have factor (z : Model) (t:nativeRadialBody K) : radialFactor (point (eval z t))=α t := by
    simp [radialFactor,point,eval,off,α]
    ring
  have inside z (hz:z∈O) (t:nativeRadialBody K) : point (eval z t)∈R.guard := by
    rw [guard]
    refine ⟨by show radialBasePoint (point (eval z t)) ∈ shader.angular.guard; rw [base z t]; exact shader.inside z hz _, ?_⟩
    change 0<radialFactor (point (eval z t))
    rw [factor]
    have low : -(1/2:ℝ)≤(L t.val).2 := t.property.2.1
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hr.le (by linarith))
  let mark' := fun z t => N.complexColumnMark z (frequency (eval z t)) (field.right (eval z t) 0)
    (field.right (eval z t) 1) (field.gaussianMass (eval z t))
  let shader' : MaterialHaarField N eb (k+1) (nativeRadialBody K) O r mark' :=
    { anchor := anchor,frequency := frequency,angular := field,offset := off
      offsetSmooth := L.symm.contDiff.comp_contDiffOn (shader.offsetSmooth.prodMk contDiffOn_const)
      inside := inside,realizes := fun _ _ _ => rfl }
  refine ⟨mark',shader',?_,?_⟩
  · intro z shift read α pos
    let p := (z,off z+shift)
    have old : radialBasePoint (point p)=(z,shader.offset z+read.1) := by
      simp [p,radialBasePoint,point,off,read,L]
    have radial : radialFactor (point p)=α := by
      dsimp only [radialFactor,point,p,off,α,read]
      rw [map_add,L.apply_symm_apply]
      simp; ring
    have hess := hessian (point p)
    have gvec (l:Fin 2) := ground (point p) (radial.symm ▸ pos) l
    constructor
    · change (frequency p,(markHessianForm (R.hessian (point p)) _ Complex.imCLM,
        (markHessianForm (R.hessian (point p)) _ Complex.reCLM,
        (R.realGround 0 (point p),R.realGround 1 (point p)))))=_
      simp only [frequency,hess,gvec,radial,old,radialHessianForm_smul]
      rfl
    · let x:=(z,shader.offset z+read.1)
      let c:=radialGroundGain n α/α
      have prim : R.right (point p)=(fun i=>c • shader.angular.right x i) ∧
          R.left (point p)=(fun i=>c⁻¹ • shader.angular.left x i) := by
        simpa only [radial,old] using frames (point p)
      have phase : frequency p=α • shader.frequency x := by simp only [frequency,radial,old,x]
      have hess' : R.hessian (point p)=α • shader.angular.hessian x := by
        simpa only [radial,old] using hess
      have symmPair:=native_pair_radial N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
        (shader.frequency x) (shader.angular.right x) (shader.angular.left x) α c
        (div_pos (radialGroundGain_pos n pos) pos).ne'
      change (nativePhysicalPair N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
        (frequency p) (R.right (point p)) (R.left (point p)),R.hessian (point p))=_
      rw [phase,prim.1,prim.2,symmPair,hess']
      rfl
  intro z hz t
  have hit := column (point (eval z t)) (inside z hz t)
  refine ⟨?_,?_,?_,?_⟩
  · change radialFactor (point (eval z t)) • shader.frequency (radialBasePoint (point (eval z t))) = _
    rw [factor,base]
  · change R.hessian (point (eval z t))=_
    rw [hessian,factor,base]
  · rw [shader.realizes z hz (nativeRadialAngularKey K t)]
    change N.primaryIntegrand z (N.complexColumnMark _ _ _ _ _) =
      N.primaryIntegrand z (N.complexColumnMark _ _ _ _ _)
    rw [N.complexColumnMark_value,N.complexColumnMark_value]
    change R.unitColumn (point (eval z t))=shader.angular.unitColumn (val z t)
    rw [hit.1,base]
  · change nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
        (radialFactor (point (eval z t)) • shader.frequency (radialBasePoint (point (eval z t))))
        (R.right (point (eval z t))) (R.left (point (eval z t))) (R.hessian (point (eval z t))) =
      nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
        (shader.frequency (val z t)) (shader.angular.right (val z t))
        (shader.angular.left (val z t)) (shader.angular.hessian (val z t))
    simpa only [base] using hit.2

theorem MaterialHaarField.radial_parameters {eb : Basis (Fin n) ℝ Model} {k : ℕ}
    {K : Set (NativeMarkSource 96 k)} {O : Set Model} {r : ℝ} (hr : 0<r)
    {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {mark : Model→K→MeanAngularMark n}
    (shader : MaterialHaarField N eb k K O r mark) :
    ∃ mark' : Model→nativeRadialBody K→MeanAngularMark n,
      ∃ shader' : MaterialHaarField N eb (k+1) (nativeRadialBody K) O r mark',
        (∀z:Model,∀shift:NativeMarkSource 96 (k+1),
          let read:=nativeRadialSourceSplit k shift
          let α:=1+r/2+read.2
          0<α → shader'.gaussianParameters z shift =
            radialGaussianParameters n α (shader.gaussianParameters z read.1)) ∧
        ∀z∈O,∀t:nativeRadialBody K,
          let key := nativeRadialAngularKey K t
          let old := (z,shader.offset z+r • key.val)
          let node := (z,shader'.offset z+r • t.val)
          let α := 1+r*((nativeRadialSourceSplit k t.val).2+1/2)
          shader'.frequency node=α • shader.frequency old ∧
          shader'.angular.hessian node=α • shader.angular.hessian old ∧
          N.primaryIntegrand z (mark' z t)=N.primaryIntegrand z (mark z key) ∧
          nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
            (shader'.frequency node) (shader'.angular.right node) (shader'.angular.left node)
            (shader'.angular.hessian node) =
          nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
            (shader.frequency old) (shader.angular.right old) (shader.angular.left old)
            (shader.angular.hessian old) := by
  obtain ⟨mark',field,formula,realized⟩:=shader.radial_parameters_with_pair hr
  exact ⟨mark',field,fun z shift h=>(formula z shift h).1,realized⟩

/-- The same elected radial shader, retaining just the physical source,
its mass-balanced column, spectrum and Hessian. -/
theorem MaterialHaarField.radial {eb : Basis (Fin n) ℝ Model} {k : ℕ}
    {K : Set (NativeMarkSource 96 k)} {O : Set Model} {r : ℝ} (hr : 0<r)
    {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ} {mark : Model→K→MeanAngularMark n}
    (shader : MaterialHaarField N eb k K O r mark) :
    ∃ mark' : Model→nativeRadialBody K→MeanAngularMark n,
      ∃ shader' : MaterialHaarField N eb (k+1) (nativeRadialBody K) O r mark',
        ∀z∈O,∀t:nativeRadialBody K,
          let key := nativeRadialAngularKey K t
          let old := (z,shader.offset z+r • key.val)
          let node := (z,shader'.offset z+r • t.val)
          let α := 1+r*((nativeRadialSourceSplit k t.val).2+1/2)
          shader'.frequency node=α • shader.frequency old ∧
          shader'.angular.hessian node=α • shader.angular.hessian old ∧
          N.primaryIntegrand z (mark' z t)=N.primaryIntegrand z (mark z key) ∧
          nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
            (shader'.frequency node) (shader'.angular.right node) (shader'.angular.left node)
            (shader'.angular.hessian node) =
          nativePhysicalRatio N.stress (N.metric z) eb (N.row z) (fderiv ℝ N.row z)
            (shader.frequency old) (shader.angular.right old) (shader.angular.left old)
            (shader.angular.hessian old) := by
  obtain ⟨mark',shader',_,read⟩:=shader.radial_parameters hr
  exact ⟨mark',shader',read⟩


section ReadMaterialRoom

variable {H : Type*} {μ : H → ∀ k, Measure (NativeMarkSource 96 k)}
  {body : H → ∀ k, Set (NativeMarkSource 96 k)} {y : CriticalEmbedding.E n}
  {N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ}
  (P : MaterialHaarRoom μ body N y)

def MaterialHaarRoom.menu (z : Model) (hz : z∈P.window) :
    PhysicalMeanMenu N z (P.inDomain hz) (Σ j : Fin P.count,body (P.sheet j) (P.arity j)) :=
  physical_tagged_menu (hy:=P.inDomain hz) P.positiveCount
    ((P.graph.fiberEquiv z (P.inGraph hz)).symm.trans P.coordinates)
    (fun j => body (P.sheet j) (P.arity j)) P.sheetLaw (fun j => P.mark j z) (P.integrable z hz)

theorem MaterialHaarRoom.menu_column (z : Model) (hz : z∈P.window) (j : Fin P.count) :
    (P.menu z hz).column j=N.primaryColumn z (P.sheetLaw j) (P.mark j z) :=
  physical_tagged_column (hy:=P.inDomain hz) P.positiveCount
    ((P.graph.fiberEquiv z (P.inGraph hz)).symm.trans P.coordinates)
    (fun j => body (P.sheet j) (P.arity j)) P.sheetLaw (fun j => P.mark j z) (P.integrable z hz) j

def MaterialHaarRoom.vector (z : Model) (j : Fin P.count) : CriticalEmbedding.E n :=
  nativeMeanGraphRead N P.graph P.coordinates z (N.primaryColumn z (P.sheetLaw j) (P.mark j z))

theorem MaterialHaarRoom.vector_eq (z : Model) (hz : z∈P.window) (j : Fin P.count) :
    P.vector z j=(P.menu z hz).vector j := by
  unfold MaterialHaarRoom.vector
  rw [← P.menu_column z hz]
  exact nativeMeanGraphRead_menu N P.graph z (P.inDomain hz) (P.inGraph hz) (P.menu z hz)
    P.coordinates rfl j


theorem MaterialHaarRoom.vector_smooth (j : Fin P.count) :
    ContDiffOn ℝ ∞ (fun z => P.vector z j) P.window :=
  nativeMeanGraphColumn_smooth N P.graph P.coordinates P.window id contDiffOn_id
    (fun _ hz => P.inDomain hz) _ (P.regular j)

/-- One positive hull bound works on an open material neighborhood. Its
exponential weights and the cover's selected coefficients use exactly the
same projected columns as the original compact Haar integrals. -/
theorem MaterialHaarRoom.signed_cover (atCenter : (P.menu y P.atCenter).Signed) :
    ∃ O : Set Model,IsOpen O ∧ y∈O ∧ O⊆P.window ∧ ∃ a>0,
      (∀ z∈O,Metric.closedBall (0 : CriticalEmbedding.E n) a⊆convexHull ℝ (range (P.vector z))) ∧
      (∀ j,ContDiffOn ℝ ∞ (fun z => Real.exp (inner ℝ (P.vector z j)
        (matrixExponentialMomentInverse (P.vector z) 0))) O) ∧
      ∀ z,∀ hz : z∈O,∃ hz' : z∈P.window,
        let menu := P.menu z hz'
        menu.Signed ∧ (∑ j,menu.positiveWeight j • menu.vector j=0) ∧
          ∃ A : PhysicalMeanCover N z (P.inDomain hz') (Σ j : Fin P.count,body (P.sheet j) (P.arity j)),
            (∀ i,A.menu i=menu) ∧ ∀ (b : ℕ) (C : ℝ) (T : StrongDual ℝ Vg) (v : (N.row z).ker),
              A.leading (A.selected b C T) v=T v := by
  letI : Nonempty (Fin P.count) := ⟨⟨0,P.positiveCount⟩⟩
  have atY : ∀ u : CriticalEmbedding.E n,u≠0 → ∃ j, 0 < inner ℝ (P.vector y j) u := by
    intro u hu
    obtain ⟨j,hj⟩ := atCenter u hu
    exact ⟨j,(P.vector_eq y P.atCenter j).symm ▸ hj⟩
  obtain ⟨O, op, yo, sub, a, ha, _, hHull, signed⟩ :=
    exists_nativeMean_signed_window P.window P.openWindow P.vector P.vector_smooth y P.atCenter atY
  refine ⟨O, op, yo, sub, a, ha, hHull, fun j => positive_mean_weights_smooth_on O op P.vector
    (fun l => (P.vector_smooth l).mono sub) signed j,?_⟩
  intro z hz
  have hz' := sub hz
  have h : (P.menu z hz').Signed := by
    intro u hu
    obtain ⟨j,hj⟩ := signed z hz u hu
    exact ⟨j,(P.vector_eq z hz' j) ▸ hj⟩
  refine ⟨hz',h,?_,?_⟩
  · exact (P.menu z hz').positiveWeight_moment h
  · obtain ⟨_,_,_,A,same,select⟩ := signed_physical_cover (P.menu z hz') h
    exact ⟨A,same,select⟩



/-- The raw data in the finite-template mean selection theorem. All exterior
labels read the same original physical menu. The mask and guard of its
single partition member are both one. -/
def MaterialHaarRoom.templateRaw {m:ℕ} (slots:Fin m≃Fin P.count) (z:Model) (_:Fin m) :
    (Fin m→StrongDual ℝ Vg) × ((StrongDual ℝ Vg→L[ℝ]CriticalEmbedding.E n) × (ℝ×ℝ)) :=
  (fun j=>N.primaryColumn z (P.sheetLaw (slots j)) (P.mark (slots j) z),
    nativeMeanGraphRead N P.graph P.coordinates z,1,1)

theorem MaterialHaarRoom.templateRaw_smooth {m:ℕ} (slots:Fin m≃Fin P.count) :
    ContDiffOn ℝ ∞ (P.templateRaw slots) P.window := by
  apply contDiffOn_pi.mpr
  intro _
  exact (contDiffOn_pi.mpr (fun j=>P.regular (slots j))).prodMk
    (((nativeMeanGraphRead_smooth N P.graph P.coordinates).mono P.inDomain).prodMk
      ((contDiffOn_const (c := (1 : ℝ))).prodMk (contDiffOn_const (c := (1 : ℝ)))))

/-- The same physical Gaussian family and its selected source labels read
the finite template through the actual kernel coordinates of its equation. -/
structure MaterialHaarRoom.FamilyReadings {m k:ℕ} (slots:Fin m≃Fin P.count)
    {I₀:Type*} [Fintype I₀] {site:MixedPhysicalSite (ℕ⊕ℕ) I₀ n M} {idx:I₀}
    {N₁:NormalMeanChart Vg k site.G (site.chart idx) site.slope}
    {A₀:Type*} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀]
    [MeasurableSpace A₀] [BorelSpace A₀] {body₀:Set A₀}
    {A:(z:N₁.domain)→PhysicalMeanCover N₁ z.val z.property body₀}
    (family:SpatialGaussianFamily (site:=site) (i:=idx) A (Fin P.count)) where
  coordinate : (z:N₁.domain)→(N₁.row z.val).ker≃L[ℝ]CriticalEmbedding.E n
  enumeration : (z:N₁.domain)→(a:Fin m)→Fin m≃Fin (((A z).menu (family.labels z (slots a)).1).count)
  label : ∀ z a,enumeration z a a=(family.labels z (slots a)).2
  column : ∀ z a j,(P.templateRaw slots z.val a).1 j=
    ((A z).menu (family.labels z (slots a)).1).column (enumeration z a j)
  read : ∀ z a (H:StrongDual ℝ Vg),(P.templateRaw slots z.val a).2.1 H=
    coordinate z (N₁.projectMean z.val z.property H)
  mask : ∀ z a,(P.templateRaw slots z.val a).2.2.1=(A z).mask (family.labels z (slots a)).1
  guard : ∀ z a,(P.templateRaw slots z.val a).2.2.2=(A z).guard (family.labels z (slots a)).1

open GlobalEmbedding.Offline CriticalEmbedding.Convergence CriticalEmbedding.NewBatch09 in
/-- The integral equation on a divided site retains its original plans, measures, and selected source labels. -/
def MaterialHaarRoom.PhysicalMeanPrice {m₀:ℕ} (slots:Fin m₀≃Fin P.count)
    {I₀:Type*} [Fintype I₀] (site:MixedPhysicalSite (ℕ⊕ℕ) I₀ n M) (idx:I₀)
    (J:ℕ) (v:{t:ℝ // 0<t}) (scalar price:ℝ) (keepFloor:Bool:=false) : Prop :=
  ∀ (k:ℕ) (equation:NormalMeanChart Vg k site.G (site.chart idx) site.slope),
    equation.stress=N.stress → equation.domain⊆P.window →
  ∀ (angle:Type) [NormedAddCommGroup angle] [NormedSpace ℝ angle] [FiniteDimensional ℝ angle]
    [MeasurableSpace angle] [BorelSpace angle] (angularBody:Set angle)
    (cover:(z:equation.domain)→PhysicalMeanCover equation z.val z.property angularBody)
    (family:SpatialGaussianFamily (site:=site) (i:=idx) cover (Fin P.count))
    (pol:∀ j,GaussianSourcePlan.EnergyAgreement (family.plan j) (family.measureData j)),
    P.FamilyReadings slots family →
    ForcingJet J v equation.domain (equation.domain∩site.obs idx)
      (equation.materialMeanDifference cover (family.table pol) site.demand scalar 0) price ∧
    (∀ z:equation.domain,z.val∈site.obs idx→∀ j:Fin P.count,
      (cover z).guard (family.labels z j).1=1 →
      let coefficient:=(cover z).selected 0 scalar (equation.readGlobalMeanTensor site.demand z.val)
        (family.labels z j).1 (family.labels z j).2
      if keepFloor then 1≤coefficient else 0<coefficient) ∧ price≤price*site.δ^(-1:ℝ)

/-- The spectral ratio evaluated from the actual shader on its
own sheet of the physical Haar menu. -/
def MaterialHaarRoom.fieldRatio (j:Fin P.count) (z:Model) (t:body (P.sheet j) (P.arity j)) : ℝ :=
  let field:=P.original j
  let atMark:=(z,field.offset z+P.samplingRadius • t.val)
  nativePhysicalRatio N.stress (N.metric z) P.basis (N.row z) (fderiv ℝ N.row z)
    (field.frequency atMark) (field.angular.right atMark) (field.angular.left atMark)
    (field.angular.hessian atMark)

/-- The radial variable is added at the menu election, before choosing a
plan, energy certificate or spatial family. The same material domain,
coordinate graph, label list and full projected columns therefore feed
the original spatial-family constructor. Each new actual frequency has
its own affine radial coordinate in that constructor's sheet. -/
theorem MaterialHaarRoom.radial_purchase_with_parameters
    (haar : ∀ h k,(μ h k).IsAddHaarMeasure) (compact : ∀h k,IsCompact (body h k)) :
    ∃ P' : MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N y,
      ∃ labels : Fin P.count ≃ Fin P'.count,
        P.RadialGaussianReadings P' labels ∧ P'.window=P.window ∧ P'.samplingRadius=P.samplingRadius ∧ P'.basis=P.basis ∧
        P'.coordinates=P.coordinates ∧ P'.graph=P.graph ∧
        (∀ j,P'.arity (labels j)=P.arity j+1 ∧ P'.sheet (labels j)=P.sheet j) ∧
        (∀ z∈P.window,∀ j,
          N.primaryColumn z (P'.sheetLaw (labels j)) (P'.mark (labels j) z)=
            N.primaryColumn z (P.sheetLaw j) (P.mark j z) ∧ P'.vector z (labels j)=P.vector z j) ∧
        (∀ m₀ (slots : Fin m₀ ≃ Fin P.count),EqOn (P'.templateRaw (slots.trans labels)) (P.templateRaw slots) P.window) ∧
        (∀ m₀ (slots : Fin m₀ ≃ Fin P.count) (I₀ : Type*) [Fintype I₀]
            (site : MixedPhysicalSite (ℕ⊕ℕ) I₀ n M) (idx : I₀) J v scalar price keep,
          P.PhysicalMeanPrice slots site idx J v scalar price keep →
          P'.PhysicalMeanPrice (slots.trans labels) site idx J v scalar price keep) ∧
        ∀ j,
          let old := P.original j
          let fresh := P'.original (labels j)
          ∃ read : nativeRadialBody (body (P.sheet j) (P.arity j)) ≃ᵐ
                    nativeRadialBodies body (P'.sheet (labels j)) (P'.arity (labels j)),
            MeasurePreserving read
              (compactMaterialHaar (nativeRadialBody (body (P.sheet j) (P.arity j)))
                (nativeRadialLaw (μ (P.sheet j) (P.arity j)))) (P'.sheetLaw (labels j)) ∧
            ∀ z∈P.window,∀ t,let key := nativeRadialAngularKey _ t
              let p := (z,old.offset z+P.samplingRadius • key.val)
              let q := (z,fresh.offset z+P'.samplingRadius • (read t).val)
              let α := 1+P.samplingRadius*((nativeRadialSourceSplit _ t.val).2+1/2)
              fresh.frequency q=α • old.frequency p ∧
              fresh.angular.hessian q=α • old.angular.hessian p ∧
              N.primaryIntegrand z (P'.mark (labels j) z (read t))=N.primaryIntegrand z (P.mark j z key) ∧
              nativePhysicalRatio N.stress (N.metric z) P'.basis (N.row z) (fderiv ℝ N.row z)
                (fresh.frequency q) (fresh.angular.right q) (fresh.angular.left q) (fresh.angular.hessian q) =
              nativePhysicalRatio N.stress (N.metric z) P.basis (N.row z) (fderiv ℝ N.row z)
                (old.frequency p) (old.angular.right p) (old.angular.left p) (old.angular.hessian p) := by
  classical
  letI (h : H) (k : ℕ) : (μ h k).IsAddHaarMeasure := haar h k
  let K := fun j : Fin P.count => body (P.sheet j) (P.arity j)
  let μ₀ := fun j : Fin P.count => μ (P.sheet j) (P.arity j)
  let law := fun j : Fin P.count => compactMaterialHaar (nativeRadialBody (K j)) (nativeRadialLaw (μ₀ j))
  choose marks shaders parameters reading using fun j : Fin P.count => (P.original j).radial_parameters_with_pair P.radius_pos
  have proj (j : Fin P.count) : (law j).map (nativeRadialAngularKey (K j))=P.sheetLaw j :=
    nativeRadialLaw_angular (μ₀ j) (K j) (compact _ _)
  have int (z : Model) (hz : z∈P.window) (j : Fin P.count) :
      Integrable (fun t => N.primaryIntegrand z (marks j z t)) (law j) := by
    have h := P.integrable z hz j
    change Integrable (fun t => N.primaryIntegrand z (P.mark j z t)) (P.sheetLaw j) at h
    rw [←proj j] at h
    apply (h.comp_measurable (nativeRadialAngularKey_continuous (K j)).measurable).congr
    exact ae_of_all _ fun t => (reading j z hz t).2.2.1.symm
  have column (z : Model) (hz : z∈P.window) (j : Fin P.count) :
      N.primaryColumn z (law j) (marks j z)=N.primaryColumn z (P.sheetLaw j) (P.mark j z) := by
    change (∫t,N.primaryIntegrand z (marks j z t) ∂law j)=
      ∫t,N.primaryIntegrand z (P.mark j z t) ∂P.sheetLaw j
    have h := P.integrable z hz j
    change Integrable (fun t => N.primaryIntegrand z (P.mark j z t)) (P.sheetLaw j) at h
    rw [←proj j] at h ⊢
    rw [integral_map (nativeRadialAngularKey_continuous (K j)).measurable.aemeasurable h.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun t => (reading j z hz t).2.2.1)
  let P' : MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N y :=
    { count:=P.count,positiveCount:=P.positiveCount,sheet:=P.sheet,arity:=fun j => P.arity j+1
      mark:=marks,graph:=P.graph,coordinates:=P.coordinates,window:=P.window,openWindow:=P.openWindow
      atCenter:=P.atCenter,basis:=P.basis,samplingRadius:=P.samplingRadius,radius_pos:=P.radius_pos
      original:=shaders,inGraph:=P.inGraph,inDomain:=P.inDomain
      mass:=fun j => by
        have h := congrArg (fun ν : Measure (K j) => ν univ) (proj j)
        rw [Measure.map_apply (nativeRadialAngularKey_continuous (K j)).measurable MeasurableSet.univ,
          preimage_univ] at h
        exact h.symm ▸ P.mass j
      integrable:=int
      regular:=fun j => (P.regular j).congr (fun z hz => column z hz j) }
  have rawEq {m₀ : ℕ} (slots : Fin m₀ ≃ Fin P.count) :
      EqOn (P'.templateRaw slots) (P.templateRaw slots) P.window := by
    intro z hz
    funext a
    unfold MaterialHaarRoom.templateRaw
    exact Prod.ext (funext fun j => column z hz (slots j)) rfl
  refine ⟨P',Equiv.refl _,?_,rfl,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩,?_,fun _ slots => rawEq slots,?_,?_⟩
  · intro j
    exact ⟨LinearIsometryEquiv.refl ℝ _,fun θ=>θ.property,parameters j⟩
  · intro z hz j
    refine ⟨column z hz j,?_⟩
    change nativeMeanGraphRead N P.graph P.coordinates z (N.primaryColumn z (law j) (marks j z))=_
    rw [column z hz j]
    rfl
  · intro m₀ slots I₀ _ site idx J v scalar price keep lawOld
    intro k equation stress sub angle _ _ _ _ _ K₁ covers family energy reads
    apply lawOld k equation stress sub angle K₁ covers family energy
    refine ⟨reads.coordinate, reads.enumeration, reads.label, ?_, ?_, ?_, ?_⟩
    · intro z a j
      have hrec := congrFun (rawEq slots (sub z.property)) a
      exact (congrArg (fun u => u.1 j) hrec).symm.trans (reads.column z a j)
    · intro z a H₀
      have hrec := congrFun (rawEq slots (sub z.property)) a
      exact (congrArg (fun u => u.2.1 H₀) hrec).symm.trans (reads.read z a H₀)
    · intro z a
      have hrec := congrFun (rawEq slots (sub z.property)) a
      exact (congrArg (fun u => u.2.2.1) hrec).symm.trans (reads.mask z a)
    · intro z a
      have hrec := congrFun (rawEq slots (sub z.property)) a
      exact (congrArg (fun u => u.2.2.2) hrec).symm.trans (reads.guard z a)
  · intro j
    exact ⟨MeasurableEquiv.refl _,MeasurePreserving.id _,reading j⟩

/-- Forget the extension of the uncut Gaussian formulas off the measured
angular support while retaining the same chosen room and law. -/
theorem MaterialHaarRoom.radial_purchase
    (haar : ∀ h k,(μ h k).IsAddHaarMeasure) (compact : ∀h k,IsCompact (body h k)) :
    ∃ P' : MaterialHaarRoom (nativeRadialLaws μ) (nativeRadialBodies body) N y,
      ∃ labels : Fin P.count ≃ Fin P'.count,
        P'.window=P.window ∧ P'.samplingRadius=P.samplingRadius ∧ P'.basis=P.basis ∧
        P'.coordinates=P.coordinates ∧ P'.graph=P.graph ∧
        (∀ j,P'.arity (labels j)=P.arity j+1 ∧ P'.sheet (labels j)=P.sheet j) ∧
        (∀ z∈P.window,∀ j,
          N.primaryColumn z (P'.sheetLaw (labels j)) (P'.mark (labels j) z)=
            N.primaryColumn z (P.sheetLaw j) (P.mark j z) ∧ P'.vector z (labels j)=P.vector z j) ∧
        (∀ m₀ (slots : Fin m₀ ≃ Fin P.count),EqOn (P'.templateRaw (slots.trans labels)) (P.templateRaw slots) P.window) ∧
        (∀ m₀ (slots : Fin m₀ ≃ Fin P.count) (I₀ : Type*) [Fintype I₀]
            (site : MixedPhysicalSite (ℕ⊕ℕ) I₀ n M) (idx : I₀) J v scalar price keep,
          P.PhysicalMeanPrice slots site idx J v scalar price keep →
          P'.PhysicalMeanPrice (slots.trans labels) site idx J v scalar price keep) ∧
        ∀ j,
          let old := P.original j
          let fresh := P'.original (labels j)
          ∃ read : nativeRadialBody (body (P.sheet j) (P.arity j)) ≃ᵐ
                    nativeRadialBodies body (P'.sheet (labels j)) (P'.arity (labels j)),
            MeasurePreserving read
              (compactMaterialHaar (nativeRadialBody (body (P.sheet j) (P.arity j)))
                (nativeRadialLaw (μ (P.sheet j) (P.arity j)))) (P'.sheetLaw (labels j)) ∧
            ∀ z∈P.window,∀ t,let key := nativeRadialAngularKey _ t
              let p := (z,old.offset z+P.samplingRadius • key.val)
              let q := (z,fresh.offset z+P'.samplingRadius • (read t).val)
              let α := 1+P.samplingRadius*((nativeRadialSourceSplit _ t.val).2+1/2)
              fresh.frequency q=α • old.frequency p ∧
              fresh.angular.hessian q=α • old.angular.hessian p ∧
              N.primaryIntegrand z (P'.mark (labels j) z (read t))=N.primaryIntegrand z (P.mark j z key) ∧
              nativePhysicalRatio N.stress (N.metric z) P'.basis (N.row z) (fderiv ℝ N.row z)
                (fresh.frequency q) (fresh.angular.right q) (fresh.angular.left q) (fresh.angular.hessian q) =
              nativePhysicalRatio N.stress (N.metric z) P.basis (N.row z) (fderiv ℝ N.row z)
                (old.frequency p) (old.angular.right p) (old.angular.left p) (old.angular.hessian p) := by
  obtain ⟨P',labels,_,fields⟩:=P.radial_purchase_with_parameters haar compact
  exact ⟨P',labels,fields⟩

theorem MaterialHaarRoom.templateRaw_columns {m:ℕ} (slots:Fin m≃Fin P.count)
    (z:Model) (hz:z∈P.window) (a j:Fin m) :
    (P.templateRaw slots z a).1 j=(P.menu z hz).column (slots j) ∧
    (P.templateRaw slots z a).2.1 ((P.templateRaw slots z a).1 j)=P.vector z (slots j) ∧
    (∀ H:StrongDual ℝ Vg,(P.templateRaw slots z a).2.1 H=
      (P.menu z hz).coordinates (N.projectMean z (P.inDomain hz) H)) ∧
    (P.templateRaw slots z a).2.2=(1,1) := by
  exact ⟨(P.menu_column z hz (slots j)).symm,rfl,
    fun H=>nativeMeanGraphRead_same N P.graph P.coordinates z (P.inDomain hz) (P.inGraph hz) H,
    rfl⟩

theorem MaterialHaarRoom.templateRaw_bound {m:ℕ} (slots:Fin m≃Fin P.count)
    (z:Model) (hz:z∈P.window) (A B:ℝ) (ca:∀ j,‖(P.menu z hz).column j‖≤A)
    (cb:‖nativeMeanGraphRead N P.graph P.coordinates z‖≤B) :
    ‖P.templateRaw slots z‖≤max A (max B 1) := by
  have pos : 0≤max A (max B 1) := zero_le_one.trans ((le_max_right B 1).trans (le_max_right _ _))
  apply (pi_norm_le_iff_of_nonneg pos).mpr
  intro a
  simp only [MaterialHaarRoom.templateRaw,Prod.norm_def,max_le_iff,norm_one]
  refine ⟨(pi_norm_le_iff_of_nonneg pos).mpr ?_,cb.trans ((le_max_left _ _).trans
    (le_max_right _ _)),(le_max_right B 1).trans (le_max_right _ _),
    (le_max_right B 1).trans (le_max_right _ _)⟩
  intro j
  rw [←P.menu_column z hz (slots j)]
  exact (ca (slots j)).trans (le_max_left _ _)


theorem MaterialHaarRoom.templateRaw_weighted {m:ℕ} (slots:Fin m≃Fin P.count)
    {Z:Set Model} (inside:Z⊆P.window) (v:{t:ℝ // 0<t}) (J:ℕ) (C R:ℝ)
    (col:∀ j:Fin P.count,WeightedJetBound J v Z
      (fun z=>N.primaryColumn z (P.sheetLaw j) (P.mark j z)) C)
    (read:WeightedJetBound J v Z (nativeMeanGraphRead N P.graph P.coordinates) R) :
    WeightedJetBound J v Z (P.templateRaw slots) (max C (max R 1)) := by
  let column:=fun (_:Fin m) (z:Model) (j:Fin m)=>N.primaryColumn z (P.sheetLaw (slots j)) (P.mark (slots j) z)
  let reader:=fun _:Fin m=>nativeMeanGraphRead N P.graph P.coordinates
  let one:=fun (_:Fin m) (_:Model)=>(1:ℝ)
  have unitFee:WeightedJetBound J v Z (fun _:Model=>(1:ℝ)) 1 := by
    simpa only [norm_one] using weighted_jet_constant (1:ℝ) Z v J
  have paid := nativeMaterialRaw_weighted_jets (fun _:Fin m=>m) (fun _:Fin m=>n)
    column reader one one P.openWindow inside (fun _ j=>P.regular (slots j))
    (fun _=>(nativeMeanGraphRead_smooth N P.graph P.coordinates).mono P.inDomain)
    (fun _=>contDiffOn_const) (fun _=>contDiffOn_const) v J C R 1 1
    (col ⟨0,P.positiveCount⟩).1 read.1 zero_le_one zero_le_one
    (fun _ j=>col (slots j)) (fun _=>read) (fun _=>unitFee) (fun _=>unitFee)
  have hEq : nativeMaterialRaw (fun _:Fin m=>m) (fun _:Fin m=>n) column reader one one =
      P.templateRaw slots := rfl
  rw [← hEq]
  simpa only [max_self] using paid


/-- The support margin and the zeroth order vector bound are supplied
before the spatial neighborhood. Continuity of this actual finite family
only decides the neighborhood on which half of the margin persists. -/
theorem MaterialHaarRoom.uniform_hull_window (γ M₀:ℝ) (positive:0<γ)
    (floor:∀ u:CriticalEmbedding.E n,‖u‖=1 → ∃ j, γ ≤ inner ℝ (P.vector y j) u)
    (capped:∀ j,‖P.vector y j‖≤M₀) :
    ∃ W:Set Model,IsOpen W ∧ y∈W ∧ W⊆P.window ∧
      ∀ z∈W,(∀ j,‖P.vector z j‖≤M₀+γ/2) ∧
        (∀ u:CriticalEmbedding.E n,‖u‖=1 → ∃ j, γ/2 ≤ inner ℝ (P.vector z j) u) ∧
        Metric.closedBall (0:CriticalEmbedding.E n) (γ/2)⊆convexHull ℝ (range (P.vector z)) := by
  classical
  letI : Nonempty (Fin P.count) := ⟨⟨0,P.positiveCount⟩⟩
  let W := P.window ∩ (fun z=>P.vector z-P.vector y) ⁻¹' Metric.ball (0:Fin P.count→CriticalEmbedding.E n) (γ/2)
  have smooth : ContDiffOn ℝ ∞ P.vector P.window := contDiffOn_pi.mpr P.vector_smooth
  have op : IsOpen W :=
    (smooth.sub contDiffOn_const).continuousOn.isOpen_inter_preimage P.openWindow Metric.isOpen_ball
  refine ⟨W,op,⟨P.atCenter,by simpa [W] using half_pos positive⟩,inter_subset_left,?_⟩
  intro z hz
  have move (j:Fin P.count) : ‖P.vector z j-P.vector y j‖≤γ/2 := by
    have h : ‖P.vector z-P.vector y‖<γ/2 := by
      simpa only [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hz.2
    exact (norm_le_pi_norm (P.vector z-P.vector y) j).trans h.le
  have margin (u:CriticalEmbedding.E n) (hu:‖u‖=1) : ∃ j, γ/2 ≤ inner ℝ (P.vector z j) u := by
    obtain ⟨j,hj⟩ := floor u hu
    have err := real_inner_le_norm (P.vector y j-P.vector z j) u
    rw [inner_sub_left,hu,mul_one,norm_sub_rev] at err
    exact ⟨j,by linarith [move j]⟩
  refine ⟨?_,margin,closedBall_subset_convexHull_of_finite_support (P.vector z) (γ/2) ?_⟩
  · intro j
    calc
      ‖P.vector z j‖ ≤ ‖P.vector z j-P.vector y j‖+‖P.vector y j‖ :=
        by simpa only [sub_add_cancel] using norm_add_le (P.vector z j-P.vector y j) (P.vector y j)
      _ ≤ M₀+γ/2 := by linarith [move j,capped j]
  · intro u hu
    obtain ⟨j,hj⟩ := margin u hu
    exact ⟨j, by rw [real_inner_comm]; exact hj⟩


/-- The full array of physical covectors, the projection reader and
both mask factors satisfy the zeroth order template price on one open
neighborhood. The loss of one in the bound is chosen before the state. -/
theorem MaterialHaarRoom.template_window {m:ℕ} (slots:Fin m≃Fin P.count)
    (γ A B:ℝ) (positive:0<γ)
    (floor:∀ u:CriticalEmbedding.E n,‖u‖=1 → ∃ j, γ ≤ inner ℝ (P.vector y j) u)
    (columns:∀ j,‖(P.menu y P.atCenter).column j‖≤A)
    (reader:‖nativeMeanGraphRead N P.graph P.coordinates y‖≤B) :
    ∃ W:Set Model,IsOpen W ∧ y∈W ∧ W⊆P.window ∧
      ContDiffOn ℝ ∞ (P.templateRaw slots) W ∧
      ∀ z∈W,‖P.templateRaw slots z‖≤max A (max B 1)+1 ∧
        (∀ a:Fin m,∀ u:CriticalEmbedding.E n,‖u‖=1 → ∃ j,
          γ/2 ≤ inner ℝ ((P.templateRaw slots z a).2.1 ((P.templateRaw slots z a).1 j)) u) ∧
        Metric.closedBall (0:CriticalEmbedding.E n) (γ/2)⊆convexHull ℝ (range (P.vector z)) := by
  have upper (j:Fin P.count) : ‖P.vector y j‖≤B*A := by
    change ‖(nativeMeanGraphRead N P.graph P.coordinates y)
      (N.primaryColumn y (P.sheetLaw j) (P.mark j y))‖≤_
    rw [←P.menu_column y P.atCenter j]
    exact ((nativeMeanGraphRead N P.graph P.coordinates y).le_opNorm _).trans
      (mul_le_mul reader (columns j) (norm_nonneg _) ((ContinuousLinearMap.opNorm_nonneg _).trans reader))
  obtain ⟨O,op,center,sub,hO⟩ := P.uniform_hull_window γ (B*A) positive floor upper
  let M₀ := max A (max B 1)+1
  let W := O ∩ (fun z => ‖P.templateRaw slots z‖) ⁻¹' Set.Iio M₀
  have reg := P.templateRaw_smooth slots
  have ow : IsOpen W := ((reg.mono sub).continuousOn.norm).isOpen_inter_preimage op isOpen_Iio
  have cy : y∈W := ⟨center,
    (P.templateRaw_bound slots y P.atCenter A B columns reader).trans_lt (by dsimp [M₀]; linarith)⟩
  refine ⟨W,ow,cy,inter_subset_left.trans sub,reg.mono (inter_subset_left.trans sub),?_⟩
  intro z hz
  have zprice : ‖P.templateRaw slots z‖<M₀ := hz.2
  refine ⟨zprice.le,?_,(hO z hz.1).2.2⟩
  intro a u hu
  obtain ⟨j,hj⟩ := (hO z hz.1).2.1 u hu
  refine ⟨slots.symm j,?_⟩
  rw [(P.templateRaw_columns slots z (sub hz.1) a (slots.symm j)).2.1,slots.apply_symm_apply]
  exact hj


/-- The whole angular integral pulled back to one observing chart. Each
sheet retains its tagged compact Haar law and both original polarizations. -/
def MaterialHaarRoom.observerColumn (jObs : Vg≃ₗ[ℝ] SymmetricSquare Model)
    (obs : OpenPartialHomeomorph M Model) (j : Fin P.count) (z : Model) : StrongDual ℝ Vg :=
  let R := (eₙ:M→Model) ∘ (obs.symm:Model→M)
  let B := meanObserverStressMap jObs N.stress (fderiv ℝ R z)
  (N.primaryColumn (R z) (P.sheetLaw j) (P.mark j (R z))).comp B

/-- The source-frame derivative of every actual Haar column is paid on
one compact overlap. The unprojected coefficient, the original tensor
forcing, and the moving-coordinate correction all use the same map
between the two stress charts. -/
theorem MaterialHaarRoom.observer_compact_price
    (jObs : Vg≃ₗ[ℝ] SymmetricSquare Model) (obs : OpenPartialHomeomorph M Model)
    (ho : obs∈IsManifold.maximalAtlas IM ∞ M) (he : eₙ∈IsManifold.maximalAtlas IM ∞ M)
    (K : Set Model) (compact : IsCompact K)
    (overlap : ∀ z∈K,z∈obs.target ∧ obs.symm z∈eₙ.source ∧ eₙ (obs.symm z)∈P.window) :
    let R := (eₙ:M→Model) ∘ (obs.symm:Model→M)
    let back := fun z => meanObserverStressMap jObs N.stress (fderiv ℝ R z)
    let col := fun j z => N.primaryColumn z (P.sheetLaw j) (P.mark j z)
    ∃ C>0,∀ z,∀ hz : z∈K,∀ j : Fin P.count,
      (∀ Q:Vg,P.observerColumn jObs obs j z Q =
        (P.menu (R z) (overlap z hz).2.2).column j (back z Q)) ∧
      (∀ Q:Vg,P.observerColumn jObs obs j z Q =
        ∫ θ,N.primaryIntegrand (R z) (P.mark j (R z) θ) (back z Q) ∂P.sheetLaw j) ∧
      (∀ η Q,fderiv ℝ (P.observerColumn jObs obs j) z η Q=
        fderiv ℝ (col j) (R z) (fderiv ℝ R z η) (back z Q)+
        col j (R z) (fderiv ℝ back z η Q)) ∧
      (∀ η Q,‖fderiv ℝ (P.observerColumn jObs obs j) z η Q-
        fderiv ℝ (col j) (R z) (fderiv ℝ R z η) (back z Q)‖≤C*‖η‖*‖Q‖) ∧
      (∀ (T : TensorSection (I:=IM) (M:=M)),
        EqOn N.forcing (integerFeedbackStressRead N.stress ∘ chartTensorField eₙ T) P.window →
        let row := fullRowDemand (N.metric (R z)) (N.row (R z)) (N.forcing (R z))
        let rem := fullKernelDemand (N.metric (R z)) (N.row (R z)) (N.forcing (R z))
        row.comp (back z)+rem.comp (back z)=integerFeedbackStressRead jObs (chartTensorField obs T z)) := by
  classical
  intro R back col
  let U := obs.target ∩ (obs.symm:Model→M) ⁻¹' eₙ.source
  have opU : IsOpen U := obs.symm.continuousOn.isOpen_inter_preimage obs.open_target eₙ.open_source
  have smoothR : ContDiffOn ℝ ∞ R U := by
    intro z hz
    exact (((contMDiffAt_of_mem_maximalAtlas he hz.2).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas ho hz.1)).contDiffAt).contDiffWithinAt
  let V := U∩R ⁻¹' P.window
  have opV : IsOpen V := smoothR.continuousOn.isOpen_inter_preimage opU P.openWindow
  have inside : K⊆V := fun z hz => ⟨⟨(overlap z hz).1,(overlap z hz).2.1⟩,(overlap z hz).2.2⟩
  have rV := smoothR.mono (show V⊆U from inter_subset_left)
  have sq := (smooth_symmetric_square_transport (E:=Model) (F:=Model) (n:=∞)).comp_contDiffOn
    (rV.fderiv_of_isOpen opV (m:=∞) (by simp))
  have smoothB : ContDiffOn ℝ ∞ back V := by
    change ContDiffOn ℝ ∞
      (fun z => N.stress.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((symmetricSquareMapL (fderiv ℝ R z)).comp jObs.toContinuousLinearEquiv.toContinuousLinearMap)) V
    exact contDiffOn_const.clm_comp (sq.clm_comp contDiffOn_const)
  have reg (j : Fin P.count) : ContDiffOn ℝ ∞ (fun z => col j (R z)) V :=
    (P.regular j).comp rV (fun _ hz => hz.2)
  let fee := fun z => ∑ j : Fin P.count, ‖col j (R z)‖*‖fderiv ℝ back z‖
  have cb := (smoothB.fderiv_of_isOpen opV (m:=∞) (by simp)).continuousOn
  have cf : ContinuousOn fee V := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact continuous_finsetSum _ (fun j _ => (reg j).continuousOn.domRestrict.norm.mul cb.domRestrict.norm)
  obtain ⟨top,cap⟩ := compact.bddAbove_image (cf.mono inside)
  let C := max top 1
  refine ⟨C,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro z hz j
  have zv := inside hz
  have rw₀ : R z∈P.window := zv.2
  have hdR := (rV.contDiffAt (opV.mem_nhds zv)).differentiableAt (by simp)
  have hdB := (smoothB.contDiffAt (opV.mem_nhds zv)).differentiableAt (by simp)
  have hdc := ((P.regular j).contDiffAt (P.openWindow.mem_nhds rw₀)).differentiableAt (by simp)
  have raw : HasFDerivAt (P.observerColumn jObs obs j) _ z :=
    (hdc.hasFDerivAt.comp z hdR.hasFDerivAt).clm_comp hdB.hasFDerivAt
  have changeRead (η Q) : fderiv ℝ (P.observerColumn jObs obs j) z η Q =
      col j (R z) (fderiv ℝ back z η Q)+fderiv ℝ (col j) (R z) (fderiv ℝ R z η) (back z Q) :=
    congrArg (fun «D» : Model→L[ℝ] StrongDual ℝ Vg => «D» η Q) raw.fderiv
  have cost : ‖col j (R z)‖*‖fderiv ℝ back z‖≤C := calc
    _ ≤ fee z := Finset.single_le_sum (fun k _ => mul_nonneg (ContinuousLinearMap.opNorm_nonneg (col k (R z))) (ContinuousLinearMap.opNorm_nonneg (fderiv ℝ back z)))
        (Finset.mem_univ j)
    _ ≤ top := cap ⟨z,hz,rfl⟩
    _ ≤ C := le_max_left _ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro Q
    exact DFunLike.congr_fun (P.menu_column (R z) rw₀ j).symm (back z Q)
  · intro Q
    change N.primaryColumn (R z) (P.sheetLaw j) (P.mark j (R z)) (back z Q)=_
    dsimp only [MaterialHaarRoom.sheetLaw]
    rw [NormalMeanChart.primaryColumn,ContinuousLinearMap.integral_apply (P.integrable (R z) rw₀ j)]
  · intro η Q
    simpa only [add_comm] using changeRead η Q
  · intro η Q
    rw [changeRead,add_sub_cancel_right]
    calc
      _ ≤ ‖col j (R z)‖*‖(fderiv ℝ back z η) Q‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖col j (R z)‖*((‖fderiv ℝ back z‖*‖η‖)*‖Q‖) := by
        exact mul_le_mul_of_nonneg_left (((fderiv ℝ back z η).le_opNorm Q).trans
          (mul_le_mul_of_nonneg_right ((fderiv ℝ back z).le_opNorm η) (norm_nonneg Q))) (norm_nonneg _)
      _ = (‖col j (R z)‖*‖fderiv ℝ back z‖)*‖η‖*‖Q‖ := by ring
      _ ≤ C*‖η‖*‖Q‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right cost (norm_nonneg η)) (norm_nonneg Q)
  · intro T paid row rem
    change (fullRowDemand (N.metric (R z)) (N.row (R z)) (N.forcing (R z))).comp (back z)+
      (fullKernelDemand (N.metric (R z)) (N.row (R z)) (N.forcing (R z))).comp (back z)=_
    rw [←ContinuousLinearMap.add_comp,fullDemandParts_sum,paid rw₀]
    exact mean_observer_tensor_read jObs N.stress obs eₙ ho he T z (overlap z hz).1 (overlap z hz).2.1


/-- In the chart used to purchase the Haar room the observer change
is the identity on a neighborhood. Its cost vanishes at every jet order. -/
theorem MaterialHaarRoom.purchasing_chart_jets (j : Fin P.count) (z : Model) (hz : z∈eₙ.target) :
    let H := P.observerColumn N.stress eₙ j
    let L := fun p => N.primaryColumn p (P.sheetLaw j) (P.mark j p)
    H=ᶠ[𝓝 z] L ∧ ∀ k : ℕ,iteratedFDeriv ℝ k H z=iteratedFDeriv ℝ k L z := by
  intro H L
  let R := (eₙ:M→Model) ∘ (eₙ.symm:Model→M)
  have align (w : Model) (hw : w∈eₙ.target) : R=ᶠ[𝓝 w] id :=
    Filter.Eventually.mono (eₙ.open_target.mem_nhds hw) (fun u h => eₙ.right_inv h)
  have eqn : H=ᶠ[𝓝 z] L := by
    filter_upwards [eₙ.open_target.mem_nhds hz] with p hp
    have dr : fderiv ℝ R p=ContinuousLinearMap.id ℝ Model :=
      ((hasFDerivAt_id (𝕜:=ℝ) p).congr_of_eventuallyEq (align p hp)).fderiv
    have back : meanObserverStressMap N.stress N.stress (fderiv ℝ R p)=ContinuousLinearMap.id ℝ Vg := by
      rw [dr]
      apply ContinuousLinearMap.ext
      intro v
      change N.stress.symm (symmetricSquareMapL (ContinuousLinearMap.id ℝ Model) (N.stress v))=v
      simp only [symmetricSquareMapL_apply,symmetricSquareMap_id,LinearEquiv.symm_apply_apply]
    change (L (R p)).comp (meanObserverStressMap N.stress N.stress (fderiv ℝ R p))=L p
    simp only [back,(align p hp).self_of_nhds,id_eq,ContinuousLinearMap.comp_id]
  exact ⟨eqn,fun k => (eqn.iteratedFDeriv ℝ k).eq_of_nhds⟩


private theorem MaterialHaarRoom.positive_original_column (z : Model) (hz : z∈P.window)
    (signed : (P.menu z hz).Signed) (v : Vg) (null : v∈(N.row z).ker) (nz : v≠0) :
    ∃ j : Fin P.count,0<N.primaryColumn z (P.sheetLaw j) (P.mark j z) v := by
  let A := P.menu z hz
  let K := (N.row z).ker
  let q : K := ⟨v,null⟩
  let B : K→L[ℝ] StrongDual ℝ K :=
    ((N.metric z).toContinuousLinearMap.bilinearComp K.subtypeL K.subtypeL).flip
  let dual := (B q).comp A.coordinates.symm.toContinuousLinearMap
  let sharp : CriticalEmbedding.E A.dim ≃ₗᵢ[ℝ] StrongDual ℝ (CriticalEmbedding.E A.dim) :=
    InnerProductSpace.toDual ℝ _
  let u := sharp.symm dual
  have read (w : K) : inner ℝ (A.coordinates w) u=N.metric z (w:Vg) v := by
    calc
      _ = inner ℝ u (A.coordinates w) := real_inner_comm _ _
      _ = dual (A.coordinates w) :=
        congrArg (fun t : StrongDual ℝ (CriticalEmbedding.E A.dim) => t (A.coordinates w))
          (sharp.apply_symm_apply dual)
      _ = _ := by
        change N.metric z (A.coordinates.symm (A.coordinates w) : K) v=_
        rw [A.coordinates.symm_apply_apply]
  have unz : u≠0 := by
    intro zero
    have eqn := read q
    rw [zero,inner_zero_right] at eqn
    exact (N.positive z (P.inDomain hz) v nz).ne' eqn.symm
  obtain ⟨j,hj⟩ := signed u unz
  change 0 < inner ℝ (A.coordinates (N.projectMean z (P.inDomain hz) (A.column j))) u at hj
  rw [read] at hj
  have trueRead := projected_mean_kernel_read (N:=N) (y:=z) (hy:=P.inDomain hz) (A.column j) q
  have hcol : 0<A.column j v := hj.trans_eq trueRead
  change 0<(P.menu z hz).column j v at hcol
  rw [P.menu_column z hz j] at hcol
  exact ⟨j,hcol⟩

/-- The finite, signed Haar menu pays a positive margin in the actual
prescribed norm on a compact part of its material window. The two signs
may use different harmonic sheets of the original menu. -/
theorem MaterialHaarRoom.prescribed_stress_margins (atCenter : (P.menu y P.atCenter).Signed)
    (basis : Basis (Fin n) ℝ Model) (c : M)
    (g : ContMDiffRiemannianMetric IM ∞ Model (TangentSpace IM : M→Type _)) :
    ∃ O : Set Model,IsOpen O ∧ y∈O ∧ O⊆P.window ∧
    ∀ K : Set Model,IsCompact K → K⊆O →
      ∀ charts : ∀ z∈K,z∈eₙ.target ∧ eₙ.symm z∈(extChartAt IM c).source,
      ∃ κ>0,∀ z,∀ hz:z∈K,∀ Q:Old (eₙ.symm z),Q≠0 →
        let χ := originalChartTensorEquiv N.stress (charts z hz).2
        χ Q∈(N.row z).ker →
        let norm₀ := Real.sqrt (stressMetricForm g (eₙ.symm z) Q Q)
        ∃ j k : Fin P.count,κ*norm₀<N.primaryColumn z (P.sheetLaw j) (P.mark j z) (χ Q) ∧
          N.primaryColumn z (P.sheetLaw k) (P.mark k z) (χ Q)< -(κ*norm₀) := by
  classical
  obtain ⟨O,op,yo,ow,_,_,_,_,selected⟩ := P.signed_cover atCenter
  refine ⟨O,op,yo,ow,?_⟩
  intro K compact within charts
  let ref := extChartAt IM c
  let point := fun z : Model => ref (eₙ.symm z)
  let Z := K ×ˢ (Metric.sphere (0:Vg) 1)
  have cmp : IsCompact Z := compact.prod (isCompact_sphere _ _)
  have neF : (Finset.univ : Finset (Fin P.count)).Nonempty := ⟨⟨0,P.positiveCount⟩,Finset.mem_univ _⟩
  let col := fun (j : Fin P.count) z => N.primaryColumn z (P.sheetLaw j) (P.mark j z)
  let peak := fun p : Model×Vg => Finset.univ.sup' neF (fun j : Fin P.count => col j p.1 p.2)
  let en := fun p : Model×Vg => nominalChartEnergy basis c N.stress g (point p.1,p.2)
  let margin := fun p : Model×Vg => (‖N.row p.1 p.2‖+max 0 (peak p))/Real.sqrt (en p)
  have kWindow : K⊆P.window := fun _ hz => ow (within hz)
  have rowC : ContinuousOn (fun p : Model×Vg => N.row p.1 p.2) Z :=
    (N.rowSmooth.continuousOn.comp continuousOn_fst (fun _ hz => P.inDomain (kWindow hz.1))).clm_apply
      continuousOn_snd
  have peakC : ContinuousOn peak Z := ContinuousOn.finset_sup'_apply neF (fun j _ =>
    ((P.regular j).continuousOn.comp continuousOn_fst (fun _ hz => kWindow hz.1)).clm_apply continuousOn_snd)
  have ep (z : Model) (hz : z∈K) : point z∈ref.target := ref.map_source (charts z hz).2
  have cp : ContinuousOn point K := (continuousOn_extChartAt (I := IM) c).comp
    (eₙ.continuousOn_symm.mono (fun z hz => (charts z hz).1)) (fun z hz => (charts z hz).2)
  have cE : ContinuousOn en Z := (nominalChartEnergy_continuousOn basis c N.stress g).comp
    ((cp.comp continuousOn_fst (fun _ hz => hz.1)).prodMk continuousOn_snd) (fun p hp => ⟨ep p.1 hp.1,mem_univ _⟩)
  have unitNz (p : Model×Vg) (hp : p∈Z) : p.2≠0 := by
    have one := mem_sphere_zero_iff_norm.mp hp.2
    intro zero
    exact (ne_of_lt (zero_lt_one : (0:ℝ)<1)) (by simpa only [zero,norm_zero] using one)
  have enPos (p : Model×Vg) (hp : p∈Z) : 0<en p :=
    (nominalChartEnergy_quadratic basis c N.stress g (ep p.1 hp.1) p.2).1 (unitNz p hp)
  have pkPos (p : Model×Vg) (hp : p∈Z) (ker₀ : p.2∈(N.row p.1).ker) : 0<peak p := by
    obtain ⟨hw,sn,_⟩ := selected p.1 (within hp.1)
    obtain ⟨j,hj⟩ := P.positive_original_column p.1 hw sn p.2 ker₀ (unitNz p hp)
    exact hj.trans_le (Finset.le_sup' (fun j : Fin P.count => col j p.1 p.2) (Finset.mem_univ j))
  have pos (p : Model×Vg) (hp : p∈Z) : 0<margin p := by
    apply div_pos _ (Real.sqrt_pos.mpr (enPos p hp))
    by_cases hit : N.row p.1 p.2=0
    · exact add_pos_of_nonneg_of_pos (norm_nonneg _) ((pkPos p hp hit).trans_le (le_max_right _ _))
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hit) (le_max_left _ _)
  have cm : ContinuousOn margin Z := (rowC.norm.add (ContinuousOn.sup continuousOn_const peakC)).div
    (Real.continuous_sqrt.comp_continuousOn cE) (fun p hp => (Real.sqrt_pos.mpr (enPos p hp)).ne')
  obtain ⟨a,ha,floor⟩ : ∃ a>0,∀ p∈Z,a<margin p := by
    by_cases available : Z.Nonempty
    · obtain ⟨b,hb,minimum⟩ := cmp.exists_isMinOn available cm
      exact ⟨margin b/2,half_pos (pos b hb),fun _ hp => (half_lt_self (pos b hb)).trans_le (minimum hp)⟩
    · exact ⟨1,zero_lt_one,fun p hp => (available ⟨p,hp⟩).elim⟩
  refine ⟨a,ha,?_⟩
  intro z hz Q nz χ null norm₀
  have read (v : Vg) (nv : v≠0) (kv : v∈(N.row z).ker) :
      ∃ i : Fin P.count, a*Real.sqrt (en (z,v))<col i z v := by
    let u := ‖v‖⁻¹ • v
    have idv : ‖v‖ • u=v := by
      change ‖v‖ • (‖v‖⁻¹ • v)=v
      rw [smul_smul,mul_inv_cancel₀ (norm_pos_iff.mpr nv).ne',one_smul]
    have ku : u∈(N.row z).ker := (N.row z).ker.smul_mem _ kv
    have pu : (z,u)∈Z := ⟨hz,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm nv)⟩
    have paid := floor (z,u) pu
    have root : 0<Real.sqrt (en (z,u)) := Real.sqrt_pos.mpr (enPos (z,u) pu)
    have live := pkPos (z,u) pu ku
    have paid' : a*Real.sqrt (en (z,u))<peak (z,u) := by
      apply (lt_div_iff₀ root).mp
      simpa only [margin,show N.row z u=0 from ku,norm_zero,zero_add,max_eq_right live.le] using paid
    obtain ⟨i,hi⟩ : ∃ i : Fin P.count,a*Real.sqrt (en (z,u))<col i z u := by
      by_contra! all
      exact paid'.not_ge (Finset.sup'_le neF _ (fun i _ => all i))
    have scaled : Real.sqrt (en (z,v)) = ‖v‖*Real.sqrt (en (z,u)) := by
      calc
        _ = Real.sqrt (en (z,‖v‖ • u)) := by rw [idv]
        _ = Real.sqrt ((‖v‖*‖v‖)*en (z,u)) := congrArg Real.sqrt
          ((nominalChartEnergy_quadratic basis c N.stress g (ep z hz) u).2 ‖v‖)
        _ = _ := by rw [Real.sqrt_mul (mul_self_nonneg _),Real.sqrt_mul_self (norm_nonneg v)]
    refine ⟨i,?_⟩
    calc
      _ = ‖v‖*(a*Real.sqrt (en (z,u))) := by rw [scaled]; ring
      _ < ‖v‖*col i z u := mul_lt_mul_of_pos_left hi (norm_pos_iff.mpr nv)
      _ = col i z v := ((col i z).map_smul ‖v‖ u).symm.trans (congrArg (col i z) idv)
  have χnz : χ Q≠0 := fun h => nz (χ.injective (h.trans (map_zero χ).symm))
  obtain ⟨j,hj⟩ := read (χ Q) χnz null
  obtain ⟨k,hk⟩ := read (-(χ Q)) (neg_ne_zero.mpr χnz) ((N.row z).ker.neg_mem null)
  have match₁ : en (z,χ Q)=stressMetricForm g (eₙ.symm z) Q Q := by
    have hOrig := nominalChartEnergy_original basis c N.stress g (eₙ.symm z) (charts z hz).2 (χ Q)
    change en (z, χ Q) = stressMetricForm g (eₙ.symm z) (χ.symm (χ Q)) (χ.symm (χ Q)) at hOrig
    rwa [χ.symm_apply_apply] at hOrig
  have match₂ : en (z,-(χ Q))=en (z,χ Q) := by
    simpa only [neg_one_smul,neg_one_mul,neg_neg,one_mul] using
      (nominalChartEnergy_quadratic basis c N.stress g (ep z hz) (χ Q)).2 (-1)
  rw [match₂,match₁,map_neg] at hk
  rw [match₁] at hj
  exact ⟨j,k,hj,by change col k z (χ Q)< -(a*Real.sqrt (stressMetricForm g (eₙ.symm z) Q Q)); linarith only [hk]⟩

/-- The selected singleton menu's full material forcing field in the
original compact angular source. This expression uses the original
Gram inverse and the actual row-dependent projection. -/
def MaterialHaarRoom.selectedField (C : ℝ) (H₀ : Model→StrongDual ℝ Vg) (z : Model) :
    StrongDual ℝ Vg :=
  ∑ j, (C*nativeMeanOffset P.vector (fun _=>1) j z +
    nativeMeanResponse P.vector (fun _=>1) (nativeMeanGraphRead N P.graph P.coordinates) j z (H₀ z)) •
    (N.primaryColumn z (P.sheetLaw j) (P.mark j z))

theorem MaterialHaarRoom.selectedField_read (C : ℝ) (H₀ : Model→StrongDual ℝ Vg)
    (z : Model) (hz : z∈P.window) :
    P.selectedField C H₀ z=(P.menu z hz).fullMean ((P.menu z hz).intensity C 1 (H₀ z)) := by
  classical
  let menu := P.menu z hz
  have vec : P.vector z=menu.vector := funext (P.vector_eq z hz)
  have read : nativeMeanGraphRead N P.graph P.coordinates z (H₀ z) =
      menu.coordinates (N.projectMean z (P.inDomain hz) (H₀ z)) :=
    nativeMeanGraphRead_same N P.graph P.coordinates z (P.inDomain hz) (P.inGraph hz) (H₀ z)
  change (∑ j, _ • _) = ∑ j,menu.intensity C 1 (H₀ z) j • menu.column j
  apply Finset.sum_congr rfl
  intro j _
  rw [nativeMeanResponse_apply,show menu.column j=_ from P.menu_column z hz j]
  change (C*(1^2*Real.exp (inner ℝ (P.vector z j) (matrixExponentialMomentInverse (P.vector z) 0)))+
    1^2*inner ℝ (P.vector z j) ((matrixExponentialHessian (P.vector z) 0).inverse
      (nativeMeanGraphRead N P.graph P.coordinates z (H₀ z)))) • _ = _
  rw [vec,read]
  simp only [PhysicalMeanMenu.intensity,PhysicalMeanMenu.positiveWeight,PhysicalMeanMenu.gramCoefficient,
    one_pow,one_mul]
  rfl

theorem MaterialHaarRoom.selectedField_smooth (C : ℝ) (H₀ : Model→StrongDual ℝ Vg)
    (O : Set Model) (openO : IsOpen O) (sub : O⊆P.window)
    (signed : ∀ z,∀ hz:z∈O,(P.menu z (sub hz)).Signed) (trueField : ContDiffOn ℝ ∞ H₀ O) :
    ContDiffOn ℝ ∞ (P.selectedField C H₀) O := by
  classical
  letI : Nonempty (Fin P.count) := ⟨⟨0,P.positiveCount⟩⟩
  have regular (j : Fin P.count) := (P.vector_smooth j).mono sub
  have positive (z : Model) (hz : z∈O) (u : CriticalEmbedding.E n) (hu : u≠0) :
      ∃ j, 0 < inner ℝ (P.vector z j) u := by
    obtain ⟨j,h⟩ := signed z hz u hu
    exact ⟨j,(P.vector_eq z (sub hz) j).symm ▸ h⟩
  have graph := (nativeMeanGraphRead_smooth N P.graph P.coordinates).mono (sub.trans P.inDomain)
  have term (j : Fin P.count) :
      ContDiffOn ℝ ∞ (fun z => (C*nativeMeanOffset P.vector (fun _=>1) j z+
        nativeMeanResponse P.vector (fun _=>1) (nativeMeanGraphRead N P.graph P.coordinates) j z (H₀ z)) •
        N.primaryColumn z (P.sheetLaw j) (P.mark j z)) O :=
    ((contDiffOn_const.mul (nativeMeanOffset_smoothOn O openO P.vector _ regular contDiffOn_const positive j)).add
      ((nativeMeanResponse_smoothOn O openO P.vector _ _ regular contDiffOn_const graph positive j).clm_apply
        trueField)).smul ((P.regular j).mono sub)
  exact ContDiffOn.sum (s:=Finset.univ) (fun j _ => term j)

/-- The selected full Haar field determines the grade-zero difference of
the same table. On each compact subset of this measured domain its actual
derivatives have one price at each requested finite order. -/
theorem MaterialHaarRoom.selected_table_zero_price
    {Θ : Type*} [MeasurableSpace Θ] {e₁ : OpenPartialHomeomorph M Model}
    {σ₁ : ℝ} {h₁ : ℕ} (D₁ : NormalMeanChart Vg h₁ Fₙ e₁ σ₁)
    (A : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Θ)
    (table : MaterialPrimaryTable A) (T : SymmetricTensorSection (I:=IM) (M:=M)) (C : ℝ)
    (sub : D₁.domain⊆P.window) (signed : ∀ z,∀ hz:z∈D₁.domain,(P.menu z (sub hz)).Signed)
    (raw : ContDiffOn ℝ ∞ (chartTensorField e₁ T.val) D₁.domain)
    (named : EqOn (D₁.primaryMeanLeadingOnChart A table T C)
      (P.selectedField C (D₁.readGlobalMeanTensor T)) D₁.domain) :
    let delta := D₁.materialMeanDifference A table T C 0
    EqOn delta (fun z => P.selectedField C (D₁.readGlobalMeanTensor T) z-D₁.readGlobalMeanTensor T z)
      D₁.domain ∧ ContDiffOn ℝ ∞ delta D₁.domain ∧
      ∀ (K : Set Model),IsCompact K→K⊆D₁.domain→∀ J:ℕ,∃ b≥0,
        ∀ z∈K,∀ k≤J,‖iteratedFDeriv ℝ k delta z‖≤b := by
  intro delta
  have hr : ContDiffOn ℝ ∞ (D₁.readGlobalMeanTensor T) D₁.domain := by
    rw [D₁.readGlobalMeanTensor_eq_fixedStressRead T]
    exact (integerFeedbackStressRead D₁.stress).contDiff.comp_contDiffOn raw
  have whole : EqOn delta
      (fun z => P.selectedField C (D₁.readGlobalMeanTensor T) z-D₁.readGlobalMeanTensor T z)
      D₁.domain := by
    intro z hz
    have h : D₁.primaryMeanLeadingOnChart A table T C z-delta z=D₁.readGlobalMeanTensor T z := by
      simpa only [NormalMeanChart.primaryMeanLeadingOnChart,dif_pos hz] using
        (D₁.materialMeanDifference_coefficients A table T C ⟨z,hz⟩).1
    change delta z=P.selectedField C (D₁.readGlobalMeanTensor T) z-D₁.readGlobalMeanTensor T z
    rw [←named hz,←h]
    abel
  have regular : ContDiffOn ℝ ∞ delta D₁.domain :=
    ((P.selectedField_smooth C _ D₁.domain D₁.openDomain sub signed hr).sub hr).congr (fun _ hz=>whole hz)
  refine ⟨whole,regular,?_⟩
  intro K compact inDomain J
  obtain ⟨b,pos,rows⟩ := exists_compact_coefficient_jet_price (fun _ : Unit=>K) (fun _=>compact)
    (fun _=>delta) (fun _ z hz=>regular.contDiffAt (D₁.openDomain.mem_nhds (inDomain hz))) 0 J
  exact ⟨b,pos,fun z hz k hk=>by simpa only [Nat.add_zero] using rows () k hk z hz⟩

/-- All material parameters and the observation move together.
The first compact buffer extends the offset. The second is chosen in the
preimage of the genuine angular guard under that extended lift. Its plateau
contains the entire product of the original two compact sets. -/
theorem MaterialHaarRoom.joint_polynomial_mark
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    (j : Fin P.count) (project : Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    (Kθ : Set Θ) (compactθ : IsCompact Kθ)
    (projects : ∀ t∈Kθ,project t∈body (P.sheet j) (P.arity j))
    (K : Set Model) (compact : IsCompact K) (sub : K⊆P.window) :
    let actual := fun p : Θ×(ℝ×Model) => P.sheetPolynomial j 1
      (p.2.2,(P.original j).offset p.2.2 + P.samplingRadius • project p.1) p.2.1
    ∃ raw : (Θ×(ℝ×Model))→PolynomialMark (Fin 1) n (criticalDim n),
      PolynomialMarkSmooth raw ∧
      (∀ θ∈Kθ,∀ z∈K,∀ d : ℝ,raw =ᶠ[𝓝 (θ,(d,z))] actual) ∧
      ∀ θ∈Kθ,∀ z∈K,∀ d : ℝ,∀ v : Model,v≠0→0<(raw (θ,(d,z))).damping v v := by
  intro actual
  let sheet := P.original j
  obtain ⟨first⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer
    K P.window compact P.openWindow sub
  let off := first.extend sheet.offset
  have smOff : ContDiff ℝ ∞ off := first.extend_smooth P.openWindow _ sheet.offsetSmooth
  let lift := fun p : Θ×Model => (p.2,off p.2 + P.samplingRadius • project p.1)
  have smLift : ContDiff ℝ ∞ lift :=
    contDiff_snd.prodMk ((smOff.comp contDiff_snd).add
      ((contDiff_const (c := P.samplingRadius)).smul (project.contDiff.comp contDiff_fst)))
  let guard := lift ⁻¹' sheet.angular.guard
  have op : IsOpen guard := sheet.angular.isOpen_guard.preimage smLift.continuous
  have represents (θ : Θ) (ht : θ∈Kθ) (z : Model) (hz : z∈K) :
      lift (θ,z)=(z,sheet.offset z+P.samplingRadius • project θ) := by
    change (_,first.extend sheet.offset z + _)=_
    rw [(first.extend_germ sheet.offset (first.includes hz)).self_of_nhds]
  have includeBody : Kθ ×ˢ K ⊆ guard := by
    rintro ⟨θ,z⟩ ⟨ht,hz⟩
    change lift (θ,z)∈sheet.angular.guard
    rw [represents θ ht z hz]
    exact sheet.inside z (sub hz) ⟨project θ,projects θ ht⟩
  obtain ⟨joint⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer
    (Kθ ×ˢ K) guard (compactθ.prod compact) op includeBody
  let key := fun p : Θ×(ℝ×Model) => (p.1,p.2.2)
  have smKey : ContDiff ℝ ∞ key := contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  let raw := fun p : Θ×(ℝ×Model) =>
    P.sheetPolynomial j (joint.cutoff (key p)) (lift (key p)) p.2.1
  have charge {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
      (f : (Model×NativeMarkSource 96 (P.arity j))→B) (sf : ContDiffOn ℝ ∞ f sheet.angular.guard) :
      ContDiff ℝ ∞ (fun p : Θ×(ℝ×Model) => joint.cutoff (key p) • f (lift (key p))) :=
    (joint.extend_smooth op (fun w=>f (lift w)) (sf.comp smLift.contDiffOn (fun _ h=>h))).comp smKey
  have reg : PolynomialMarkSmooth raw := by
    let coord := EuclideanSpace.equiv (Fin n) ℝ
    exact ⟨contDiff_fst.comp contDiff_snd,contDiff_const,charge _ sheet.angular.face,
      charge _ (sheet.angular.hessianForm_smooth coord Complex.imCLM),
      charge _ (sheet.angular.hessianForm_smooth coord Complex.reCLM),
      fun _=>charge _ (sheet.angular.realGround_smooth 0),fun _=>charge _ (sheet.angular.realGround_smooth 1)⟩
  have equal (θ : Θ) (ht : θ∈Kθ) (z : Model) (hz : z∈K) (d : ℝ) :
      raw =ᶠ[𝓝 (θ,(d,z))] actual := by
    have hit : key (θ,(d,z))∈joint.body := joint.includes ⟨ht,hz⟩
    have inJoint := smKey.continuous.continuousAt.preimage_mem_nhds (joint.openBody.mem_nhds hit)
    have inFirst : ∀ᶠ p : Θ×(ℝ×Model) in 𝓝 (θ,(d,z)),p.2.2∈first.body :=
      ((continuous_snd.comp continuous_snd).continuousAt).preimage_mem_nhds
        (first.openBody.mem_nhds (first.includes hz))
    filter_upwards [inJoint,inFirst] with p hj hf
    change P.sheetPolynomial j (joint.cutoff (key p))
      (p.2.2,first.extend sheet.offset p.2.2+P.samplingRadius • project p.1) p.2.1=_
    rw [joint.plateau hj,(first.extend_germ sheet.offset hf).self_of_nhds]
  refine ⟨raw,reg,equal,?_⟩
  intro θ ht z hz d v hv
  rw [(equal θ ht z hz d).self_of_nhds]
  have damp := sheet.angular.damping_definite (EuclideanSpace.equiv (Fin n) ℝ)
    (sheet.inside z (sub hz) ⟨project θ,projects θ ht⟩) v hv
  simpa only [actual,MaterialHaarRoom.sheetPolynomial,sheet,one_smul] using damp

/-- Coefficients for the actual, fixed plan. The input identities concern
the primitive mark, center placement and scalar change of measure. The
global smooth mark and the compact damping estimate are constructed here
from the elected sheets. -/
theorem MaterialHaarRoom.unit_spatial_coefficients_with_support_prices
    {Θ J : Type*} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {Kθ : Set Θ} {site₁ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ : «ι»}
    {D₁ : NormalMeanChart Vg qFrame Fₙ (site₁.chart i₁) scaleₙ}
    {A : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Kθ}
    (G : SpatialGaussianFamily (site:=site₁) (i:=i₁) A J) (a : J) (j : Fin P.count)
    (project : Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    (projects : ∀ θ∈Kθ,project θ∈body (P.sheet j) (P.arity j))
    (compact : IsCompact (closure D₁.domain)) (fits : closure D₁.domain⊆P.window)
    (placed : D₁.domain⊆G.centers a) (density : ℝ)
    (volumeFactor : ∀ z∈D₁.domain,∀ θ : Kθ,
      G.jacobian a z*(G.weights a z θ:ℝ)=density)
    (read : ∀ θ : Kθ,∀ z∈D₁.domain,∀ d : ℝ,(G.menu a).mark θ (d,z)=
      repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
        (z,(P.original j).offset z+P.samplingRadius • project θ.val) d)) :
    ∃ E : G.Coefficients a SpatialGaussianFamily.unitIntensity, closure D₁.domain⊆interior E.compactCenters ∧
      E.buffer=(Prod.snd : ℝ×Model→Model) ⁻¹' D₁.domain ∧ E.density=(fun _=>density) ∧ E.compactCenters⊆P.window ∧
      (∀ θ∈Kθ,∀ z∈E.compactCenters,∀ d:ℝ,
        E.raw =ᶠ[𝓝 (θ,(d,z))] fun w=>repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
          (w.2.2,(P.original j).offset w.2.2+P.samplingRadius • project w.1) w.2.1)) ∧
      ∀ «λ» value:ℝ,P.PolynomialGaussianBounds P.samplingRadius «λ» value →
        ∀ θ∈Kθ,∀ z∈E.compactCenters,∀ d:ℝ,
          let mark:=E.raw (θ,(d,z))
          (∀ u:Model,«λ»*‖u‖^2≤mark.damping u u) ∧ ∀ l,
            ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))‖≤value := by
  obtain ⟨buffer⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer
    (closure D₁.domain) P.window compact P.openWindow fits
  let large := tsupport buffer.cutoff
  have broad : closure D₁.domain⊆interior large := by
    apply buffer.includes.trans
    apply interior_maximal _ buffer.openBody
    intro z hz
    apply subset_tsupport
    rw [Function.mem_support, buffer.plateau hz]
    exact one_ne_zero
  obtain ⟨raw,smooth,same,definite⟩ :=
    P.joint_polynomial_mark j project Kθ G.compactAngle projects large buffer.compact buffer.supported
  let lifted := fun p : Θ×(ℝ×Model) => repeatGroundCoefficient (G.menu a).size (raw p)
  have sm : PolynomialMarkSmooth lifted :=
    ⟨smooth.width,smooth.weight,smooth.frequency,smooth.damping,smooth.chirp,
      fun _=>smooth.realCoeff 0,fun _=>smooth.imagCoeff 0⟩
  refine ⟨{
    buffer := (Prod.snd : ℝ × Model → Model) ⁻¹' D₁.domain
    openBuffer := D₁.openDomain.preimage continuous_snd
    centers := fun _ hz => hz
    inside := fun _ hz => hz
    placed := fun _ hz => (G.plan a).tube.centers (placed hz)
    raw := lifted
    smooth := sm
    marks := ?_
    density := fun _ => density
    smoothDensity := contDiff_const
    certified := ?_
    compactCenters := large
    compact := buffer.compact
    contains := subset_closure.trans (broad.trans interior_subset)
    definite := ?_
  }, broad, rfl, rfl, buffer.supported, ?_, ?_⟩
  · rintro ⟨d,z⟩ hz θ
    change repeatGroundCoefficient (G.menu a).size (raw (θ.val,(d,z)))=_
    rw [(same θ.val θ.property z (interior_subset (broad (subset_closure hz))) d).self_of_nhds,read θ z hz d]
  · rintro ⟨d,z⟩ hz θ
    simpa only [SpatialGaussianFamily.unitIntensity,one_mul] using (volumeFactor z hz θ).symm
  · intro θ ht z hz v nz
    exact definite θ ht z hz 0 v nz
  · intro θ hθ z hz d
    filter_upwards [same θ hθ z hz d] with w hw
    exact congrArg (repeatGroundCoefficient (G.menu a).size) hw
  · intro «λ» value paid θ hθ z hz d mark
    have bound:=paid z (buffer.supported hz) j P.samplingRadius
      ⟨P.radius_pos.le,le_rfl⟩ ⟨project θ,projects θ hθ⟩ d
    have center:raw (θ,(d,z))=P.sheetPolynomial j 1
        (z,(P.original j).offset z+P.samplingRadius • project θ) d:=
      (same θ hθ z hz d).self_of_nhds
    change (∀ u:Model,«λ»*‖u‖^2≤(raw (θ,(d,z))).damping u u) ∧ ∀ _:Fin (G.menu a).size,
      ‖((raw (θ,(d,z))).frequency,((raw (θ,(d,z))).damping,((raw (θ,(d,z))).chirp,
        ((raw (θ,(d,z))).realCoeff 0,(raw (θ,(d,z))).imagCoeff 0))))‖≤value
    rw [center]
    exact ⟨bound.1,fun _=>bound.2⟩

theorem MaterialHaarRoom.unit_spatial_coefficients_with_prices
    {Θ J : Type*} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {Kθ : Set Θ} {site₁ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ : «ι»}
    {D₁ : NormalMeanChart Vg qFrame Fₙ (site₁.chart i₁) scaleₙ}
    {A : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Kθ}
    (G : SpatialGaussianFamily (site:=site₁) (i:=i₁) A J) (a : J) (j : Fin P.count)
    (project : Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    (projects : ∀ θ∈Kθ,project θ∈body (P.sheet j) (P.arity j))
    (compact : IsCompact (closure D₁.domain)) (fits : closure D₁.domain⊆P.window)
    (placed : D₁.domain⊆G.centers a) (density : ℝ)
    (volumeFactor : ∀ z∈D₁.domain,∀ θ : Kθ,
      G.jacobian a z*(G.weights a z θ:ℝ)=density)
    (read : ∀ θ : Kθ,∀ z∈D₁.domain,∀ d : ℝ,(G.menu a).mark θ (d,z)=
      repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
        (z,(P.original j).offset z+P.samplingRadius • project θ.val) d)) :
    ∃ E : G.Coefficients a SpatialGaussianFamily.unitIntensity, closure D₁.domain⊆interior E.compactCenters ∧
      E.buffer=(Prod.snd : ℝ×Model→Model) ⁻¹' D₁.domain ∧ E.density=(fun _=>density) ∧
      (∀ θ∈Kθ,∀ z∈E.compactCenters,∀ d:ℝ,
        E.raw =ᶠ[𝓝 (θ,(d,z))] fun w=>repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
          (w.2.2,(P.original j).offset w.2.2+P.samplingRadius • project w.1) w.2.1)) ∧
      ∀ «λ» value:ℝ,P.PolynomialGaussianBounds P.samplingRadius «λ» value →
        ∀ θ∈Kθ,∀ z∈E.compactCenters,∀ d:ℝ,
          let mark:=E.raw (θ,(d,z))
          (∀ u:Model,«λ»*‖u‖^2≤mark.damping u u) ∧ ∀ l,
            ‖(mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l))))‖≤value := by
  obtain ⟨E,thick,cylinder,densityEq,_inside,germ,bounds⟩:=
    P.unit_spatial_coefficients_with_support_prices G a j project projects compact fits
      placed density volumeFactor read
  exact ⟨E,thick,cylinder,densityEq,germ,bounds⟩

theorem MaterialHaarRoom.unit_spatial_coefficients_with_cylinder
    {Θ J : Type*} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {Kθ : Set Θ} {site₁ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ : «ι»}
    {D₁ : NormalMeanChart Vg qFrame Fₙ (site₁.chart i₁) scaleₙ}
    {A : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Kθ}
    (G : SpatialGaussianFamily (site:=site₁) (i:=i₁) A J) (a : J) (j : Fin P.count)
    (project : Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    (projects : ∀ θ∈Kθ,project θ∈body (P.sheet j) (P.arity j))
    (compact : IsCompact (closure D₁.domain)) (fits : closure D₁.domain⊆P.window)
    (placed : D₁.domain⊆G.centers a) (density : ℝ)
    (volumeFactor : ∀ z∈D₁.domain,∀ θ : Kθ,
      G.jacobian a z*(G.weights a z θ:ℝ)=density)
    (read : ∀ θ : Kθ,∀ z∈D₁.domain,∀ d : ℝ,(G.menu a).mark θ (d,z)=
      repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
        (z,(P.original j).offset z+P.samplingRadius • project θ.val) d)) :
    ∃ E : G.Coefficients a SpatialGaussianFamily.unitIntensity, closure D₁.domain⊆interior E.compactCenters ∧
      E.buffer=(Prod.snd : ℝ×Model→Model) ⁻¹' D₁.domain ∧ E.density=(fun _=>density) := by
  obtain ⟨E,thick,cylinder,densityEq,_,_⟩:=
    P.unit_spatial_coefficients_with_prices G a j project projects compact fits placed density volumeFactor read
  exact ⟨E,thick,cylinder,densityEq⟩

theorem MaterialHaarRoom.unit_spatial_coefficients_buffered
    {Θ J : Type*} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {Kθ : Set Θ} {site₁ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ : «ι»}
    {D₁ : NormalMeanChart Vg qFrame Fₙ (site₁.chart i₁) scaleₙ}
    {A : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Kθ}
    (G : SpatialGaussianFamily (site:=site₁) (i:=i₁) A J) (a : J) (j : Fin P.count)
    (project : Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    (projects : ∀ θ∈Kθ,project θ∈body (P.sheet j) (P.arity j))
    (compact : IsCompact (closure D₁.domain)) (fits : closure D₁.domain⊆P.window)
    (placed : D₁.domain⊆G.centers a) (density : ℝ)
    (volumeFactor : ∀ z∈D₁.domain,∀ θ : Kθ,
      G.jacobian a z*(G.weights a z θ:ℝ)=density)
    (read : ∀ θ : Kθ,∀ z∈D₁.domain,∀ d : ℝ,(G.menu a).mark θ (d,z)=
      repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
        (z,(P.original j).offset z+P.samplingRadius • project θ.val) d)) :
    ∃ E : G.Coefficients a SpatialGaussianFamily.unitIntensity, closure D₁.domain⊆interior E.compactCenters := by
  obtain ⟨E,thick,_,_⟩ := P.unit_spatial_coefficients_with_cylinder G a j project projects compact fits
    placed density volumeFactor read
  exact ⟨E,thick⟩

theorem MaterialHaarRoom.unit_spatial_coefficients
    {Θ J : Type*} [Fintype J] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {Kθ : Set Θ} {site₁ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ : «ι»}
    {D₁ : NormalMeanChart Vg qFrame Fₙ (site₁.chart i₁) scaleₙ}
    {A : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Kθ}
    (G : SpatialGaussianFamily (site:=site₁) (i:=i₁) A J) (a : J) (j : Fin P.count)
    (project : Θ→L[ℝ]NativeMarkSource 96 (P.arity j))
    (projects : ∀ θ∈Kθ,project θ∈body (P.sheet j) (P.arity j))
    (compact : IsCompact (closure D₁.domain)) (fits : closure D₁.domain⊆P.window)
    (placed : D₁.domain⊆G.centers a) (density : ℝ)
    (volumeFactor : ∀ z∈D₁.domain,∀ θ : Kθ,
      G.jacobian a z*(G.weights a z θ:ℝ)=density)
    (read : ∀ θ : Kθ,∀ z∈D₁.domain,∀ d : ℝ,(G.menu a).mark θ (d,z)=
      repeatGroundCoefficient (G.menu a).size (P.sheetPolynomial j 1
        (z,(P.original j).offset z+P.samplingRadius • project θ.val) d)) :
    Nonempty (G.Coefficients a SpatialGaussianFamily.unitIntensity) := by
  obtain ⟨E,_⟩ := P.unit_spatial_coefficients_buffered G a j project projects compact fits placed density volumeFactor read
  exact ⟨E⟩

section BufferedTaylorCoefficients

open _root_.CriticalEmbedding.Endpoint.GaussianPrimary
  _root_.CriticalEmbedding.Convergence.Smoothing
  _root_.CriticalEmbedding.Correction.Phase1
open scoped ENNReal

variable {Θ L : Type*} [Fintype L] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {Kθ : Set Θ} {site₁ : MixedPhysicalSite (ℕ⊕ℕ) «ι» n M} {i₁ : «ι»}
  {D₁ : NormalMeanChart Vg qFrame Fₙ (site₁.chart i₁) scaleₙ}
  {A₁ : (z:D₁.domain)→PhysicalMeanCover D₁ z.val z.property Kθ}
  (G : SpatialGaussianFamily (site:=site₁) (i:=i₁) A₁ L)
  (pol : ∀ a,GaussianSourcePlan.EnergyAgreement (G.plan a) (G.measureData a))

/-- The actual signed spatial moment has a globally smooth integrated
representative. On the collar only its primitive Gaussian formula is
continued. On the original domain we identify that formula through the
same plan, original source names, weights and measure. -/
theorem buffered_spatial_moment (a : L) (t : MeanIntensityField A₁)
    (E₀ : G.Coefficients a t) (compact : IsCompact (closure D₁.domain))
    (thick : closure D₁.domain ⊆ interior E₀.compactCenters) (j r : ℕ) :
    ∃ f : Model→StrongDual ℝ Vg,ContDiff ℝ ∞ f ∧
      ∀ z∈D₁.domain,f z=∫ y,G.nativeReading pol a t j r y z := by
  letI : CompactSpace Kθ := isCompact_iff_compactSpace.mp G.compactAngle
  letI := G.law₀_finite
  let K := Kθ ×ˢ ({(0:ℝ)} ×ˢ E₀.compactCenters)
  have ck : IsCompact K := G.compactAngle.prod (isCompact_singleton.prod E₀.compact)
  obtain ⟨c,hc,lower⟩ := E₀.floor
  let A₀ := GaussianSourcePlan.angularMenu (G.menu a) E₀.raw E₀.smooth E₀.density E₀.smoothDensity K ck c hc lower
  let T := (G.transport a).symm.toContinuousLinearMap.comp D₁.ofNativeSlots
  let U := gaussianTensorRead T A₀
  let J := materialWidthCoefficient j U
  let H := angularIntegral G.law₀ ((↑) : Kθ→Θ) J
  have su := gaussianTensorRead_smooth T A₀
  have sj := materialWidthCoefficient_smooth j U su
  have sh := angularIntegral_smooth G.law₀ ((↑) : Kθ→Θ) continuous_subtype_val J sj
  let W := interior E₀.compactCenters
  let native := fun y z : Model => signedSpatialMoment (G.transport a).toContinuousLinearMap r H (z,y)
  have rows (m : ℕ) : Nonempty (MaterialIntegralRows m ⟨1,one_pos⟩ W volume native) := by
    obtain ⟨b,hb,paid⟩ := gaussianTensorRead_price T A₀ (G.menu a).plateau (m+r+j)
    let b₀ := ‖widthCoefficientMap (P:=Θ) (n:=n) (B:=StrongDual ℝ Vg) j‖*b
    let b₁ := b₀*G.law₀.real univ
    have hn : 0≤b₁ := mul_nonneg (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) hb) measureReal_nonneg
    apply Nonempty.intro
    apply signedSpatialMoment_rows (G.transport a).toContinuousLinearMap m r H sh
      (show IsOpen W from isOpen_interior) (half_pos hc) hn _ ⟨1,one_pos⟩ le_rfl native (fun _ _ _=>rfl)
    intro x hx y k hk
    have each (θ : Kθ) : ‖iteratedFDeriv ℝ k J ((θ.val,x),y)‖≤b₀*Real.exp (-(c/2)*‖y‖^2) := by
      apply (materialWidthCoefficient_price j k U su _).trans
      have bd := paid (θ.val,((0:ℝ),x)) ⟨θ.property,by simp,interior_subset hx⟩ y (k+j) (by omega)
      exact (mul_le_mul_of_nonneg_left bd (ContinuousLinearMap.opNorm_nonneg _)).trans_eq (mul_assoc _ _ _).symm
    have bd := angularIntegral_jet_price G.law₀ ((↑) : Kθ→Θ) continuous_subtype_val J sj
      (x,y) k (ae_of_all _ each)
    simpa only [b₁,mul_right_comm] using bd
  have integralSmooth : ContDiffOn ℝ ∞ (fun x=>∫y,native y x) W := materialIntegral_smooth isOpen_interior rows
  obtain ⟨buf⟩ := PrimaryGaussianTransport.exists_nativeMaterialBuffer
    (closure D₁.domain) W compact isOpen_interior thick
  refine ⟨buf.extend (fun x=>∫y,native y x),buf.extend_smooth isOpen_interior _ integralSmooth,?_⟩
  intro z hz
  rw [(buf.extend_germ (fun x=>∫y,native y x) (buf.includes (subset_closure hz))).self_of_nhds]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  let src := G.mother pol a
  have center (x : Model) (hx : x∈D₁.domain) : src.toTaylor.centerAmplitude t j y x=H (x,y) :=
    GaussianSourcePlan.material_centerAmplitude_eq E₀.smooth E₀.smoothDensity K ck c hc lower E₀.openBuffer
      (E₀.realization (pol:=pol)) j x y (E₀.centers x hx) (Or.inl MeasurableEmbedding.id)
  have «near» : src.toTaylor.centerAmplitude t j y =ᶠ[𝓝 z] fun x=>H (x,y) :=
    Filter.Eventually.mono (D₁.openDomain.mem_nhds hz) fun x hx=>center x hx
  symm
  change (G.transport a) (((r.factorial:ℝ)⁻¹) • iteratedFDeriv ℝ r (src.toTaylor.centerAmplitude t j y) z
      (fun _=>-y)) = _
  let shift : Model×Model := (0,y)
  let horizontal := ContinuousLinearMap.inl ℝ Model Model
  have grid (x : Model) : shift+horizontal x=(x,y) := by simp [shift,horizontal]
  have frozen : iteratedFDeriv ℝ r (fun x=>H (x,y)) z =
      (iteratedFDeriv ℝ r H (z,y)).compContinuousLinearMap (fun _=>horizontal) := by
    simpa only [grid] using material_affine_slice_jet H sh shift horizontal z r
  rw [(«near».iteratedFDeriv ℝ r).eq_of_nhds,frozen]
  rfl

/-- Integrate each actual label and each complementary width/spatial
order, then reindex by the family's original slot equivalence. This
produces one smooth representative on the full material model for the
original table operator at every point of the original domain. -/
theorem buffered_spatial_operator (t : MeanIntensityField A₁) (grade : ℕ)
    (compact : IsCompact (closure D₁.domain)) (E₀ : ∀ a,G.Coefficients a t)
    (thick : ∀ a,closure D₁.domain⊆interior (E₀ a).compactCenters) :
    ∃ f : Model→StrongDual ℝ Vg,ContDiff ℝ ∞ f ∧
      ∀ z : D₁.domain,f z.val=(G.table pol).operator grade t z := by
  classical
  choose f smooth reads using fun a (j : Fin (grade+1)) =>
    buffered_spatial_moment G pol a t (E₀ a) compact (thick a) j.val (grade-j.val)
  refine ⟨fun z=>∑ a,∑ j,f a j z,
    ContDiff.sum (s:=Finset.univ) fun a _=>ContDiff.sum (s:=Finset.univ) fun j _=>smooth a j,?_⟩
  intro z
  have integ (a : L) (j : Fin (grade+1)) :
      Integrable (fun y=>G.nativeReading pol a t j.val (grade-j.val) y z.val) volume := by
    obtain ⟨_,_,all⟩ := G.exists_nativeReading_rows pol a t (E₀ a) j.val (grade-j.val) 0
    obtain ⟨r,_⟩ := all ⟨1,one_pos⟩ le_rfl
    exact r.value_integrable z.property
  have native : (G.table pol).NativeTermsIntegrable volume t grade z := by
    intro b l j
    let a := (G.labels z).symm ⟨b,l⟩
    change Integrable (fun y=>((G.table pol).source z b l).nativeTerm t j.val (grade-j.val) y) volume
    change Integrable (fun y=>((G.mother pol a).atNativeCenter z.val).nativeTerm t j.val (grade-j.val) y) volume
    exact integ a j
  rw [(G.table pol).operator_eq_integral t grade z (G.table_native pol z) native]
  have inside : (fun y=>(G.table pol).operatorIntegrand t grade z y)=
      fun y=>∑ a : L,∑ j : Fin (grade+1),G.nativeReading pol a t j.val (grade-j.val) y z.val :=
    funext fun y=>G.operatorIntegrand_eq pol z t grade y
  rw [inside,integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun j _=>integ a j))]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun j _=>integ a j)]
  exact Finset.sum_congr rfl fun j _=>reads a j z.val z.property

end BufferedTaylorCoefficients

end ReadMaterialRoom

end FundedRadialRoom

#print axioms meanObserverStressMap
#print axioms mean_observer_tensor_read
#print axioms MaterialEstimateWithRows.of_pair
#print axioms PurchasedNormalRowBounds.section_at
#print axioms PurchasedNormalRowBounds.unweighted_first
#print axioms nativeRadialLaw_angular
#print axioms MaterialHaarField.radial
#print axioms MaterialHaarRoom.menu_column

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
