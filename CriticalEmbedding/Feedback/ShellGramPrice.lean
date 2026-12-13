import CriticalEmbedding.Feedback.JoinedSlots

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter Manifold IsManifold Bundle MeasureTheory GlobalEmbedding.Offline GlobalEmbedding.Paper
open CriticalEmbedding.Phase1 Endpoint Endpoint.GaussianPrimary Installation Correction.Phase1
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
  Installation.ElectedHarmonics Installation.MasterSeparationWindow Continuation
open scoped Classical ContDiff Topology BigOperators NNReal

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (CriticalEmbedding.E n) M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M]

open Endpoint.PrimaryGaussianTransport CriticalEmbedding.ThirdBatch07.TerminalMixedGram
open NewBatch01 NewBatch06 Correction.IntegerCarriers

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open CriticalEmbedding.Reference Installation.TerminalMetricBudget Installation.FiniteInstallationFamily Installation.TerminalMetricBudget.InstalledPacket
local notation "Model" => CriticalEmbedding.E n
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,Model)
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 12000

open GaussianPrimary Metric
variable {L : Type*} [Fintype L] {h : ℕ}
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

open Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
  Installation.TerminalMetricBudget.InstalledPacket Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.PolarGap Installation.NativeAccelerationJets
open Reference SignedPencils.P04 Endpoint.InvoicePrimitives GlobalEmbedding.Upgrade
open SliceCoordinates Incidence.ActualCopies DirectedMasterFunding Matrix
open scoped AtlasParameterInstances TensorProduct ComplexConjugate InnerProductSpace
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 4096

open CriticalEmbedding.ThirdBatch06
open scoped Matrix ComplexOrder Matrix.Norms.Elementwise ComplexConjugate
local notation "X" => CriticalEmbedding.E n
set_option maxHeartbeats 42000000
set_option maxRecDepth 18000

section RegisteredShellGram
variable {r : ℕ} {A P K κ : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [Fintype κ] [DecidableEq κ]

local notation "JOut" => CriticalEmbedding.E h
local notation "JFrame" => (JOut →L[ℝ] CriticalEmbedding.E (criticalDim n))
local notation "JRaw" => (A × ((S →L[ℝ] JOut) × (Model →L[ℝ] S →L[ℝ] JOut)))
local notation "JHost" => (JRaw × JFrame)
local notation "JDual" => StrongDual ℝ S
variable (tensor : S ≃ₗ[ℝ] SymmetricSquare Model) (metric : S ≃L[ℝ] JDual)
  (basis : Module.Basis (Fin n) ℝ Model)
  {C₀ : S →L[ℝ] JOut} {dC₀ : Model →L[ℝ] S →L[ℝ] JOut}
  (src : NativeCubicCenter r tensor metric basis C₀ dC₀ P K κ)
  (cell : NativeMarkedCell r A P Model S JOut (Fin n))

/-- A compact raw set pays every radial reading, including the angular
zero section. The radial action leaves the first matrix unchanged. -/
theorem registered_raw_radial_gram_price
    (L₀ : Set (NativeMarkSource r cell.d)) (compact : IsCompact L₀)
    (μ : Measure (NativeMarkSource r cell.d))
    (og : IsOpen cell.guard) (rg : cell.smoothOnGuard)
    (ρ : ℝ) (small : ρ ≤ cell.scale)
    (H₀ : Set JRaw) (kH : IsCompact H₀)
    (bought : ∀ w ∈ H₀, cell.works tensor metric basis src μ L₀ w) :
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ w ∈ H₀, ∀ s ∈ Icc 0 ρ, ∀ t ∈ L₀, ∀ α ∈ Icc 1 (1+ρ),
      let p := (w,cell.sectionPoint w + s • t)
      let pair := nativePhysicalPair tensor metric basis w.2.1 w.2.2 (src.chart (1,cell.angle p))
        (cell.right p) (cell.left p)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (α • cell.hessian p)) pair.1
      ∀ a β η : ℝ, 0 < a → a ≤ 1 → 0 ≤ β → 0 ≤ η →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * a^η)
      (1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹) ≤
        fee*a^(-(1:ℝ)*(β+η)) := by
  classical
  let Θ := NativeMarkSource r cell.d
  let offsets : Set Θ := (fun p:ℝ×Θ=>p.1 • p.2) '' (Icc 0 ρ ×ˢ L₀)
  have ko : IsCompact offsets :=
    (isCompact_Icc.prod compact).image (continuous_fst.smul continuous_snd)
  let node := fun p : JRaw × Θ => (p.1,cell.sectionPoint p.1+p.2)
  let pool := node '' (H₀ ×ˢ offsets)
  have cn : ContinuousOn node (H₀ ×ˢ offsets) := by
    have cs : ContinuousOn cell.sectionPoint H₀ := fun w hw =>
      (bought w hw).2.1.continuousAt.continuousWithinAt
    exact continuousOn_fst.prodMk ((cs.comp continuousOn_fst (fun _ h => h.1)).add continuousOn_snd)
  have kp : IsCompact pool := (kH.prod ko).image_of_continuousOn cn
  have good (p : JRaw × Θ) (hp : p ∈ pool) :
      p ∈ cell.guard ∧ cell.works tensor metric basis src μ L₀ p.1 := by
    obtain ⟨⟨w,u⟩,⟨hw,hu⟩,rfl⟩ := hp
    have work := bought w hw
    refine ⟨?_,work⟩
    obtain ⟨⟨s,t⟩,⟨hs,ht⟩,off⟩ := hu
    change s • t = u at off
    subst u
    change (w,cell.sectionPoint w+s • t) ∈ cell.guard
    by_cases sz : s=0
    · simpa only [sz,zero_smul,add_zero] using work.1
    · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := work
      exact (fiber s (lt_of_le_of_ne hs.1 (Ne.symm sz)) (hs.2.trans small)).1 ht
  let D₁ := pool ×ˢ Icc 1 (1+ρ)
  have comp : IsCompact D₁ := kp.prod isCompact_Icc
  let pair := fun p : (JRaw × Θ) × ℝ =>
    nativePhysicalPair tensor metric basis p.1.1.2.1 p.1.1.2.2
      (src.chart (1,cell.angle p.1)) (cell.right p.1) (cell.left p.1)
  let C := fun p => (pair p).1
  let H := fun p : (JRaw × Θ) × ℝ => p.2 • cell.hessian p.1
  let U := fun p => sqrtWeightedColumns (phaseImaginaryWeight (H p)) (C p)
  let G := fun p => (C p)ᴴ * phaseImaginaryWeight (H p) * C p
  have continuous : ContinuousOn G D₁ := by
    intro z hz
    have «near» := og.mem_nhds (good z.1 hz.1).1
    have entry (i : Fin n) (k : Fin 2) :
        ContDiffAt ℝ ∞ (fun p => C p i k) z := by
      let component := fun (r : Fin 2) (p : (JRaw × Θ) × ℝ) =>
        (basis.coord i) (contractionKernelCovectorOperator tensor.toLinearMap
          (cell.right p.1 r) (cell.left p.1 k))
      have smooth (r : Fin 2) : ContDiffAt ℝ ∞ (component r) z :=
        (basis.coord i).toContinuousLinearMap.contDiff.contDiffAt.comp z
          (((contractionKernelCovectorOperator tensor.toLinearMap).contDiff.contDiffAt.comp z
            (((rg.1 r).contDiffAt «near»).comp z contDiff_fst.contDiffAt)).clm_apply
              (((rg.2.1 k).contDiffAt «near»).comp z contDiff_fst.contDiffAt))
      have read : (fun p => C p i k) = fun p =>
          (component 0 p : ℂ) + (component 1 p : ℂ)*Complex.I := by
        funext p
        simp only [C,pair,nativePhysicalPair,openedRightTable,physicalRightColumns,
          Fintype.linearCombination_apply_single,one_smul,fullShapeJetTable,fullShapeJetTableFor]
        exact (Complex.re_add_im _).symm
      rw [read]
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z (smooth 0)).add
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (smooth 1)).mul contDiffAt_const)

    have sh : ContDiffAt ℝ ∞ H z :=
      contDiff_snd.contDiffAt.smul ((rg.2.2.1.contDiffAt «near»).comp z contDiff_fst.contDiffAt)
    have smooth : ContDiffAt ℝ ∞ G z := by
      apply contDiffAt_pi.mpr
      intro i
      apply contDiffAt_pi.mpr
      intro k
      simp only [G,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]
      apply ContDiffAt.sum
      intro l _
      refine ContDiffAt.mul ?_ (entry l k)
      apply ContDiffAt.sum
      intro b _
      exact (Complex.conjCLE.contDiff.contDiffAt.comp z (entry b i)).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp z
          (Complex.imCLM.contDiff.contDiffAt.comp z (contDiffAt_pi.mp (contDiffAt_pi.mp sh b) l)))
    exact smooth.continuousAt.continuousWithinAt

  have radial (p : (JRaw × Θ) × ℝ) :
      phaseImaginaryWeight (H p) = p.2 • phaseImaginaryWeight (cell.hessian p.1) := by
    ext i k
    apply Complex.ext <;> simp [H,phaseImaginaryWeight,Complex.smul_re,Complex.smul_im]
  have same (p) (hp : p ∈ D₁) : twoColumnGram (U p) = G p := by
    obtain ⟨hit,work⟩ := good p.1 hp.1
    have data := (work.2.2.2.2.2.2.2.2.2.2.2.1 p.1 hit).1
    have pw : (phaseImaginaryWeight (H p)).PosDef := by
      rw [radial]
      exact data.2.2.2.2.1.smul (zero_lt_one.trans_le hp.2.1)
    exact sqrtWeightedColumns_gram _ pw.posSemidef (C p)
  have positive (p) (hp : p ∈ D₁) : (G p).PosDef := by
    obtain ⟨hit,work⟩ := good p.1 hp.1
    have data := (work.2.2.2.2.2.2.2.2.2.2.2.1 p.1 hit).1
    have old : (phaseRowGram (pair p).1 (pair p).2).PosDef := data.2.2.2.2.2.2.1
    rw [phaseRowGram_eq_weighted (cell.hessian p.1) (pair p).1 (pair p).2
      data.2.2.1 data.2.2.2.1] at old
    dsimp only [G]
    rw [radial,Matrix.mul_smul,Matrix.smul_mul]
    exact old.smul (zero_lt_one.trans_le hp.2.1)
  obtain ⟨floor,price,fp,p1,all⟩ :=
    compact_physical_gram_prices D₁ comp U G continuous same positive
  refine ⟨(1+(1+price)/Real.sqrt (2*2))*(1+Real.sqrt (2*2)*price)^2*(1+(2*floor)⁻¹),
    by have pp := zero_le_one.trans p1; positivity,?_⟩
  intro w hw s hs t ht α hα p columns W a β η ha smallA bp ep
  have mem : (p,α) ∈ D₁ := ⟨⟨(w,s • t),⟨hw,⟨(s,t),⟨hs,ht⟩,rfl⟩⟩,rfl⟩,hα⟩
  obtain ⟨lower,upper,dual⟩ := all (p,α) mem
  exact registered_gram_gap_bound W fp p1 lower
    (div_le_div_of_nonneg_right (add_le_add le_rfl dual) (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left upper (Real.sqrt_nonneg _)) ha smallA bp ep

end RegisteredShellGram


/-- Uniform prior to the site, partition, physical amplitude, choice of
observer and sheet draw. The original quadratic windows bound the nominal
family. Its closed half-radius tube still belongs to the paid cells. -/
theorem ReferenceOutputRoom.SamplingTemplate.registered_shell_gram_price
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {k h p : ℕ} {f : M → CriticalEmbedding.E p} {body : Set A} {mat : A → M}
    {names : Fin h ≃ Fin k ⊕ (Unit ⊕ Fin (p-n))}
    {i : ReferenceOutputRoom f body mat names} {j : S ≃ₗ[ℝ] SymmetricSquare X}
    {metric : S ≃L[ℝ] StrongDual ℝ S} {e : Module.Basis (Fin n) ℝ X}
    {packet : A → S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {angular : A → X →L[ℝ] S →L[ℝ] (CriticalEmbedding.E (k+1) × CriticalEmbedding.E p)}
    {σ : A → S} {sg : A → ℝ} {μ : body → ∀ d, Measure (NativeMarkSource 96 d)}
    {marks : body → ∀ d, Set (NativeMarkSource 96 d)} {r : ℝ}
    (T : ReferenceOutputRoom.SamplingTemplate i j metric e packet angular σ sg μ marks r)

    (windows : T.QuadraticWindows) (compact : ∀ x d, IsCompact (marks x d)) :
    let anchors := i.core ×ˢ orthogonalOutputActions (CriticalEmbedding.E h)
    let nominal := fun z : ↥anchors =>
      (z.val,(outputOrbitShape (i.shape packet) z.val,outputOrbitJet (i.jet angular) z.val))
    ∃ fee : ℝ, 0 ≤ fee ∧ ∀ k₀ : T.centers, ∀ z ∈ T.window k₀,
      ∀ w, dist w (nominal z) ≤ r/2 →
      ∀ s ∈ Icc 0 r, ∀ t ∈ marks ⟨k₀.val.val.1,i.subset k₀.val.property.1⟩ (T.cell k₀).d,
      ∀ α ∈ Icc 1 (1+r),
      let cell := T.cell k₀
      let p := (w,cell.sectionPoint w + s • t)
      let pair := nativePhysicalPair j metric e w.2.1 w.2.2 ((T.source k₀.val).chart (1,cell.angle p))
        (cell.right p) (cell.left p)
      let W := sqrtWeightedColumns (phaseImaginaryWeight (α • cell.hessian p)) pair.1
      ∀ a β η : ℝ, 0 < a → a ≤ 1 → 0 ≤ β → 0 ≤ η →
      let gap := 2*(|spectralMinus (gramCross W) (gramDet W)| * a^η)
      (1+ordinaryPrimitiveGramPrice 2 W)*(1+ordinaryPhysicalRowPrice 2 W)^2*(1+gap⁻¹) ≤
        fee*a^(-(1:ℝ)*(β+η)) := by
  classical
  intro anchors nominal
  let Out := CriticalEmbedding.E h
  let Raw := (A × (Out →L[ℝ] Out)) × ((S →L[ℝ] Out) × (X →L[ℝ] S →L[ℝ] Out))
  let family := fun k₀ : T.centers => nominal '' T.window k₀
  let tube := fun k₀ : T.centers => (fun p : Raw × Raw => p.1+p.2) ''
    (closure (family k₀) ×ˢ Metric.closedBall (0:Raw) (r/2))
  have kc (k₀ : T.centers) : IsCompact (tube k₀) := by
    obtain ⟨_,_,_,_,_,p₀,b,raw,_⟩ := (windows k₀).1
    have sub : family k₀ ⊆ Metric.closedBall p₀ b := by
      rintro _ ⟨z,hz,rfl⟩
      apply raw
      exact ⟨z,hz,by simp [nominal,T.positive.le],by simp [nominal,T.positive.le],
        by simp [nominal,T.positive.le]⟩
    have kf : IsCompact (closure (family k₀)) :=
      (isCompact_closedBall p₀ b).of_isClosed_subset isClosed_closure
        (closure_minimal sub Metric.isClosed_closedBall)
    exact (kf.prod (isCompact_closedBall _ _)).image (continuous_fst.add continuous_snd)
  let key := fun k₀ : T.centers => (⟨k₀.val.val.1,i.subset k₀.val.property.1⟩ : body)
  have purchased (k₀ : T.centers) (w : Raw) (hw : w ∈ tube k₀) :
      (T.cell k₀).works j metric e (T.source k₀.val)
        (μ (key k₀) _) (marks (key k₀) _) w := by
    obtain ⟨⟨x,u⟩,⟨hx,hu⟩,rfl⟩ := hw
    have bound : ‖u‖ ≤ r/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hu
    have dx : dist (x+u) x ≤ r/2 := by simpa only [dist_eq_norm,add_sub_cancel_left] using bound
    obtain ⟨v,⟨z,hz,rfl⟩,close⟩ := Metric.mem_closure_iff.mp hx (r/2) (half_pos T.positive)
    have hw' : dist (x+u) (nominal z) ≤ r := (dist_triangle _ x _).trans (by linarith)
    let v := x+u
    have ds : dist v.1 z.val ≤ r := (le_max_left _ _).trans hw'
    have dc : ‖v.2.1-outputOrbitShape (i.shape packet) z.val‖ ≤ r := by
      simpa only [dist_eq_norm] using
        (show dist v.2.1 (outputOrbitShape (i.shape packet) z.val) ≤ r from
          (le_max_left _ _).trans ((le_max_right _ _).trans hw'))
    have dj : ‖v.2.2-outputOrbitJet (i.jet angular) z.val‖ ≤ r := by
      simpa only [dist_eq_norm] using
        (show dist v.2.2 (outputOrbitJet (i.jet angular) z.val) ≤ r from
          (le_max_right _ _).trans ((le_max_right _ _).trans hw'))
    exact (T.haar_box k₀ z hz v.1 ds v.2.1 dc v.2.2 dj (σ z.val.1)
      (by simpa only [sub_self,norm_zero] using T.positive.le) (sg z.val.1)
      (by simpa only [sub_self,abs_zero] using T.positive.le)).1
  have each (k₀ : T.centers) := registered_raw_radial_gram_price j metric e (T.source k₀.val)
    (T.cell k₀) (marks (key k₀) _) (compact _ _) (μ (key k₀) _)
    (T.paid k₀).2.2.2.2.1 (T.paid k₀).2.2.2.2.2.1 r (T.paid k₀).2.2.1
    (tube k₀) (kc k₀) (purchased k₀)
  choose fee nn pay using each
  refine ⟨∑ k₀, fee k₀, Finset.sum_nonneg (fun k₀ _ => nn k₀),?_⟩
  intro k₀ z hz w hw s hs t ht α hα cell p pair W a β η ha h1 bp ep gap
  have mem : w ∈ tube k₀ := by
    refine ⟨(nominal z,w-nominal z),⟨subset_closure ⟨z,hz,rfl⟩,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall,dist_zero_right,dist_eq_norm] using hw
    · change nominal z+(w-nominal z)=w
      abel
  exact (pay k₀ w mem s hs t ht α hα a β η ha h1 bp ep).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun l _ => nn l) (Finset.mem_univ k₀))
      (Real.rpow_nonneg ha.le _))

#print axioms registered_raw_radial_gram_price
#print axioms ReferenceOutputRoom.SamplingTemplate.registered_shell_gram_price
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
