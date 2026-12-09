import CriticalEmbedding.Coefficients.NativeHeldKernelCharts
import CriticalEmbedding.Coefficients.NativeAngularReadings

/-! The actual optional masked covectors in a moving held-kernel frame.
Every old character is read on the original stress. The coordinate
representative retains the prescribed-metric Gram floor at the mark,
including every deleted or zero masked row. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bundle Matrix Set Function Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.BaselineBlocks Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
  FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

section Frame

variable {V W X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {k n : ℕ}

/-- A frame vector has its actual coefficient even if the row vanishes.
The source of the row is a single fixed vector space throughout a chart. -/
def rowInFrame (f : Fin k → X → V) (R : X → V →L[ℝ] ℝ) (x : X) : (Fin k → ℝ) →L[ℝ] ℝ :=
  ∑ i, R x (f i x) • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)

theorem rowInFrame_apply (f : Fin k → X → V) (R : X → V →L[ℝ] ℝ) (x : X) (u : Fin k → ℝ) :
    rowInFrame f R x u = R x (∑ i, u i • f i x) := by
  simp only [rowInFrame,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

theorem rowInFrame_smooth (f : Fin k → X → V) (R : X → V →L[ℝ] ℝ) (U : Set X)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U) (hR : ContDiffOn ℝ ∞ R U) :
    ContDiffOn ℝ ∞ (rowInFrame f R) U :=
  ContDiffOn.sum fun i _ => (hR.clm_apply (hf i)).smul contDiffOn_const

/-- Separation of the original stress vectors spans the algebraic
dual of the frame, independently of the metric of the coordinate
vector space. -/
theorem frame_span_of_detects {I : Type*} [Fintype I] (r : I → (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (s : Finset I) (detect : ∀ u, (∀ i ∈ s, r i u=0) → u=0) :
    Submodule.span ℝ (range fun i : s => r i.val) = ⊤ ∧ Stress.markedRowSpan r s = ⊤ := by
  classical
  have full : Submodule.span ℝ (range fun i : s => r i.val) = ⊤ := by
    apply top_unique
    intro T _
    obtain ⟨d,hd⟩ := Stress.exists_tensor_sum_of_detects (fun i : s => r i.val)
      (fun u h => detect u fun i hi => h ⟨i,hi⟩) T
    have he : (∑ i : s, d i • r i.val) = T := by
      apply LinearMap.ext
      intro u
      simpa only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm] using hd u
    rw [← he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  refine ⟨full,?_⟩
  have eq : range (fun i : s => r i.val) = r '' (s : Set I) := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩; exact ⟨i,i.property,rfl⟩
    · rintro ⟨i,hi,rfl⟩; exact ⟨⟨i,hi⟩,rfl⟩
  simpa only [Stress.markedRowSpan,← eq] using full

end Frame

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {n k : ℕ} {pos : 0<n} (D : NativeInventory I M n pos)

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "Y" => StressCoordinateModel n
local notation "X" => HeldChartMark E (n/20)

private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

private local instance originalFinite (x : M) : FiniteDimensional ℝ (Old x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare E))

private local instance nativeOptionalKernelChartsCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

def installedOptionalMask (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ) :
    OldLine n → M → ℝ :=
  let ren := D.name.trans expandName
  let tag (s : RetainedSite n (D.beforePulse+1)) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds)

theorem installedOptionalMask_smooth (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sf i)) (hs : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ds i)) (j : OldLine n) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (installedOptionalMask D sf ds j) := by
  apply oldOptionalMask_contMDiff I _ _ _ _ hf _ j
  intro s
  unfold oldDonorSelectors
  split
  · exact hs s
  · exact contMDiff_const

variable {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (b : Module.Basis (Fin n) ℝ E) (c : M)

def installedOptionalScalar (j : OldLine n) : M → ℝ :=
  characterPhysicalFields (Iso := Fin D.ordinaryCount) (z.integerRead (fundedTorusAxis n)) (fun i => raw (.inl i)) (.inl (.inl j))

theorem installedOptionalScalar_smooth (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (j : OldLine n) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (installedOptionalScalar D raw z j) :=
  linearMaterialPotential_smooth _ _ (fun _ => hf _)

/-- The original masked optional covector on the full original
stress fiber at the material point. -/
def originalMaskedOptional (x : M) (j : OldLine n) : Old x →L[ℝ] ℝ :=
  installedOptionalMask D sf ds j x • NativeStress.originalSquare (I := I) x
    (mvfderiv I (installedOptionalScalar D raw z j) x)

def chartOptionalRow (j : OldLine n) (y : X) : Y →L[ℝ] ℝ :=
  installedOptionalMask D sf ds j ((extChartAt I c).symm y.1) •
    heldChartSquare (I := I) b c (installedOptionalScalar D raw z j) y.1

def frameOptionalRow (frame : Fin k → X → Y) (j : OldLine n) (y : X) : (Fin k → ℝ) →L[ℝ] ℝ :=
  rowInFrame frame (chartOptionalRow D raw z sf ds b c j) y

theorem frameOptionalRow_smooth (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ds i))
    {A : Set X} (sub : A ⊆ (extChartAt I c).target ×ˢ univ)
    (frame : Fin k → X → Y) (hframe : ∀ i, ContDiffOn ℝ ∞ (frame i) A) (j : OldLine n) :
    ContDiffOn ℝ ∞ (frameOptionalRow D raw z sf ds b c frame j) A := by
  apply rowInFrame_smooth _ _ _ hframe
  have hmask := ((installedOptionalMask_smooth D sf ds hsf hds j).comp_contMDiffOn (contMDiffOn_extChartAt_symm c)).contDiffOn
  exact (hmask.comp contDiff_fst.contDiffOn (fun _ hy => (sub hy).1)).smul
    ((heldChartSquare_smooth (I := I) b c _ (installedOptionalScalar_smooth D raw z hf j)).comp contDiff_fst.contDiffOn
      (fun _ hy => (sub hy).1))

theorem frameOptionalRow_original (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (frame : Fin k → X → Y)
    (j : OldLine n) (x : M) (hx : x ∈ (extChartAt I c).source) (v : Fin (n/20) → ℝ)
    (p : ℝ) (u : Fin k → ℝ) :
    let y : X := (extChartAt I c x,v,p)
    frameOptionalRow D raw z sf ds b c frame j y u =
      originalMaskedOptional D raw z sf ds x j (originalStressFrame b c x hx (∑ i, u i • frame i y)) := by
  intro y
  rw [frameOptionalRow,rowInFrame_apply]
  simp only [chartOptionalRow,originalMaskedOptional,ContinuousLinearMap.smul_apply,y,(extChartAt I c).left_inv hx]
  rw [heldChartSquare_original (I := I) b c _ (installedOptionalScalar_smooth D raw z hf j)]

variable (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d : RetainedSite n (D.beforePulse+1) → M → ℝ) (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

def OriginalOptionalFloor (ε κ : ℝ) : Prop :=
  ∀ (mark : PaidMark n M lo hi) (s : Finset (OldLine n)), s.card = (31*n+9)/10 →
    ∀ Q : Old mark.1, originalIntegerHeld D raw z m ρ θ d ds δ C code ε mark Q = 0 →
      κ * stressMetricForm metric mark.1 Q Q ≤ ∑ j ∈ s, (originalMaskedOptional D raw z sf ds mark.1 j Q)^2

theorem NativeExactHeldWindow.original_optional_floor
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) :
    ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε, |ε| ≤ a →
      OriginalOptionalFloor D raw z sf ds m ρ θ d metric lo hi δ C code ε κ := by
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric metric b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
  let angles (a l i) (y : PaidMark n M lo hi) := publicAngle axis z.elementary a l i y.2.1
  let pub := publicScalar axis z raw
  let oldH := originalPublicHarmonic (I := I) foot angles pub
  let opt := installedOptionalScalar D raw z
  let mask := fun (w : ℝ × PaidMark n M lo hi) => fun j => installedOptionalMask D sf ds j w.2.1
  have hp := NativeStress.physicalWindow_original_floors metric b foot continuous_fst A ds d base recv
    (paidPulse (Fin.last D.beforePulse)) δ C (restoredMasterCode z D.name recv (rowCode code)) oldH opt mask
  have hh : NativeStress.pullbackHarmonics b foot continuous_fst oldH = publicHarmonic (n := n) foot σ angles pub :=
    funext fun w => funext fun a => funext fun l => (publicHarmonic_is_pullback foot angles pub b continuous_fst metric w a l).symm
  rw [hh] at hp
  obtain ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcov,hjet,hs,_⟩ := win
  obtain ⟨a',κ',ha',hκ',main⟩ := hp ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcov,hjet,hs⟩
  exact ⟨a',κ',ha',hκ',main⟩

/-- The actual smooth optional rows and their separation and completion
tests on a single moving kernel chart. -/
def NativeOptionalFramesOn (ε κ : ℝ) : Prop :=
  ∀ (center x : M) (hx : x ∈ (extChartAt I center).source) (v : Fin (n/20) → ℝ) (p : Icc lo hi),
    let y : X := (extChartAt I center x,v,p.val)
    let H₀ := nativeIntegerHeldChart b center D raw z m ρ θ d ds δ C code ε
    ∃ A : Set X, IsOpen A ∧ y ∈ A ∧ A ⊆ (extChartAt I center).target ×ˢ univ ∧
      ∃ frame : Fin (2*n-1) → X → Y,
        (∀ i, ContDiffOn ℝ ∞ (frame i) A) ∧
        (∀ t ∈ A, LinearIndependent ℝ (fun i => frame i t) ∧
          Submodule.span ℝ (range fun i => frame i t) = (H₀ t).ker) ∧
        let R := frameOptionalRow D raw z sf ds b center frame
        (∀ j, ContDiffOn ℝ ∞ (R j) A) ∧
        (∀ s : Finset (OldLine n), s.card = (31*n+9)/10 → ∀ u : Fin (2*n-1) → ℝ,
          let Q := originalStressFrame b center x hx (∑ i, u i • frame i y)
          κ*stressMetricForm metric x Q Q ≤ ∑ j ∈ s, (R j y u)^2) ∧
        (∀ S : Finset (OldLine n), (31*n+9)/10 ≤ S.card →
          Submodule.span ℝ (range fun i : S => (R i.val y).toLinearMap) = ⊤) ∧
        (∀ direction : Fin (n/20) → ℝ, direction≠0 → let S := varyingTorusRows z.oldRows direction
          Submodule.span ℝ (range fun i : S => (R i.val y).toLinearMap) = ⊤) ∧
        (∀ S : Finset (OldLine n), S.card ≤ (31*n+9)/10 →
          2*n-1 + S.card - (31*n+9)/10 ≤ Module.finrank ℝ (Stress.markedRowSpan (fun i => (R i y).toLinearMap) S)) ∧
        (∀ S : Finset (OldLine n), S.card = 7*n/5 →
          2*(n/20)+8 < Module.finrank ℝ (Stress.markedRowSpan (fun i => (R i y).toLinearMap) S))

theorem NativeExactHeldWindow.optional_frames (hn : 100≤n) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d i))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) :
    ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε ∈ Ioc 0 a,
      NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ := by
  obtain ⟨a₀,κ,ha₀,hκ,hfloor⟩ := NativeExactHeldWindow.original_optional_floor D raw z sf ds b m ρ θ d metric lo hi δ C code win
  obtain ⟨a₁,ha₁,hcharts⟩ := NativeExactHeldWindow.kernel_charts b D raw z m ρ θ d ds δ C code sf metric lo hi hf hd win
  obtain ⟨_,_,a₂,_,ha₂,_,_,_,_,_,works,_⟩ := win
  refine ⟨min a₀ (min a₁ a₂),κ,lt_min ha₀ (lt_min ha₁ ha₂),hκ,?_⟩
  intro ε hε center x hx v p
  let y : X := (extChartAt I center x,v,p.val)
  let mark : PaidMark n M lo hi := (x,(fun i => (v i : Real.Angle)),p)
  let H₀ := nativeIntegerHeldChart b center D raw z m ρ θ d ds δ C code ε
  let Hmat := originalIntegerHeld D raw z m ρ θ d ds δ C code ε mark
  let e := originalStressFrame b center x hx
  have ha : ε ∈ Ioc 0 a₁ := ⟨hε.1,hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hs := (works ε (by rw [abs_of_pos hε.1]; exact hε.2.trans ((min_le_right _ _).trans (min_le_right _ _)))).1
  have oldFloor := hfloor ε (by rw [abs_of_pos hε.1]; exact hε.2.trans (min_le_left _ _)) mark
  obtain ⟨A,hA,hy,sub,frame,hfr,span⟩ := (hcharts ε ha).2 center x hx v p
  let R := frameOptionalRow D raw z sf ds b center frame
  let build (u : Fin (2*n-1) → ℝ) := ∑ i, u i • frame i y
  have inKer (u) : build u ∈ (H₀ y).ker := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    rw [← (span y hy).2]
    exact Submodule.subset_span ⟨i,rfl⟩
  have oldKer (u) : Hmat (e (build u)) = 0 := by
    funext j
    have ident := nativeIntegerHeldChart_original b center D raw z m ρ θ d ds δ C code ε hf hs x hx v p (build u) j
    exact ident.symm.trans (congrArg (fun t : EuclideanSpace ℝ (Fin (D.beforePulse+1)) => t j)
      (show H₀ y (build u) = 0 from inKer u))
  have same (j u) : R j y u = originalMaskedOptional D raw z sf ds x j (e (build u)) :=
    frameOptionalRow_original D raw z sf ds b center hf frame j x hx v p u
  have floor (S : Finset (OldLine n)) (hS : S.card=(31*n+9)/10) (u : Fin (2*n-1) → ℝ) :
      κ*stressMetricForm metric x (e (build u)) (e (build u)) ≤ ∑ j ∈ S, (R j y u)^2 := by
    simpa only [same] using oldFloor S hS (e (build u)) (oldKer u)
  have nonzero {u : Fin (2*n-1) → ℝ} (hu : u≠0) : e (build u) ≠ 0 := by
    intro hz
    have hout : build u = 0 := e.injective (hz.trans (map_zero e).symm)
    apply hu
    funext i
    exact Fintype.linearIndependent_iff.mp (span y hy).1 u hout i
  let r (j : OldLine n) := (R j y).toLinearMap
  have detects (S : Finset (OldLine n)) (many : (31*n+9)/10 ≤ S.card) (u : Fin (2*n-1) → ℝ)
      (hz : ∀ i ∈ S, r i u = 0) : u=0 := by
    by_contra hu
    obtain ⟨t,ht,htk⟩ := Finset.exists_subset_card_eq many
    have zsum : ∑ j ∈ t, (R j y u)^2 = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [show R j y u=0 from hz j (ht hj)]; norm_num
    have h := floor t htk u
    rw [zsum] at h
    exact (mul_pos hκ (stressMetricForm_pos metric x _ (nonzero hu))).not_ge h
  have full (S : Finset (OldLine n)) (many : (31*n+9)/10 ≤ S.card) :=
    frame_span_of_detects r S (detects S many)
  have total : (31*n+9)/10 ≤ Fintype.card (OldLine n) := by
    simp only [OldLine,RetainedOldLineName,Fintype.card_sum,Fintype.card_fin]
    omega
  have lower (S : Finset (OldLine n)) (small : S.card ≤ (31*n+9)/10) :
      2*n-1 + S.card - (31*n+9)/10 ≤ Module.finrank ℝ (Stress.markedRowSpan r S) := by
    have h := Stress.finrank_le_markedRowSpan_add_missing r S _ small total (fun t ht => (full t ht.ge).2)
    change Module.finrank ℝ (Module.Dual ℝ (Fin (2*n-1) → ℝ)) ≤ _ at h
    rw [Subspace.dual_finrank_eq,Module.finrank_fin_fun] at h
    omega
  refine ⟨A,hA,hy,sub,frame,hfr,span,fun j => frameOptionalRow_smooth D raw z sf ds b center hf hsf hds sub frame hfr j,
    floor,fun S hS => (full S hS).1,fun direction hdirection => (full _ (varying_torus_count z.oldRows z.primeTests direction hdirection)).1,lower,?_⟩
  intro S hS
  change 2*(n/20)+8 < Module.finrank ℝ (Stress.markedRowSpan r S)
  have dim := distinguishingScoreDimension hn
  have h := lower S (by omega)
  omega

/-- The physical torus line in a real angle lift. Material and pulse
coordinates have zero velocity. -/
def kernelFrameAngleLine (y : X) (direction : Fin (n/20) → ℝ) (t : ℝ) : X :=
  y + t • (0,direction,0)

@[simp] theorem kernelFrameAngleLine_zero (y : X) (direction : Fin (n/20) → ℝ) :
    kernelFrameAngleLine y direction 0 = y := by simp [kernelFrameAngleLine]

theorem kernelFrameAngleLine_coe (y : X) (direction : Fin (n/20) → ℝ) (t : ℝ) (i : Fin (n/20)) :
    ((kernelFrameAngleLine y direction t).2.1 i : Real.Angle) = (y.2.1 i : Real.Angle) + ((t*direction i : ℝ) : Real.Angle) :=
  Real.Angle.coe_add _ _

/-- The derivative required by the mixed incidence is taken on the true
moving frame. It is computed along the very same integer torus line. -/
theorem kernelFrameAngleLine_optional_derivative {A : Set X} (hA : IsOpen A) (y : X) (hy : y∈A)
    (direction : Fin (n/20) → ℝ) (R : OldLine n → X → (Fin k → ℝ) →L[ℝ] ℝ)
    (hR : ∀ j, ContDiffOn ℝ ∞ (R j) A) (j : OldLine n) (u : Fin k → ℝ) :
    HasDerivAt (fun t => R j (kernelFrameAngleLine y direction t) u)
      ((fderiv ℝ (R j) y (0,direction,0)) u) 0 := by
  let v : X := (0,direction,0)
  have line : HasDerivAt (kernelFrameAngleLine y direction) v 0 := by
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
    refine (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun t => ?_
    change (0 : X) = (y + t • v) - (y + (0 : ℝ) • v) - (t - 0) • v
    simp
  have chart : HasFDerivAt (R j) (fderiv ℝ (R j) y) (kernelFrameAngleLine y direction 0) := by
    rw [kernelFrameAngleLine_zero]
    exact ((hR j).contDiffAt (hA.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt 0 (chart.comp_hasDerivAt 0 line)

#print axioms frameOptionalRow_original
#print axioms NativeExactHeldWindow.original_optional_floor
#print axioms NativeExactHeldWindow.optional_frames

end CriticalEmbedding.Coefficients.FlagStarRows
