import CriticalEmbedding.Coefficients.ActualMixedAngularVariation
import CriticalEmbedding.Coefficients.MovedAngularVariation
import CriticalEmbedding.Coefficients.NativeOptionalKernelCharts
import CriticalEmbedding.Coefficients.NativeMainlineElection
import CriticalEmbedding.Coefficients.NativeHeldKernelTransport
import CriticalEmbedding.Coefficients.NativeFrozenNormalEpi
import CriticalEmbedding.Coefficients.NativeKernelJetWindows

/-! The genuine optional rows in an installed moving kernel frame give
the full mixed rank on one common coupling interval. The angular line
has zero material and pulse velocity. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open MeasureTheory Set Bundle Function Manifold Matrix GlobalEmbedding.Paper Stress Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  FundedInertia Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped ContDiff BigOperators InnerProductSpace Classical Topology AtlasParameterInstances

variable {n : ℕ} {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,E) M] [CompactSpace M] {f : M → ReferenceAmbient n}

local notation "X" => HeldChartMark E (n/20)
local notation "Y" => StressCoordinateModel n
local notation "FrameCoord" => (Fin (2*n-1) → ℝ)

def MixedOnFrame (seed : UnitReferenceSeed (E := E) f) (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (x : M) (y : X) (R : OldLine n → X → FrameCoord →L[ℝ] ℝ) : Prop :=
  ∀ («ω» : Fin (n/20) → ℝ), «ω»≠0 →
    let θ := fun j => (y.2.1 j : Real.Angle)
    let r := fun j => (R j y).toLinearMap
    let rd := fun j => (fderiv ℝ (R j) y (0,«ω»,0)).toLinearMap
    ∀ (l leftDot : normalSpace (I := 𝓘(ℝ,E)) f x), l≠0 →
      let J₀ := seed.scalarParameterVariation x r l (integerEnergyValue A θ)
      let J₁ := seed.mixedParameterVariation x r rd l leftDot A θ «ω»
      Surjective (J₀.prod J₁) ∧ Module.finrank ℝ (J₀.prod J₁).range = 2*(2*n-1) ∧
      ∀ (leftPath : ℝ → normalSpace (I := 𝓘(ℝ,E)) f x), leftPath 0 = l → HasDerivAt leftPath leftDot 0 →
      ∀ (a : NormalCoefficientParameters n) (w : FrameCoord),
        HasDerivAt (fun t => seed.scalarParameterVariation x
          (fun j => (R j (kernelFrameAngleLine y «ω» t)).toLinearMap) (leftPath t)
          (integerEnergyValue A (fun j => ((kernelFrameAngleLine y «ω» t).2.1 j : Real.Angle))) a w) (J₁ a w) 0

theorem mixedOnFrame_of_span (seed : UnitReferenceSeed (E := E) f)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (x : M) (y : X)
    (U : Set X) (hU : IsOpen U) (hy : y∈U) (R : OldLine n → X → FrameCoord →L[ℝ] ℝ)
    (hs : ∀ j, ContDiffOn ℝ ∞ (R j) U)
    (span : ∀ «ω» : Fin (n/20) → ℝ, «ω»≠0 →
      Submodule.span ℝ (range fun i : varyingTorusRows A «ω» => (R i.val y).toLinearMap)=⊤) :
    MixedOnFrame seed A x y R := by
  intro «ω» hn θ r rd l dl hl J₀ J₁
  have hr := seed.mixed_rank x r rd l dl hl A θ «ω» (span «ω» hn)
  refine ⟨seed.full_mixed_parameter_surjective x r rd l dl hl A θ «ω» (span «ω» hn),
    by simpa only [Module.finrank_fin_fun] using hr,?_⟩
  intro line hline hder a w
  let rt (t : ℝ) (j : OldLine n) := (R j (kernelFrameAngleLine y «ω» t)).toLinearMap
  have hd (j : OldLine n) (u : FrameCoord) : HasDerivAt (fun t => rt t j u) (rd j u) 0 :=
    kernelFrameAngleLine_optional_derivative hU y hy «ω» R hs j u
  have h := seed.mixedParameterVariation_hasDerivAt x rt rd line dl hd hder A θ «ω» a w
  have angle (t : ℝ) : (fun j => ((kernelFrameAngleLine y «ω» t).2.1 j : Real.Angle)) = torusLine θ «ω» t :=
    funext (kernelFrameAngleLine_coe y «ω» t)
  simpa only [J₁,r,rt,kernelFrameAngleLine_zero,hline,angle] using h

/-- The mixed readings on a frame at the prescribed coefficient parameter. -/
def MovedMixedOnFrame (seed : UnitReferenceSeed (E := E) f) (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (a : NormalCoefficientParameters n) (x : M) (y : X) (R : OldLine n → X → FrameCoord →L[ℝ] ℝ) : Prop :=
  ∀ («ω» : Fin (n/20) → ℝ), «ω»≠0 →
    let θ := fun j => (y.2.1 j : Real.Angle)
    let r := fun j => (R j y).toLinearMap
    let rd := fun j => (fderiv ℝ (R j) y (0,«ω»,0)).toLinearMap
    ∀ (l leftDot : normalSpace (I := 𝓘(ℝ,E)) f x), l≠0 →
      let J₀ := seed.movedReading a x r l (integerEnergyValue A θ)
      let J₁ := seed.movedMixed a x r rd l leftDot A θ «ω»
      Surjective (J₀.prod J₁) ∧ Module.finrank ℝ (J₀.prod J₁).range = 2*(2*n-1) ∧
      ∀ (leftPath : ℝ → normalSpace (I := 𝓘(ℝ,E)) f x), leftPath 0 = l → HasDerivAt leftPath leftDot 0 →
      ∀ (v : NormalCoefficientParameters n) (w : FrameCoord),
        HasDerivAt (fun t => seed.movedReading a x
          (fun j => (R j (kernelFrameAngleLine y «ω» t)).toLinearMap) (leftPath t)
          (integerEnergyValue A (fun j => ((kernelFrameAngleLine y «ω» t).2.1 j : Real.Angle))) v w) (J₁ v w) 0

theorem movedMixedOnFrame_of_span (seed : UnitReferenceSeed (E := E) f)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (a : NormalCoefficientParameters n) (x : M) (y : X)
    (U : Set X) (hU : IsOpen U) (hy : y∈U) (R : OldLine n → X → FrameCoord →L[ℝ] ℝ)
    (hs : ∀ j, ContDiffOn ℝ ∞ (R j) U)
    (rank : ∀ i, 3 ≤ Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (span : ∀ «ω» : Fin (n/20) → ℝ, «ω»≠0 →
      Submodule.span ℝ (range fun i : varyingTorusRows A «ω» => (R i.val y).toLinearMap)=⊤) :
    MovedMixedOnFrame seed A a x y R := by
  intro «ω» hn θ r rd l dl hl J₀ J₁
  have onto : Surjective (J₀.prod J₁) := seed.moved_mixed_onto a x rank r rd l dl hl A θ «ω» (span «ω» hn)
  refine ⟨onto,?_,?_⟩
  · rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_prod,
      Subspace.dual_finrank_eq, Module.finrank_fin_fun, two_mul (2*n-1)]
  · intro line hline hder v w
    let rt (t : ℝ) (j : OldLine n) := (R j (kernelFrameAngleLine y «ω» t)).toLinearMap
    have hd (j : OldLine n) (u : FrameCoord) : HasDerivAt (fun t => rt t j u) (rd j u) 0 :=
      kernelFrameAngleLine_optional_derivative hU y hy «ω» R hs j u
    have h := seed.movedMixed_hasDerivAt a x rt rd line dl hd hder A θ «ω» v w
    have angle (t : ℝ) : (fun j => ((kernelFrameAngleLine y «ω» t).2.1 j : Real.Angle)) = torusLine θ «ω» t :=
      funext (kernelFrameAngleLine_coe y «ω» t)
    simpa only [J₁,r,rt,kernelFrameAngleLine_zero,hline,angle] using h

private local instance installedMixedAngularRankCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {pos : 0<n} (D : NativeInventory 𝓘(ℝ,E) M n pos) {Nmin : Fin 2 → ℕ}
  (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (sf : OldLine n → M → ℝ) (ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (b : Module.Basis (Fin n) ℝ E) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d : RetainedSite n (D.beforePulse+1) → M → ℝ)
  (metric : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _)) (lo hi δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

def InstalledMixedFrames (seed : UnitReferenceSeed (E := E) f) (ε : ℝ) : Prop :=
  ∀ (c x : M) (hx : x∈(extChartAt 𝓘(ℝ,E) c).source) (v : Fin (n/20) → ℝ) (p : Icc lo hi),
    let y : X := (extChartAt 𝓘(ℝ,E) c x,v,p.val)
    let H₀ := nativeIntegerHeldChart b c D raw z m ρ θ d ds δ C code ε
    ∃ U : Set X, IsOpen U ∧ y∈U ∧ U⊆(extChartAt 𝓘(ℝ,E) c).target ×ˢ univ ∧
      ∃ frame : Fin (2*n-1) → X → Y, (∀ i, ContDiffOn ℝ ∞ (frame i) U) ∧
        (∀ t∈U,LinearIndependent ℝ (fun i => frame i t) ∧ Submodule.span ℝ (range fun i => frame i t)=(H₀ t).ker) ∧
        MixedOnFrame seed z.oldRows x y (frameOptionalRow D raw z sf ds b c frame)

theorem NativeOptionalFramesOn.mixed (seed : UnitReferenceSeed (E := E) f) (ε κ : ℝ)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ) :
    InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε := by
  intro c x hx v p y H₀
  obtain ⟨U,hU,hy,sub,frame,hrank,hold,hs,_,_,hlive,_,_⟩ := frames c x hx v p
  exact ⟨U,hU,hy,sub,frame,hrank,hold,mixedOnFrame_of_span seed z.oldRows x y U hU hy
    (frameOptionalRow D raw z sf ds b c frame) hs hlive⟩

/-- The frames with bounded finite jets realize the mixed parameter derivative
at every displayed mark in their respective compact buffers. -/
theorem NativeOptionalFramesOn.finite_mixed_jets (seed : UnitReferenceSeed (E := E) f)
    (hn : 100 ≤ n) (hraw : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i))
    (ε κ κoriginal : ℝ) (hκoriginal : 0 < κoriginal)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hsol : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞
      (nativeWindowSolution D raw z m ρ θ ds ε))
    (floor : OriginalOptionalFloor D raw z sf ds m ρ θ d metric lo hi δ C code ε κoriginal)
    (center : M) (K : Set X) (hK : IsCompact K)
    (inside : ∀ y∈K, y.1∈(extChartAt 𝓘(ℝ,E) center).target ∧ y.2.2∈Icc lo hi) :
    let H₀ := nativeIntegerHeldChart b center D raw z m ρ θ d ds δ C code ε
    ∃ (t : Finset K) (U B : t → Set X) (frame : t → Fin (2*n-1) → X → Y),
      (K ⊆ ⋃ c : t, interior (B c)) ∧
      (∀ c, IsOpen (U c) ∧ IsCompact (B c) ∧ B c ⊆ U c) ∧
      (∀ c i, ContDiffOn ℝ ∞ (frame c i) (U c)) ∧
      (∀ c y, y∈U c → LinearIndependent ℝ (fun i => frame c i y) ∧
        Submodule.span ℝ (range fun i => frame c i y) = (H₀ y).ker) ∧
      (∀ c j, ContDiffOn ℝ ∞ (frameOptionalRow D raw z sf ds b center (frame c) j) (U c)) ∧
      (∀ r : ℕ, ∃ C₀ : ℝ, 0<C₀ ∧
        (∀ c i a, a≤r → ∀ y∈B c, ‖iteratedFDeriv ℝ a (frame c i) y‖≤C₀) ∧
        ∀ c j a, a≤r → ∀ y∈B c,
          ‖iteratedFDeriv ℝ a (frameOptionalRow D raw z sf ds b center (frame c) j) y‖≤C₀) ∧
      ∀ c y, y∈K ∩ B c →
        MixedOnFrame seed z.oldRows ((extChartAt 𝓘(ℝ,E) center).symm y.1) y
          (frameOptionalRow D raw z sf ds b center (frame c)) := by
  intro H₀
  obtain ⟨t,U,B,frame,cover,buffer,smoothFrame,kernel,smoothRows,prices⟩ :=
    NativeOptionalFramesOn.finite_jets D raw z m ρ sf θ d ds b metric lo hi δ C code
      ε κ frames center K hK inside
  refine ⟨t,U,B,frame,cover,buffer,smoothFrame,kernel,smoothRows,prices,?_⟩
  intro c y hy
  have hyU := (buffer c).2.2 hy.2
  obtain ⟨htarget,hpulse⟩ := inside y hy.1
  let x := (extChartAt 𝓘(ℝ,E) center).symm y.1
  have hx : x ∈ (extChartAt 𝓘(ℝ,E) center).source := (extChartAt 𝓘(ℝ,E) center).map_target htarget
  have he : (extChartAt 𝓘(ℝ,E) center x,y.2.1,y.2.2) = y := by
    rw [(extChartAt 𝓘(ℝ,E) center).right_inv htarget]
  have rows := kernel_frame_original_rows D raw z m ρ sf θ d ds b metric lo hi δ C code
    hn hraw ε κoriginal hκoriginal hsol floor center x hx y.2.1 ⟨y.2.2,hpulse⟩ (frame c)
    (by simpa only [he] using (kernel c y hyU).1)
    (by simpa only [he] using (kernel c y hyU).2)
  apply mixedOnFrame_of_span seed z.oldRows x y (U c) (buffer c).1 hyU
    (frameOptionalRow D raw z sf ds b center (frame c)) (smoothRows c)
  simpa only [he] using rows.2.2.1

#print axioms NativeOptionalFramesOn.finite_mixed_jets

/-- One parameter ball works for every mark of every compact buffer, with the
same frame and optional-row jet bounds at every parameter. -/
theorem NativeOptionalFramesOn.finite_moved_mixed_jets (seed : UnitReferenceSeed (E := E) f)
    (hfRef : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : 100 ≤ n) (hraw : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i))
    (ε κ κoriginal : ℝ) (hκoriginal : 0 < κoriginal)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hsol : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞
      (nativeWindowSolution D raw z m ρ θ ds ε))
    (floor : OriginalOptionalFloor D raw z sf ds m ρ θ d metric lo hi δ C code ε κoriginal)
    (center : M) (K : Set X) (hK : IsCompact K)
    (inside : ∀ y∈K, y.1∈(extChartAt 𝓘(ℝ,E) center).target ∧ y.2.2∈Icc lo hi) :
    let H₀ := nativeIntegerHeldChart b center D raw z m ρ θ d ds δ C code ε
    ∃ radius : ℝ, 0 < radius ∧
      ∃ (t : Finset K) (U B : t → Set X) (frame : t → Fin (2*n-1) → X → Y),
        (K ⊆ ⋃ c : t, interior (B c)) ∧
        (∀ c, IsOpen (U c) ∧ IsCompact (B c) ∧ B c ⊆ U c) ∧
        (∀ c i, ContDiffOn ℝ ∞ (frame c i) (U c)) ∧
        (∀ c y, y∈U c → LinearIndependent ℝ (fun i => frame c i y) ∧
          Submodule.span ℝ (range fun i => frame c i y) = (H₀ y).ker) ∧
        (∀ c j, ContDiffOn ℝ ∞ (frameOptionalRow D raw z sf ds b center (frame c) j) (U c)) ∧
        (∀ r : ℕ, ∃ C₀ : ℝ, 0<C₀ ∧
          (∀ c i a, a≤r → ∀ y∈B c, ‖iteratedFDeriv ℝ a (frame c i) y‖≤C₀) ∧
          ∀ c j a, a≤r → ∀ y∈B c,
            ‖iteratedFDeriv ℝ a (frameOptionalRow D raw z sf ds b center (frame c) j) y‖≤C₀) ∧
        ∀ a ∈ Metric.closedBall (0 : NormalCoefficientParameters n) radius, ∀ c y, y∈K ∩ B c →
          MovedMixedOnFrame seed z.oldRows a ((extChartAt 𝓘(ℝ,E) center).symm y.1) y
            (frameOptionalRow D raw z sf ds b center (frame c)) := by
  intro H₀
  obtain ⟨radius,hr,rank⟩ := seed.rank_neighborhood hfRef hinj
  obtain ⟨t,U,B,frame,cover,buffer,smoothFrame,kernel,smoothRows,prices⟩ :=
    NativeOptionalFramesOn.finite_jets D raw z m ρ sf θ d ds b metric lo hi δ C code
      ε κ frames center K hK inside
  refine ⟨radius,hr,t,U,B,frame,cover,buffer,smoothFrame,kernel,smoothRows,prices,?_⟩
  intro a ha c y hy
  have hyU := (buffer c).2.2 hy.2
  obtain ⟨htarget,hpulse⟩ := inside y hy.1
  let x := (extChartAt 𝓘(ℝ,E) center).symm y.1
  have hx : x ∈ (extChartAt 𝓘(ℝ,E) center).source := (extChartAt 𝓘(ℝ,E) center).map_target htarget
  have he : (extChartAt 𝓘(ℝ,E) center x,y.2.1,y.2.2) = y :=
    congrArg (fun q : E => (q,y.2)) ((extChartAt 𝓘(ℝ,E) center).right_inv htarget)
  have rows := kernel_frame_original_rows D raw z m ρ sf θ d ds b metric lo hi δ C code
    hn hraw ε κoriginal hκoriginal hsol floor center x hx y.2.1 ⟨y.2.2,hpulse⟩ (frame c)
    (by simpa only [he] using (kernel c y hyU).1)
    (by simpa only [he] using (kernel c y hyU).2)
  apply movedMixedOnFrame_of_span seed z.oldRows a x y (U c) (buffer c).1 hyU
    (frameOptionalRow D raw z sf ds b center (frame c)) (smoothRows c) (fun i => rank a ha i x)
  simpa only [he] using rows.2.2.1

#print axioms NativeOptionalFramesOn.finite_moved_mixed_jets

/-- The parameter radius is uniform over all chart centers and all compact buffers. -/
theorem NativeOptionalFramesOn.finite_moved_mixed_jet_family (seed : UnitReferenceSeed (E := E) f)
    (hfRef : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : 100 ≤ n) (hraw : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i))
    (ε κ κoriginal : ℝ) (hκoriginal : 0 < κoriginal)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ)
    (hsol : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞
      (nativeWindowSolution D raw z m ρ θ ds ε))
    (floor : OriginalOptionalFloor D raw z sf ds m ρ θ d metric lo hi δ C code ε κoriginal) :
    ∃ radius : ℝ, 0 < radius ∧ ∀ (center : M) (K : Set X), IsCompact K →
      (∀ y∈K, y.1∈(extChartAt 𝓘(ℝ,E) center).target ∧ y.2.2∈Icc lo hi) →
      let H₀ := nativeIntegerHeldChart b center D raw z m ρ θ d ds δ C code ε
      ∃ (t : Finset K) (U B : t → Set X) (frame : t → Fin (2*n-1) → X → Y),
        (K ⊆ ⋃ c : t, interior (B c)) ∧
        (∀ c, IsOpen (U c) ∧ IsCompact (B c) ∧ B c ⊆ U c) ∧
        (∀ c i, ContDiffOn ℝ ∞ (frame c i) (U c)) ∧
        (∀ c y, y∈U c → LinearIndependent ℝ (fun i => frame c i y) ∧
          Submodule.span ℝ (range fun i => frame c i y) = (H₀ y).ker) ∧
        (∀ c j, ContDiffOn ℝ ∞ (frameOptionalRow D raw z sf ds b center (frame c) j) (U c)) ∧
        (∀ r : ℕ, ∃ C₀ : ℝ, 0<C₀ ∧
          (∀ c i a, a≤r → ∀ y∈B c, ‖iteratedFDeriv ℝ a (frame c i) y‖≤C₀) ∧
          ∀ c j a, a≤r → ∀ y∈B c,
            ‖iteratedFDeriv ℝ a (frameOptionalRow D raw z sf ds b center (frame c) j) y‖≤C₀) ∧
        ∀ a ∈ Metric.closedBall (0 : NormalCoefficientParameters n) radius, ∀ c y, y∈K ∩ B c →
          MovedMixedOnFrame seed z.oldRows a ((extChartAt 𝓘(ℝ,E) center).symm y.1) y
            (frameOptionalRow D raw z sf ds b center (frame c)) := by
  obtain ⟨radius,hr,rank⟩ := seed.rank_neighborhood hfRef hinj
  refine ⟨radius,hr,?_⟩
  intro center K hK inside H₀
  obtain ⟨t,U,B,frame,cover,buffer,smoothFrame,kernel,smoothRows,prices⟩ :=
    NativeOptionalFramesOn.finite_jets D raw z m ρ sf θ d ds b metric lo hi δ C code
      ε κ frames center K hK inside
  refine ⟨t,U,B,frame,cover,buffer,smoothFrame,kernel,smoothRows,prices,?_⟩
  intro a ha c y hy
  have hyU := (buffer c).2.2 hy.2
  obtain ⟨htarget,hpulse⟩ := inside y hy.1
  let x := (extChartAt 𝓘(ℝ,E) center).symm y.1
  have hx : x ∈ (extChartAt 𝓘(ℝ,E) center).source := (extChartAt 𝓘(ℝ,E) center).map_target htarget
  have he : (extChartAt 𝓘(ℝ,E) center x,y.2.1,y.2.2) = y :=
    congrArg (fun q : E => (q,y.2)) ((extChartAt 𝓘(ℝ,E) center).right_inv htarget)
  have rows := kernel_frame_original_rows D raw z m ρ sf θ d ds b metric lo hi δ C code
    hn hraw ε κoriginal hκoriginal hsol floor center x hx y.2.1 ⟨y.2.2,hpulse⟩ (frame c)
    (by simpa only [he] using (kernel c y hyU).1)
    (by simpa only [he] using (kernel c y hyU).2)
  apply movedMixedOnFrame_of_span seed z.oldRows a x y (U c) (buffer c).1 hyU
    (frameOptionalRow D raw z sf ds b center (frame c)) (smoothRows c) (fun i => rank a ha i x)
  simpa only [he] using rows.2.2.1

#print axioms NativeOptionalFramesOn.finite_moved_mixed_jet_family

theorem NativeExactHeldWindow.mixed_angular_frame (seed : UnitReferenceSeed (E := E) f) (hn : 100≤n)
    (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i)) (hsf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (sf i))
    (hds : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (ds i)) (hd : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (d i))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) :
    ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε ∈ Ioc 0 a,
      NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε := by
  obtain ⟨a,κ,ha,hκ,frames⟩ := NativeExactHeldWindow.optional_frames D raw z sf ds b m ρ θ d metric lo hi δ C code
    hn hf hsf hds hd win
  refine ⟨a,κ,ha,hκ,fun ε hε => ⟨frames ε hε,?_⟩⟩
  exact NativeOptionalFramesOn.mixed D raw z sf ds b m ρ θ d metric lo hi δ C code seed ε κ (frames ε hε)

/-- On one positive coupling interval, the optional and mixed frame bounds,
the original kernel comparison, and the marked rank and direction bounds
hold for the same elected data. The optional Gram floor is unchanged. -/
theorem NativeBasicRankWindow.mixed_angular_kernel_frame (seed : UnitReferenceSeed (E := E) f)
    (hn : 100 ≤ n) (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hsf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (d i))
    (win : NativeBasicRankWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) :
    ∃ a κ : ℝ, 0 < a ∧ 0 < κ ∧ ∀ ε ∈ Ioc 0 a,
      NativeOptionalFramesOn D raw z sf ds b m ρ θ d metric lo hi δ C code ε κ ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b metric D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      ∀ mark : PaidMark n M lo hi,
        NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) := by
  have held := NativeBasicRankWindow.exact_held D raw z m ρ sf θ d ds b metric lo hi δ C code win
  obtain ⟨am,κ,hm,hκ,mixed⟩ := NativeExactHeldWindow.mixed_angular_frame D raw z sf ds b m ρ θ d
    metric lo hi δ C code seed hn hf hsf hds hd held
  obtain ⟨ak,hk,kernel⟩ := KernelTransport.original_kernel_comparison b metric D raw z m ρ θ d ds δ C code
    (lo := lo) (hi := hi) sf (by omega : 4 ≤ n) hf hd held
  obtain ⟨ar,hr,ranks⟩ := NativeBasicRankWindow.rank_direction_interval D raw z m ρ sf θ d ds b
    metric lo hi δ C code win
  refine ⟨min am (min ak ar),κ,lt_min hm (lt_min hk hr),hκ,?_⟩
  intro ε hε
  obtain ⟨opt,frame⟩ := mixed ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  have hrest : ε ≤ min ak ar := hε.2.trans (min_le_right _ _)
  exact ⟨opt,frame,kernel ε ⟨hε.1,hrest.trans (min_le_left _ _)⟩,
    ranks ε ⟨hε.1,hrest.trans (min_le_right _ _)⟩⟩

/-- Choose a coupling below the prescribed bound where the mainline geometry
and its marked ranks also carry the mixed frame and original kernel comparison. -/
theorem NativeMainlineWindow.choose_mixed_kernel (seed : UnitReferenceSeed (E := E) f)
    (hn : 4 ≤ n) (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (d i))
    (full : NativeMainlineWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) (upper : ℝ) (hu : 0 < upper) :
    ∃ ε ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
      NativeMainlineGeometry D raw z m ρ sf θ d ds b metric lo hi δ C code ε κ ∧
      (∀ mark : PaidMark n M lo hi,
        NativeExactHeldAt D raw z m ρ θ d ds b metric δ C code ε mark ∧
        NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark)) ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b metric D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε := by
  have basic := NativeMainlineWindow.basic D raw z m ρ sf θ d ds b metric lo hi δ C code full
  have held := NativeBasicRankWindow.exact_held D raw z m ρ sf θ d ds b metric lo hi δ C code basic
  obtain ⟨ak,hak,kernels⟩ := KernelTransport.original_kernel_comparison b metric D raw z m ρ θ d ds δ C code
    (lo := lo) (hi := hi) sf hn hf hd held
  obtain ⟨ε,hε,κ,hκ,geometry,marks⟩ := NativeMainlineWindow.choose D raw z m ρ sf θ d ds b
    metric lo hi δ C code full (min upper ak) (lt_min hu hak)
  have hk : ε ∈ Ioc 0 ak := ⟨hε.1,hε.2.le.trans (min_le_right _ _)⟩
  have frame := NativeOptionalFramesOn.mixed D raw z sf ds b m ρ θ d metric lo hi δ C code
    seed ε κ geometry.2.1
  exact ⟨ε,⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,κ,hκ,geometry,marks,frame,kernels ε hk⟩

/-- At the coupling chosen for the mixed frame and kernel comparison, every
plateau bound also controls the complex radical of the original held pencil. -/
theorem NativeMainlineWindow.choose_mixed_kernel_complex (seed : UnitReferenceSeed (E := E) f)
    (hn : 4 ≤ n) (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (d i))
    (full : NativeMainlineWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) (upper : ℝ) (hu : 0 < upper) :
    ∃ ε ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
      NativeMainlineGeometry D raw z m ρ sf θ d ds b metric lo hi δ C code ε κ ∧
      (∀ mark : PaidMark n M lo hi,
        NativeExactHeldAt D raw z m ρ θ d ds b metric δ C code ε mark ∧
        NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        NativeStress.OriginalComplexDirections D b mark.1
          (NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark)) ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b metric D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε := by
  obtain ⟨ε,hε,κ,hκ,geometry,marks,frame,kernel⟩ := NativeMainlineWindow.choose_mixed_kernel
    D raw z sf ds b m ρ θ d metric lo hi δ C code seed hn hf hd full upper hu
  refine ⟨ε,hε,κ,hκ,geometry,?_,frame,kernel⟩
  intro mark
  obtain ⟨exactHeld,basic,directions⟩ := marks mark
  exact ⟨exactHeld,basic,directions,NativeStress.original_complex_direction_bounds D b _ _
    (NativeStress.native_original_products D raw hf z m ρ θ d ds δ C code ε mark) directions⟩

/-- The moving normal epimorphism and the mixed kernel data use the same
coupling, metric and reference immersion. -/
theorem NativeMainlineWindow.choose_mixed_normal_epimorphism (seed : UnitReferenceSeed (E := E) f)
    (hfRef : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : 4 ≤ n) (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (d i))
    (full : NativeMainlineWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) (upper : ℝ) (hu : 0 < upper) :
    ∃ ε ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
      NativeMainlineGeometry D raw z m ρ sf θ d ds b metric lo hi δ C code ε κ ∧
      (∀ mark : PaidMark n M lo hi,
        NativeExactHeldAt D raw z m ρ θ d ds b metric δ C code ε mark ∧
        NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        NativeStress.OriginalComplexDirections D b mark.1
          (NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark)) ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b metric D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      FrozenNormal.MovingNormalEpimorphism b D raw z m ρ θ d ds δ C code ε f metric (lo := lo) (hi := hi) := by
  have basic := NativeMainlineWindow.basic D raw z m ρ sf θ d ds b metric lo hi δ C code full
  have held := NativeBasicRankWindow.exact_held D raw z m ρ sf θ d ds b metric lo hi δ C code basic
  obtain ⟨a,ha,normal⟩ := FrozenNormal.original_normal_epimorphism b D raw z m ρ θ d ds δ C code f metric
    sf hn hf hd hfRef hinj held
  obtain ⟨ε,hε,κ,hκ,geometry,marks,mixed,kernel⟩ := NativeMainlineWindow.choose_mixed_kernel_complex
    D raw z sf ds b m ρ θ d metric lo hi δ C code seed hn hf hd full (min upper a) (lt_min hu ha)
  exact ⟨ε,⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,κ,hκ,geometry,marks,mixed,kernel,
    normal ε ⟨hε.1,hε.2.le.trans (min_le_right _ _)⟩⟩

#print axioms NativeMainlineWindow.choose_mixed_normal_epimorphism

/-- The complex directions and the finite chart frames use one coupling.
Each compact buffer controls all finite derivative orders of its frame and
optional rows, with mixed rank on the part of the buffer in the given set. -/
theorem NativeMainlineWindow.choose_mixed_kernel_complex_jets (seed : UnitReferenceSeed (E := E) f)
    (hn : 100 ≤ n) (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (d i))
    (full : NativeMainlineWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) (upper : ℝ) (hu : 0 < upper)
    (center : M) (K : Set X) (hK : IsCompact K)
    (inside : ∀ y∈K, y.1∈(extChartAt 𝓘(ℝ,E) center).target ∧ y.2.2∈Icc lo hi) :
    ∃ ε ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
      NativeMainlineGeometry D raw z m ρ sf θ d ds b metric lo hi δ C code ε κ ∧
      (∀ mark : PaidMark n M lo hi,
        NativeExactHeldAt D raw z m ρ θ d ds b metric δ C code ε mark ∧
        NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        NativeStress.OriginalComplexDirections D b mark.1
          (NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark)) ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b metric D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      let H₀ := nativeIntegerHeldChart b center D raw z m ρ θ d ds δ C code ε
      ∃ (t : Finset K) (U B : t → Set X) (frame : t → Fin (2*n-1) → X → Y),
        (K ⊆ ⋃ c : t, interior (B c)) ∧
        (∀ c, IsOpen (U c) ∧ IsCompact (B c) ∧ B c ⊆ U c) ∧
        (∀ c i, ContDiffOn ℝ ∞ (frame c i) (U c)) ∧
        (∀ c y, y∈U c → LinearIndependent ℝ (fun i => frame c i y) ∧
          Submodule.span ℝ (range fun i => frame c i y) = (H₀ y).ker) ∧
        (∀ c j, ContDiffOn ℝ ∞ (frameOptionalRow D raw z sf ds b center (frame c) j) (U c)) ∧
        (∀ r : ℕ, ∃ C₀ : ℝ, 0<C₀ ∧
          (∀ c i a, a≤r → ∀ y∈B c, ‖iteratedFDeriv ℝ a (frame c i) y‖≤C₀) ∧
          ∀ c j a, a≤r → ∀ y∈B c,
            ‖iteratedFDeriv ℝ a (frameOptionalRow D raw z sf ds b center (frame c) j) y‖≤C₀) ∧
        ∀ c y, y∈K ∩ B c → MixedOnFrame seed z.oldRows ((extChartAt 𝓘(ℝ,E) center).symm y.1)
          y (frameOptionalRow D raw z sf ds b center (frame c)) := by
  obtain ⟨a,_,κoriginal,ha,_,hκoriginal,works⟩ :=
    NativeMainlineWindow.original_floor_and_geometry D raw z m ρ sf θ d ds b metric lo hi δ C code full
  obtain ⟨ε,hε,κ,hκ,geometry,marks,mixed,kernel⟩ := NativeMainlineWindow.choose_mixed_kernel_complex
    D raw z sf ds b m ρ θ d metric lo hi δ C code seed (by omega : 4 ≤ n) hf hd full (min upper a) (lt_min hu ha)
  have he : ε ∈ Ioc 0 a := ⟨hε.1,hε.2.le.trans (min_le_right _ _)⟩
  obtain ⟨_,floor,solve⟩ := works ε he
  refine ⟨ε,⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,κ,hκ,geometry,marks,mixed,kernel,?_⟩
  exact NativeOptionalFramesOn.finite_mixed_jets D raw z sf ds b m ρ θ d metric lo hi δ C code seed hn hf
    ε κ κoriginal hκoriginal geometry.2.1 solve floor center K hK inside

/-- A single coupling works for every compact set of displayed marks.
For each such set the same buffered frames control every finite jet order. -/
theorem NativeMainlineWindow.choose_mixed_kernel_complex_jet_family (seed : UnitReferenceSeed (E := E) f)
    (hn : 100 ≤ n) (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (d i))
    (full : NativeMainlineWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) (upper : ℝ) (hu : 0 < upper) :
    ∃ ε ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
      NativeMainlineGeometry D raw z m ρ sf θ d ds b metric lo hi δ C code ε κ ∧
      (∀ mark : PaidMark n M lo hi,
        NativeExactHeldAt D raw z m ρ θ d ds b metric δ C code ε mark ∧
        NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        NativeStress.OriginalComplexDirections D b mark.1
          (NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark)) ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b metric D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      ∀ (center : M) (K : Set X), IsCompact K →
        (∀ y∈K, y.1∈(extChartAt 𝓘(ℝ,E) center).target ∧ y.2.2∈Icc lo hi) →
        let H₀ := nativeIntegerHeldChart b center D raw z m ρ θ d ds δ C code ε
        ∃ (t : Finset K) (U B : t → Set X) (frame : t → Fin (2*n-1) → X → Y),
          (K ⊆ ⋃ c : t, interior (B c)) ∧
          (∀ c, IsOpen (U c) ∧ IsCompact (B c) ∧ B c ⊆ U c) ∧
          (∀ c i, ContDiffOn ℝ ∞ (frame c i) (U c)) ∧
          (∀ c y, y∈U c → LinearIndependent ℝ (fun i => frame c i y) ∧
            Submodule.span ℝ (range fun i => frame c i y) = (H₀ y).ker) ∧
          (∀ c j, ContDiffOn ℝ ∞ (frameOptionalRow D raw z sf ds b center (frame c) j) (U c)) ∧
          (∀ r : ℕ, ∃ C₀ : ℝ, 0<C₀ ∧
            (∀ c i a, a≤r → ∀ y∈B c, ‖iteratedFDeriv ℝ a (frame c i) y‖≤C₀) ∧
            ∀ c j a, a≤r → ∀ y∈B c,
              ‖iteratedFDeriv ℝ a (frameOptionalRow D raw z sf ds b center (frame c) j) y‖≤C₀) ∧
          ∀ c y, y∈K ∩ B c → MixedOnFrame seed z.oldRows ((extChartAt 𝓘(ℝ,E) center).symm y.1)
            y (frameOptionalRow D raw z sf ds b center (frame c)) := by
  obtain ⟨a,_,κoriginal,ha,_,hκoriginal,works⟩ :=
    NativeMainlineWindow.original_floor_and_geometry D raw z m ρ sf θ d ds b metric lo hi δ C code full
  obtain ⟨ε,hε,κ,hκ,geometry,marks,mixed,kernel⟩ := NativeMainlineWindow.choose_mixed_kernel_complex
    D raw z sf ds b m ρ θ d metric lo hi δ C code seed (by omega : 4 ≤ n) hf hd full (min upper a) (lt_min hu ha)
  have he : ε ∈ Ioc 0 a := ⟨hε.1,hε.2.le.trans (min_le_right _ _)⟩
  obtain ⟨_,floor,solve⟩ := works ε he
  refine ⟨ε,⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,κ,hκ,geometry,marks,mixed,kernel,?_⟩
  intro center K hK inside
  exact NativeOptionalFramesOn.finite_mixed_jets D raw z sf ds b m ρ θ d metric lo hi δ C code seed hn hf
    ε κ κoriginal hκoriginal geometry.2.1 solve floor center K hK inside

#print axioms NativeMainlineWindow.choose_mixed_kernel_complex_jet_family

/-- The elected coupling and a positive parameter radius work for every compact
set of displayed marks, with one frame family per set for the entire ball. -/
theorem NativeMainlineWindow.choose_moved_mixed_kernel_jet_family (seed : UnitReferenceSeed (E := E) f)
    (hfRef : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : 100 ≤ n) (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (d i))
    (full : NativeMainlineWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) (upper : ℝ) (hu : 0 < upper) :
    ∃ ε ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
      NativeMainlineGeometry D raw z m ρ sf θ d ds b metric lo hi δ C code ε κ ∧
      (∀ mark : PaidMark n M lo hi,
        NativeExactHeldAt D raw z m ρ θ d ds b metric δ C code ε mark ∧
        NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        NativeStress.OriginalComplexDirections D b mark.1
          (NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark)) ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b metric D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      ∃ radius : ℝ, 0 < radius ∧ ∀ (center : M) (K : Set X), IsCompact K →
        (∀ y∈K, y.1∈(extChartAt 𝓘(ℝ,E) center).target ∧ y.2.2∈Icc lo hi) →
        let H₀ := nativeIntegerHeldChart b center D raw z m ρ θ d ds δ C code ε
        ∃ (t : Finset K) (U B : t → Set X) (frame : t → Fin (2*n-1) → X → Y),
          (K ⊆ ⋃ c : t, interior (B c)) ∧
          (∀ c, IsOpen (U c) ∧ IsCompact (B c) ∧ B c ⊆ U c) ∧
          (∀ c i, ContDiffOn ℝ ∞ (frame c i) (U c)) ∧
          (∀ c y, y∈U c → LinearIndependent ℝ (fun i => frame c i y) ∧
            Submodule.span ℝ (range fun i => frame c i y) = (H₀ y).ker) ∧
          (∀ c j, ContDiffOn ℝ ∞ (frameOptionalRow D raw z sf ds b center (frame c) j) (U c)) ∧
          (∀ r : ℕ, ∃ C₀ : ℝ, 0<C₀ ∧
            (∀ c i a, a≤r → ∀ y∈B c, ‖iteratedFDeriv ℝ a (frame c i) y‖≤C₀) ∧
            ∀ c j a, a≤r → ∀ y∈B c,
              ‖iteratedFDeriv ℝ a (frameOptionalRow D raw z sf ds b center (frame c) j) y‖≤C₀) ∧
          ∀ a ∈ Metric.closedBall (0 : NormalCoefficientParameters n) radius, ∀ c y, y∈K ∩ B c →
            MovedMixedOnFrame seed z.oldRows a ((extChartAt 𝓘(ℝ,E) center).symm y.1) y
              (frameOptionalRow D raw z sf ds b center (frame c)) := by
  obtain ⟨a,_,κoriginal,ha,_,hκoriginal,works⟩ :=
    NativeMainlineWindow.original_floor_and_geometry D raw z m ρ sf θ d ds b metric lo hi δ C code full
  obtain ⟨ε,hε,κ,hκ,geometry,marks,mixed,kernel⟩ := NativeMainlineWindow.choose_mixed_kernel_complex
    D raw z sf ds b m ρ θ d metric lo hi δ C code seed (by omega : 4 ≤ n) hf hd full (min upper a) (lt_min hu ha)
  have he : ε ∈ Ioc 0 a := ⟨hε.1,hε.2.le.trans (min_le_right _ _)⟩
  obtain ⟨_,floor,solve⟩ := works ε he
  refine ⟨ε,⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,κ,hκ,geometry,marks,mixed,kernel,?_⟩
  exact NativeOptionalFramesOn.finite_moved_mixed_jet_family D raw z sf ds b m ρ θ d metric lo hi δ C code
    seed hfRef hinj hn hf ε κ κoriginal hκoriginal geometry.2.1 solve floor

#print axioms NativeMainlineWindow.choose_moved_mixed_kernel_jet_family

/-- A smooth reference immersion supplies the normal seed for the mixed
frame on the already elected mainline window. -/
theorem NativeMainlineWindow.choose_reference_mixed_kernel (f : M → ReferenceAmbient n)
    (hfRef : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x)) (hn : 11 ≤ n)
    (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (d i))
    (full : NativeMainlineWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) (upper : ℝ) (hu : 0 < upper) :
    ∃ seed : UnitReferenceSeed (E := E) f, ∃ ε ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
      NativeMainlineGeometry D raw z m ρ sf θ d ds b metric lo hi δ C code ε κ ∧
      (∀ mark : PaidMark n M lo hi,
        NativeExactHeldAt D raw z m ρ θ d ds b metric δ C code ε mark ∧
        NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark)) ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b metric D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε := by
  have hdim : Module.finrank ℝ E = n := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  obtain ⟨seed⟩ := exists_unitReferenceSeed hn hdim f hfRef hinj
  exact ⟨seed, NativeMainlineWindow.choose_mixed_kernel D raw z sf ds b m ρ θ d metric lo hi δ C code
    seed (by omega : 4 ≤ n) hf hd full upper hu⟩

def NativeMixedAngularFiber (seed : UnitReferenceSeed (E := E) f) (Cdrop : ℕ) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := 𝓘(ℝ,E)) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := 𝓘(ℝ,E)) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := 𝓘(ℝ,E)) (rewrittenList pos D.name raw ρ θ base) D.name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := 𝓘(ℝ,E)) pos D.name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms D.name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows 𝓘(ℝ,E) (rewrittenList pos D.name raw ρ θ base) (fundedReceiver D.name) (Fin.last D.beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m ∧
          NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code ∧
          ∃ a κ : ℝ, 0<a ∧ 0<κ ∧ ∀ ε ∈ Ioc 0 a,
            NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε κ ∧
            InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε

theorem NativeExactHeldFiber.mixed_angular (seed : UnitReferenceSeed (E := E) f) (Cdrop : ℕ) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (full : NativeExactHeldFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C) :
    NativeMixedAngularFiber D seed Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := full
  unfold NativeMixedAngularFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hJz,cand,win⟩ := choose δ hδ J hJ hbase
  obtain ⟨hn,_⟩ := cand.2.2.2.2.2
  exact ⟨z,m,hJz,cand,win,NativeExactHeldWindow.mixed_angular_frame D raw z sf ds b m ρ θ d g lo hi δ C code
    seed hn (fun i => (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i)) prog.switch_smooth
    sites.layout.selector_smooth sites.layout.donor_smooth win⟩

theorem NativeInventory.elect_mixed_angular (f : M → ReferenceAmbient n)
    (hfRef : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x)) (Cdrop : ℕ)
    (hn : max (nativeCoefficientThreshold Cdrop) (fundedInertiaThreshold 35) ≤ n)
    (hd : Module.finrank ℝ E = n) (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (f₀ i)) (Nmin : Fin 2 → ℕ)
    (lo hi : ℝ) (hl : 0<lo)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W)
    (hw : W.Nonempty) :
    let b := (Module.finBasis ℝ E).reindex (finCongr hd)
    ∃ seed : UnitReferenceSeed (E := E) f, ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := 𝓘(ℝ,E)) bank ∧
    ∃ w ∈ W, ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
      ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
        NativeMixedAngularFiber D seed Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  intro b
  have hn' : 11≤n := by
    have ht := (le_max_left (nativeCoefficientThreshold Cdrop) (fundedInertiaThreshold 35)).trans hn
    unfold nativeCoefficientThreshold at ht
    omega
  obtain ⟨seed⟩ := exists_unitReferenceSeed hn' hd f hfRef hinj
  obtain ⟨C,hC,dist,old,hold,bank,hbank,library,w,hw',t,hit⟩ := NativeInventory.elect_exact_kernel
    D Cdrop hn hd g f₀ hf Nmin lo hi hl W hW hw
  refine ⟨seed,C,hC,dist,old,hold,bank,hbank,library,w,hw',t,?_⟩
  intro region hreg
  exact NativeExactHeldFiber.mixed_angular D seed Cdrop Nmin f₀ hf t b g old bank w region lo hi C (hit region hreg)

/-- The inherited mainline election, with mixed angular and kernel data at
one coupling below each prescribed bound on the same Fourier candidate. -/
def NativeMainlineMixedFiber (seed : UnitReferenceSeed (E := E) f) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := 𝓘(ℝ,E)) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := 𝓘(ℝ,E)) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := 𝓘(ℝ,E)) (rewrittenList pos D.name raw ρ θ base) D.name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := 𝓘(ℝ,E)) pos D.name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms D.name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows 𝓘(ℝ,E) (rewrittenList pos D.name raw ρ θ base) (fundedReceiver D.name) (Fin.last D.beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate D 35 f₀ t b g ρ sf θ sw d ds lo hi C code z m ∧
          NativeMainlineWindow D raw z m ρ sf θ d ds b g lo hi δ C code ∧
          (∀ upper : ℝ, 0 < upper → ∃ ε ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
            NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε κ ∧
            (∀ mark : PaidMark n M lo hi,
              NativeExactHeldAt D raw z m ρ θ d ds b g δ C code ε mark ∧
              NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
              RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
              NativeStress.OriginalComplexDirections D b mark.1
                (NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark)) ∧
            InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
            KernelTransport.ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε) ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos D.name D.reserve D.atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos D.name D.reserve D.atlas b held

/-- Forget the mixed coupling estimates on the same mainline witnesses. -/
theorem NativeMainlineMixedFiber.mainline {seed : UnitReferenceSeed (E := E) f} {Nmin : Fin 2 → ℕ}
    {f₀ : D.Inputs → M → ℝ} {t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ}
    {b : Module.Basis (Fin n) ℝ E} {g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
    {old : Set (OldLine n → M → ℝ)} {bank : Set (Fin 2 → M → ℝ)}
    {w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)}
    {region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)} {lo hi : ℝ} {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    (mixed : NativeMainlineMixedFiber D seed Nmin f₀ t b g old bank w region lo hi C) :
    NativeMainlineFiber D Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := mixed
  unfold NativeMainlineFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,cand,paid,_,initial,prefixPass⟩ := choose δ hδ J hJ hbase
  exact ⟨z,m,hm,cand,paid,initial,prefixPass⟩

/-- Extract the original complex-direction window at the coupling of the
mixed frame, retaining the election and the material prefix bounds. -/
theorem NativeMainlineMixedFiber.complex_directions {seed : UnitReferenceSeed (E := E) f} {Nmin : Fin 2 → ℕ}
    {f₀ : D.Inputs → M → ℝ} {t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ}
    {b : Module.Basis (Fin n) ℝ E} {g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
    {old : Set (OldLine n → M → ℝ)} {bank : Set (Fin 2 → M → ℝ)}
    {w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)}
    {region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)} {lo hi : ℝ} {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    (mixed : NativeMainlineMixedFiber D seed Nmin f₀ t b g old bank w region lo hi C) :
    NativeComplexDirectionFiber D Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := mixed
  unfold NativeComplexDirectionFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,cand,paid,bounds,initial,prefixPass⟩ := choose δ hδ J hJ hbase
  refine ⟨z,m,hm,cand,paid,?_,initial,prefixPass⟩
  intro upper hu
  obtain ⟨ε,hε,κ,hκ,geometry,marks,_,_⟩ := bounds upper hu
  refine ⟨ε,hε,κ,hκ,geometry,?_⟩
  intro mark
  obtain ⟨exactHeld,_,_,complex⟩ := marks mark
  exact ⟨exactHeld,complex⟩

theorem NativeMainlineFiber.mixed_kernel (seed : UnitReferenceSeed (E := E) f) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (full : NativeMainlineFiber D Nmin f₀ t b g old bank w region lo hi C) :
    NativeMainlineMixedFiber D seed Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := full
  unfold NativeMainlineMixedFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,cand,paid,initial,prefixPass⟩ := choose δ hδ J hJ hbase
  obtain ⟨hn,_⟩ := cand.2.2.2.2.2
  have hr : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i) :=
    fun i => (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i)
  refine ⟨z,m,hm,cand,paid,?_,initial,prefixPass⟩
  intro upper hu
  exact NativeMainlineWindow.choose_mixed_kernel_complex D raw z sf ds b m ρ θ d g lo hi δ C code
    seed (by omega : 4 ≤ n) hr sites.layout.donor_smooth paid upper hu

/-- A single mainline election supplies the code, parameters and every region
for one normal seed of the prescribed reference immersion. -/
theorem NativeInventory.elect_mainline_mixed_kernel (f : M → ReferenceAmbient n)
    (hfRef : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : nativeBasicRankThreshold ≤ n)
    (hd : Module.finrank ℝ E = n) (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (f₀ i)) (Nmin : Fin 2 → ℕ)
    (lo hi : ℝ) (hl : 0<lo)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W)
    (hw : W.Nonempty) :
    let b := (Module.finBasis ℝ E).reindex (finCongr hd)
    ∃ seed : UnitReferenceSeed (E := E) f, ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := 𝓘(ℝ,E)) bank ∧
    ∃ w ∈ W, ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
      NativeRewrittenSeed D 35 Nmin f₀ t b old bank w ∧
      NativeBasicSeed D (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) b ∧
      ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
        NativeMainlineMixedFiber D seed Nmin f₀ t b g old bank w region lo hi C := by
  intro b
  have hcoef : nativeCoefficientThreshold 35 ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hseed : 11 ≤ n := by
    dsimp only [nativeCoefficientThreshold] at hcoef
    omega
  obtain ⟨seed⟩ := exists_unitReferenceSeed hseed hd f hfRef hinj
  obtain ⟨C,hC,dist,old,ho,bank,hbank,lib,w,hw',t,rewritten,basic,hit⟩ :=
    NativeInventory.elect_mainline D hn hd g f₀ hf Nmin lo hi hl W hW hw
  refine ⟨seed,C,hC,dist,old,ho,bank,hbank,lib,w,hw',t,rewritten,basic,?_⟩
  intro region hreg
  exact NativeMainlineFiber.mixed_kernel D seed Nmin f₀ hf t b g old bank w region lo hi C (hit region hreg)

/-- A smooth reference immersion and the absolute mainline threshold supply
one normal seed and one inventory with the prescribed atlas supports. Every
positive-measure code region uses the resulting raw tuple and its mixed fiber. -/
theorem exists_native_mainline_mixed_kernel (f : M → ReferenceAmbient n)
    (hfRef : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : nativeBasicRankThreshold ≤ n) (hd : Module.finrank ℝ E = n)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0 < lo) :
    ∃ seed : UnitReferenceSeed (E := E) f, ∃ hpos : 0 < n, ∃ D : NativeInventory 𝓘(ℝ,E) M n hpos,
      (∀ c, tsupport (D.atlas.bump c : M → ℝ) ⊆ U c) ∧
      let b := (Module.finBasis ℝ E).reindex (finCongr hd)
      let f₀ : D.Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := 𝓘(ℝ,E)) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
        NativeRewrittenSeed D 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed D (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
          NativeMainlineMixedFiber D seed Nmin f₀ t b g old bank w region lo hi C := by
  have hcoef : nativeCoefficientThreshold 35 ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hseed : 11 ≤ n := by
    dsimp only [nativeCoefficientThreshold] at hcoef
    omega
  obtain ⟨seed⟩ := exists_unitReferenceSeed hseed hd f hfRef hinj
  obtain ⟨hpos,D,hsupp,C,hC,dist,old,ho,bank,hbank,lib,w,t,rewritten,basic,hit⟩ :=
    exists_native_mainline (I := 𝓘(ℝ,E)) hn hd g U hU Nmin lo hi hl
  let b := (Module.finBasis ℝ E).reindex (finCongr hd)
  let f₀ : D.Inputs → M → ℝ := fun _ _ => 0
  refine ⟨seed,hpos,D,hsupp,C,hC,dist,old,ho,bank,hbank,lib,w,t,rewritten,basic,?_⟩
  intro region hreg
  exact NativeMainlineFiber.mixed_kernel D seed Nmin f₀ (fun _ => contMDiff_const) t b g old bank w
    region lo hi C (hit region hreg)

#print axioms NativeExactHeldWindow.mixed_angular_frame
#print axioms NativeBasicRankWindow.mixed_angular_kernel_frame
#print axioms NativeMainlineWindow.choose_mixed_kernel
#print axioms NativeMainlineWindow.choose_mixed_kernel_complex
#print axioms NativeMainlineWindow.choose_reference_mixed_kernel
#print axioms NativeInventory.elect_mixed_angular
#print axioms NativeMainlineMixedFiber.mainline
#print axioms NativeMainlineMixedFiber.complex_directions
#print axioms NativeMainlineFiber.mixed_kernel
#print axioms NativeInventory.elect_mainline_mixed_kernel
#print axioms exists_native_mainline_mixed_kernel

section ParameterWindow

/-- The elected candidate's angular parameter tests, returns and mainline
kernel comparison hold at one positive coupling of the fixed reference seed. -/
theorem NativeFourierCandidate.choose_parameter_mixed_kernel (f : M → ReferenceAmbient n)
    (seed : UnitReferenceSeed (E := E) f) {pos : 0<n} (D : NativeInventory 𝓘(ℝ,E) M n pos)
    (Cdrop : ℕ) {Nmin : Fin 2 → ℕ} (f₀ : D.Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,E) ∞ E (TangentSpace 𝓘(ℝ,E) : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (hd : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (d i))
    (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (cand : NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m)
    (full : NativeMainlineWindow D (affineGlobalField D.atlas f₀ (D.jetCoordinates t))
      z m ρ sf θ d ds b g lo hi δ C code) (upper : ℝ) (hu : 0 < upper) :
    let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
    ∃ ε ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
      NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε κ ∧
      (∀ mark : PaidMark n M lo hi,
        NativeExactHeldAt D raw z m ρ θ d ds b g δ C code ε mark ∧
        NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
        NativeStress.OriginalComplexDirections D b mark.1
          (NativeStress.nativeOriginalHeldOperator D raw z m ρ θ d ds δ C code ε mark)) ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      let foot : PaidMark n M lo hi → M := Prod.fst
      letI : RiemannianBundle (NativeStress.core (I := 𝓘(ℝ,E)) b foot continuous_fst).Fiber :=
        ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
      let σ := NativeStress.reading (I := 𝓘(ℝ,E)) b foot continuous_fst
      let axis := fundedTorusAxis n
      let recv := fundedReceiver D.name
      let detector := restoredMasterCode z D.name recv (rowCode code)
      let G := characterPhysicalFields (Iso := Fin D.ordinaryCount) (z.integerRead axis) (fun j => raw (.inl j))
      let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
        (paidSiteColor (n := n))
      let base (x : M) (i : Fin (D.beforePulse+1)) := restoredScalarList pos axis z m D.name ρ θ raw i x
      let ren := D.name.trans expandName
      let tag (s : RetainedSite n (D.beforePulse+1)) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
      let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
      let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
      CoupledQuint.Returns (I := 𝓘(ℝ,E)) pos D.name (layout m) G θ upperSiteLabel (paidSiteColor (n := n)) d ε
        (solvedScalarFamily A ds base ε) ∧
      ParameterAngularTests seed z.oldRows
        (coupledPhysicalHeld (n := n) foot σ A ds d base recv (paidPulse (Fin.last D.beforePulse)) δ C detector harm)
        (physicalOptionalReading (n := n) foot σ (fun l => G (.inl (.inl l))))
        (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2)) ε := by
  intro raw
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := 𝓘(ℝ,E)) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  obtain ⟨a,ha,returns,tests⟩ := NativeFourierCandidate.normal_parameter_window f seed D Cdrop f₀ t b g
    ρ sf θ sw d ds lo hi C code z m cand δ
  obtain ⟨hn,_⟩ := cand.2.2.2.2.2
  have hraw : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (raw i) :=
    fun i => (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i)
  obtain ⟨ε,hε,κ,hκ,geometry,marks,mixed,kernel⟩ := NativeMainlineWindow.choose_mixed_kernel_complex
    D raw z sf ds b m ρ θ d g lo hi δ C code seed (by omega : 4 ≤ n) hraw hd full (min upper a) (lt_min hu ha)
  have he : ε ∈ Ioc 0 a := ⟨hε.1,hε.2.le.trans (min_le_right _ _)⟩
  refine ⟨ε,⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,κ,hκ,geometry,marks,mixed,kernel,?_⟩
  exact ⟨returns ε he,tests ε (by rw [abs_of_pos he.1]; exact he.2)⟩

#print axioms NativeFourierCandidate.choose_parameter_mixed_kernel

end ParameterWindow

end CriticalEmbedding.Coefficients.FlagStarRows
