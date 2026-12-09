import CriticalEmbedding.Coefficients.NativeMainlineElection
import CriticalEmbedding.Coefficients.MovedAngularVariation
import CriticalEmbedding.Coefficients.NativeTerminalWindow

/-! Terminal Fourier installation and angular transversality on the
original mainline integer, coupling, normal spray and paid kernel frame. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace BigOperators Classical AtlasParameterInstances

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)

private local instance nativeTerminalElectionCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

def MixedFrameAtParameter (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (a : NormalCoefficientParameters n)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (x : M) (y : HeldChartMark (CriticalEmbedding.E n) (n/20))
    (R : OldLine n → HeldChartMark (CriticalEmbedding.E n) (n/20) → (Fin (2*n-1) → ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ «ω» : Fin (n/20) → ℝ, «ω»≠0 →
    let θ := fun j => (y.2.1 j : Real.Angle)
    let row := fun j => (R j y).toLinearMap
    let rowDot := fun j => (fderiv ℝ (R j) y (0,«ω»,0)).toLinearMap
    ∀ l dl : normalSpace (I := Iₘ) f x, l≠0 →
      let F := seed.movedReading a x row l (integerEnergyValue A θ)
      let G := seed.movedMixed a x row rowDot l dl A θ «ω»
      Surjective (F.prod G) ∧ Module.finrank ℝ (F.prod G).range = 2*(2*n-1) ∧
        (∀ v : NormalCoefficientParameters n, ∀ w : Fin (2*n-1) → ℝ,
          HasDerivAt (fun s : ℝ => ∑ i, row i w * inner ℝ l.val
            (seed.deformed (a+s•v) i x (integerEnergyValue A θ i))) (F v w) 0) ∧
        ∀ line : ℝ → normalSpace (I := Iₘ) f x, line 0 = l → HasDerivAt line dl 0 →
          ∀ v : NormalCoefficientParameters n, ∀ w : Fin (2*n-1) → ℝ, HasDerivAt (fun s : ℝ => seed.movedReading a x
              (fun i => (R i (kernelFrameAngleLine y «ω» s)).toLinearMap) (line s)
              (integerEnergyValue A (fun j => ((kernelFrameAngleLine y «ω» s).2.1 j : Real.Angle))) v w) (G v w) 0

theorem mixedFrameAtParameter_of_span (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (a : NormalCoefficientParameters n)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (x : M) (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (y : HeldChartMark (CriticalEmbedding.E n) (n/20))
    (R : OldLine n → HeldChartMark (CriticalEmbedding.E n) (n/20) → (Fin (2*n-1) → ℝ) →L[ℝ] ℝ)
    (U : Set (HeldChartMark (CriticalEmbedding.E n) (n/20))) (ho : IsOpen U) (hy : y∈U)
    (hs : ∀ i, ContDiffOn ℝ ∞ (R i) U)
    (span : ∀ «ω» : Fin (n/20) → ℝ, «ω»≠0 → Submodule.span ℝ (range fun i : varyingTorusRows A «ω» => (R i.val y).toLinearMap)=⊤) :
    MixedFrameAtParameter seed a A x y R := by
  have mixed := movedMixedOnFrame_of_span seed A a x y U ho hy R hs rank span
  intro «ω» hnonzero θ row rd l dl hl F G
  obtain ⟨onto,dimension,alongAngle⟩ := mixed «ω» hnonzero l dl hl
  exact ⟨onto,dimension,fun v w => seed.movedReading_hasDerivAt a v x row l (integerEnergyValue A θ) w,
    alongAngle⟩

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

def TerminalMixedWindow (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) : Prop :=
  ∃ e κ : ℝ, 0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
    NativeMainlineGeometry (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n)
      (pos := pos) (Nmin := Nmin) (code := code) D raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧
    (∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r, TerminalFieldsAt D raw z m ρ sf θ d ds lo hi δ C code seed a ε) ∧
    ∀ (c x : M) (hx : x∈(extChartAt Iₘ c).source) (v : Fin (n/20) → ℝ) (p : Icc lo hi),
      let y : HeldChartMark (CriticalEmbedding.E n) (n/20) := (extChartAt Iₘ c x,v,p.val)
      let H := nativeIntegerHeldChart b c D raw z m ρ θ d ds δ C code ε
      ∃ U : Set (HeldChartMark (CriticalEmbedding.E n) (n/20)), IsOpen U ∧ y∈U ∧ U⊆(extChartAt Iₘ c).target ×ˢ univ ∧
        ∃ frame : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n,
          (∀ i, ContDiffOn ℝ ∞ (frame i) U) ∧
          (∀ t∈U, LinearIndependent ℝ (fun i => frame i t) ∧ Submodule.span ℝ (range fun i => frame i t)=(H t).ker) ∧
          ∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r, MixedFrameAtParameter seed a z.oldRows x y
            (frameOptionalRow D raw z sf ds b c frame)

include g in
theorem NativeMainlineWindow.terminal (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ)
    (rank : ∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r, ∀ i x,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (Cdrop : ℕ) (f₀ : D.Inputs → M → ℝ) (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ)
    (sw : Fin 2 → M → ℝ) (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n (D.beforePulse+1) → Set M) (η : ℝ)
    (sites : InstalledRewrittenSites (I := Iₘ) pos D.name (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) base ρ sf θ sw K O d ds η)
    (cand : NativeFourierCandidate (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n)
      (pos := pos) (Nmin := Nmin) (code := code) D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C z m)
    (win : NativeMainlineWindow D (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) z m ρ sf θ d ds b g lo hi δ C code) :
    TerminalMixedWindow D (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) z m ρ sf θ d ds b g lo hi δ C code seed r := by
  let G := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  obtain ⟨κ,hκ,paid⟩ := win
  obtain ⟨_,_,e,_,he,_,_,_,_,_,_,works⟩ := paid
  refine ⟨e,κ,he,hκ,?_⟩
  intro ε hε
  have full := (works ε hε).2
  refine ⟨full,fun a ha => terminalFieldsAt_of_same_candidate D z m ρ sf θ d ds b g lo hi δ C code
    seed Cdrop f₀ t sw base K O η sites cand a (rank a ha) ε,?_⟩
  intro c x hx v p y H
  obtain ⟨U,ho,hy,sub,fr,hs,ker,hrs,_,_,span,_,_⟩ := full.2.1 c x hx v p
  exact ⟨U,ho,hy,sub,fr,hs,ker,fun a ha => mixedFrameAtParameter_of_span seed a z.oldRows x
    (fun i => rank a ha i x) y (frameOptionalRow D G z sf ds b c fr) U ho hy hrs span⟩

include g in
/-- For this elected candidate choose one normal seed, parameter ball, and Gram floor.
Every positive upper bound then admits a coupling at which the terminal fields
and the mixed angular readings use the same paid kernel frames. -/
theorem NativeMainlineWindow.choose_terminal
    (f : M → ReferenceAmbient n) (hf : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (himm : ∀ x, Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (Cdrop : ℕ) (f₀ : D.Inputs → M → ℝ) (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ)
    (sw : Fin 2 → M → ℝ) (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n (D.beforePulse+1) → Set M) (η : ℝ)
    (sites : InstalledRewrittenSites (I := Iₘ) pos D.name (affineGlobalField D.atlas f₀ (D.jetCoordinates t))
      base ρ sf θ sw K O d ds η)
    (cand : NativeFourierCandidate (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n)
      (pos := pos) (Nmin := Nmin) (code := code) D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C z m)
    (win : NativeMainlineWindow D (affineGlobalField D.atlas f₀ (D.jetCoordinates t))
      z m ρ sf θ d ds b g lo hi δ C code) :
    let G : D.Inputs → M → ℝ := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
    ∃ (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r κ : ℝ), 0<r ∧ 0<κ ∧
      (∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r, ∀ i x,
        3 ≤ Module.finrank ℝ (seed.deformed a i x).toLinearMap.range ∧
        (1/2 : ℝ)*(∑ j : Fin 4, ‖accelerationColumn (seed.deformed a i x).toLinearMap j‖^2/(residualFrequency j)^2) = 1) ∧
      ∀ upper : ℝ, 0<upper → ∃ ε∈Ioo 0 upper,
        NativeMainlineGeometry (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n)
          (pos := pos) (Nmin := Nmin) (code := code) D G z m ρ sf θ d ds b g lo hi δ C ε κ ∧
        (∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,
          TerminalFieldsAt D G z m ρ sf θ d ds lo hi δ C code seed a ε) ∧
        ∀ (c x : M) (hx : x∈(extChartAt Iₘ c).source) (v : Fin (n/20) → ℝ) (p : Icc lo hi),
          let y : HeldChartMark (CriticalEmbedding.E n) (n/20) := (extChartAt Iₘ c x,v,p.val)
          let H := nativeIntegerHeldChart b c D G z m ρ θ d ds δ C code ε
          ∃ U : Set (HeldChartMark (CriticalEmbedding.E n) (n/20)), IsOpen U ∧ y∈U ∧
            U⊆(extChartAt Iₘ c).target ×ˢ univ ∧
            ∃ frame : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n,
              (∀ i, ContDiffOn ℝ ∞ (frame i) U) ∧
              (∀ t∈U, LinearIndependent ℝ (fun i => frame i t) ∧ Submodule.span ℝ (range fun i => frame i t)=(H t).ker) ∧
              ∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,
                MixedFrameAtParameter seed a z.oldRows x y (frameOptionalRow D G z sf ds b c frame) := by
  intro G
  obtain ⟨seed,r,hr,rankEnergy,_⟩ := NativeFourierCandidate.exists_normal_parameter_window
    (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    f hf himm D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C z m cand
  obtain ⟨e,κ,he,hκ,works⟩ := NativeMainlineWindow.terminal D z m ρ sf θ d ds b g lo hi δ C code
    seed r (fun a ha i x => (rankEnergy a ha i x).1) Cdrop f₀ t sw base K O η sites cand win
  refine ⟨seed,r,κ,hr,hκ,rankEnergy,?_⟩
  intro upper hupper
  obtain ⟨ε,hε,hmin⟩ := exists_between (lt_min hupper he)
  exact ⟨ε,⟨hε,hmin.trans_le (min_le_left _ _)⟩,works ε ⟨hε,hmin.le.trans (min_le_right _ _)⟩⟩

def NativeTerminalFiber (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := Iₘ) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := Iₘ) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := Iₘ) (rewrittenList pos D.name raw ρ θ base) D.name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := Iₘ) pos D.name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms D.name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows Iₘ (rewrittenList pos D.name raw ρ θ base) (fundedReceiver D.name) (Fin.last D.beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n)
            (pos := pos) (Nmin := Nmin) (code := code) D 35 f₀ t b g ρ sf θ sw d ds lo hi C z m ∧
          NativeMainlineWindow D raw z m ρ sf θ d ds b g lo hi δ C code ∧
          TerminalMixedWindow D raw z m ρ sf θ d ds b g lo hi δ C code seed r ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos D.name D.reserve D.atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos D.name D.reserve D.atlas b held

include g in
theorem NativeMainlineFiber.terminal (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (r : ℝ)
    (rank : ∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r, ∀ i x, 3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ) (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ))
    (full : NativeMainlineFiber D Nmin f₀ t b g old bank w region lo hi C) :
    NativeTerminalFiber D seed r Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := full
  unfold NativeTerminalFiber
  intro G base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,cand,paid,initial,prefixPass⟩ := choose δ hδ J hJ hbase
  exact ⟨z,m,hm,cand,paid,NativeMainlineWindow.terminal D z m ρ sf θ d ds b g lo hi δ C code seed r rank
    35 f₀ t sw base K O η sites cand paid,initial,prefixPass⟩

/-- A normal ball is chosen on the given horizontal immersion before
the raw tuple, cutoff program, receiver code, and later integer are read.
Every terminal conclusion is on that same tuple. -/
theorem exists_native_terminal (hn : nativeBasicRankThreshold≤n)
    (f : M → ReferenceAmbient n) (hf : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiF : ∀ x, Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (U : M → Set M) (hU : ∀ x,U x∈𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo) :
    let hd : Module.finrank ℝ (CriticalEmbedding.E n)=n := by simp [CriticalEmbedding.E]
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ r : ℝ, 0<r ∧
    ∃ hpos : 0<n, ∃ D : NativeInventory Iₘ M n hpos,
      (∀ c, tsupport (D.atlas.bump c : M → ℝ) ⊆ U c) ∧
      let b := (Module.finBasis ℝ (CriticalEmbedding.E n)).reindex (finCongr hd)
      let f₀ : D.Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := Iₘ) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
        NativeRewrittenSeed D 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed D (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0<volume region →
          NativeTerminalFiber D seed r Nmin f₀ t b g old bank w region lo hi C := by
  intro hd
  have hn' : 11≤n := by
    have h : nativeCoefficientThreshold 35≤n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    dsimp only [nativeCoefficientThreshold] at h
    omega
  obtain ⟨seed⟩ := exists_unitReferenceSeed hn' hd f hf hiF
  obtain ⟨r,hr,rank⟩ := seed.rank_neighborhood hf hiF
  obtain ⟨hp,D,cover,C,hC,dist,old,ho,bank,hb,lib,w,t,raw,basic,full⟩ := exists_native_mainline (I := Iₘ) hn hd g U hU Nmin lo hi hl
  refine ⟨seed,r,hr,hp,D,cover,C,hC,dist,old,ho,bank,hb,lib,w,t,raw,basic,?_⟩
  intro region hreg
  exact NativeMainlineFiber.terminal D _ g lo hi C seed r rank Nmin _ t old bank w region (full region hreg)

/-- At the elected terminal candidate, all original marked rank tests hold at
the same coupling as the terminal fields and the mixed kernel frames. The
normal ball and the Gram floor are fixed before the upper bound is specified. -/
theorem NativeTerminalFiber.choose_terminal
    {D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos}
    {seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f} {r : ℝ} {Nmin : Fin 2 → ℕ}
    {f₀ : D.Inputs → M → ℝ} {t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ}
    {b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)}
    {g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
      (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _)}
    {old : Set (OldLine n → M → ℝ)} {bank : Set (Fin 2 → M → ℝ)}
    {w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)}
    {region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)} {lo hi : ℝ}
    {C : Matrix (Fin (count n)) (Fin (colors n)) ℝ}
    (fiber : NativeTerminalFiber D seed r Nmin f₀ t b g old bank w region lo hi C) :
    let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
    let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
    ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
      MaterialFlagProgram (I := Iₘ) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
      NestedBankTubes (intrinsicBankLoss (I := Iₘ) pos raw) (fun _ => univ) θ sw ∧
      rewrittenRowsGood (I := Iₘ) (rewrittenList pos D.name raw ρ θ base) D.name (fun a => tsupport (sw a)) ∧
      ∃ K O d ds η, InstalledRewrittenSites (I := Iₘ) pos D.name raw base ρ sf θ sw K O d ds η ∧
      ClosedCopyPrograms D.name K d ds ∧ ∃ code ∈ region,
        DetectsScalarRows Iₘ (rewrittenList pos D.name raw ρ θ base) (fundedReceiver D.name) (Fin.last D.beforePulse)
          (siteAmplitude upperSiteLabel d) (rowCode code) ∧
        ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base∈J →
          ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
            ((z.normalized (fundedTorusAxis n),z.normalizedShift),m)∈J ∧
            NativeFourierCandidate (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (code := code)
              D 35 f₀ t b g ρ sf θ sw d ds lo hi C z m ∧
            NativeMainlineWindow D raw z m ρ sf θ d ds b g lo hi δ C code ∧
            TerminalMixedWindow D raw z m ρ sf θ d ds b g lo hi δ C code seed r ∧
            let held := restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw
            RewrittenPrefix.plateauInitialBound pos D.name D.reserve D.atlas b held ∧
            RewrittenPrefix.RestoredPrefixPass 35 pos D.name D.reserve D.atlas b held ∧
            ∃ κ : ℝ, 0<κ ∧ ∀ upper : ℝ, 0<upper → ∃ ε∈Ioo 0 upper,
              NativeMainlineGeometry D raw z m ρ sf θ d ds b g lo hi δ C code ε κ ∧
              (∀ mark : PaidMark n M lo hi,
                NativeExactHeldAt D raw z m ρ θ d ds b g δ C code ε mark ∧
                NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
                RewrittenPrefix.PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark)) ∧
              (∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,
                TerminalFieldsAt D raw z m ρ sf θ d ds lo hi δ C code seed a ε) ∧
              ∀ (c x : M) (hx : x∈(extChartAt Iₘ c).source) (v : Fin (n/20) → ℝ) (p : Icc lo hi),
                let y : HeldChartMark (CriticalEmbedding.E n) (n/20) := (extChartAt Iₘ c x,v,p.val)
                let H := nativeIntegerHeldChart b c D raw z m ρ θ d ds δ C code ε
                ∃ U : Set (HeldChartMark (CriticalEmbedding.E n) (n/20)), IsOpen U ∧ y∈U ∧ U⊆(extChartAt Iₘ c).target ×ˢ univ ∧
                  ∃ frame : Fin (2*n-1) → HeldChartMark (CriticalEmbedding.E n) (n/20) → StressCoordinateModel n,
                    (∀ i, ContDiffOn ℝ ∞ (frame i) U) ∧
                    (∀ q∈U, LinearIndependent ℝ (fun i => frame i q) ∧ Submodule.span ℝ (range fun i => frame i q)=(H q).ker) ∧
                    ∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,
                      MixedFrameAtParameter seed a z.oldRows x y (frameOptionalRow D raw z sf ds b c frame) := by
  intro raw base
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,detect,election⟩ := fiber
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,detect,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,cand,paid,terminal,initial,prefixPass⟩ := election δ hδ J hJ hbase
  refine ⟨z,m,hm,cand,paid,terminal,initial,prefixPass,?_⟩
  obtain ⟨e,κ,he,hκ,works⟩ := terminal
  refine ⟨κ,hκ,?_⟩
  intro upper hu
  obtain ⟨ε,hε,_,_,_,marks⟩ := NativeMainlineWindow.choose (I := Iₘ) (M := M) (n := n) (pos := pos)
    (Nmin := Nmin) (code := code) D raw z m ρ sf θ d ds b g lo hi δ C paid (min upper e) (lt_min hu he)
  obtain ⟨geometry,fields,frames⟩ := works ε ⟨hε.1,hε.2.le.trans (min_le_right _ _)⟩
  exact ⟨ε,⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,geometry,marks,fields,frames⟩

#print axioms NativeTerminalFiber.choose_terminal
#print axioms NativeMainlineWindow.terminal
#print axioms NativeMainlineWindow.choose_terminal
#print axioms exists_native_terminal

end CriticalEmbedding.Coefficients.FlagStarRows

