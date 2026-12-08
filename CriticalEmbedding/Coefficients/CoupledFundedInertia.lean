import CriticalEmbedding.Coefficients.FundedInertiaReservation
import CriticalEmbedding.Coefficients.NativeFullRankElection
import CriticalEmbedding.Coefficients.NativeStressKernel

/-!
# Real inertia of the coupled integer held kernel

A paid quintuple is assigned only to its own five measuring slots. Every
ordinary solution component therefore equals its uncoupled potential as
a function on the entire manifold. At a mark the coded harmonic term can
still hit some of those ordinary slots. Remove the image of the active
target sites, whose cardinality is bounded by the actual color count.
The positive pulse then cancels on each of the remaining ordinary rows.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Filter Manifold MeasureTheory QuadraticMap Incidence Incidence.OldRows
  Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks
  Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister
  Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n q : ℕ} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

section Coupled

variable {Site Color Mark I₀ : Type*} [Fintype I₀] [Fintype Site]
  [TopologicalSpace Mark] [CompactSpace Mark] {k m : ℕ}
  {V : ℝ × Mark → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

/-- The inertia condition refers to each nonzero element of the actual
coupled kernel at the same pulse, mark, and coupling size. -/
def HeldStressInertia (foot : Mark → M)
    (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ))
    (B : (z : ℝ × Mark) → V z →L[ℝ] (Fin q → ℝ)) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ mark : Mark, ∀ v : V (ε,mark), v ≠ 0 → B (ε,mark) v = 0 →
    k ≤ sigPos (σ (ε,mark) v) ∧ k ≤ sigNeg (σ (ε,mark) v)

/-- The off-target identity holds at the actual coupling parameter.
The spatial first of an ordinary solved component agrees globally with
the derivative of its original scalar. -/
theorem coupled_ordinary_inertia (pos : 0<n) (name : Fin q ≃ FullPositions n pos I₀)
    (foot : Mark → M) (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ))
    (hinj : ∀ z, Injective (σ z)) (A : MeasuringLayout Site Color (Fin q))
    (hun : ∀ i, A.slot (ordinarySlot name i) = none) (ds d : Site → M → ℝ)
    (base : M → Fin q → ℝ) (recv : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ)
    (δ : ℝ) (C : Matrix (Fin k) (Fin m) ℝ) (det : Fin q → Fin m → ℝ)
    (harm : (z : ℝ × Mark) → Fin 2 → Fin k → V z →L[ℝ] ℝ)
    (limit : ℕ) (hsites : ∀ x, (activeSiteNames d x).card ≤ limit)
    (hord : ordinaryInertia (I := I) pos name (fun i x => base x (ordinarySlot name i)) (n/8) limit)
    (ε : ℝ) (hsolve : ∀ x, couplingOperator (A.operator ds) (ε,x) (solvedScalarFamily A ds base ε x) = base x)
    (hdiag : ∀ mark i, diag (ε,mark) i ≠ 0) :
    HeldStressInertia foot σ (coupledPhysicalHeld (n := n) foot σ A ds d base recv diag δ C det harm) (n/8) ε := by
  intro mark v hv hker
  let x := foot mark
  let D := (activeSiteNames d x).image A.target
  have hcard : D.card ≤ limit := Finset.card_image_le.trans (hsites x)
  have hQ : σ (ε,mark) v ≠ 0 := by
    intro hz
    exact hv (hinj _ (hz.trans (map_zero _).symm))
  apply hord D hcard x _ hQ
  intro i hi
  let j := ordinarySlot name i
  have hf : (fun y => solvedScalarFamily A ds base ε y j) = fun y => base y j := by
    funext y
    exact A.solved_unassigned_row ds (base y) _ ε y (hsolve y) j (hun i)
  have ha := siteAmplitude_eq_zero_off_targets A.target d x j hi
  have heq := congrFun hker j
  change diag (ε,mark) j * σ (ε,mark) v (mvfderiv I (fun y => solvedScalarFamily A ds base ε y j) x) +
    (δ*siteAmplitude A.target d j x)*_ = 0 at heq
  rw [hf,ha,mul_zero,zero_mul,add_zero] at heq
  exact (mul_eq_zero.mp heq).resolve_left (hdiag _ _)

/-- Keep the existing paid interval and all its norm, Fourier, and mask
bounds while strengthening its positive-coupling conclusion. -/
theorem PaidPhysicalWindow.add_of_solve (paid extra : ℝ → Prop) (A : MeasuringLayout Site Color (Fin q))
    (ds : Site → M → ℝ) (base : M → Fin q → ℝ)
    (B : (z : ℝ × Mark) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × Mark) → RetainedOldLineName n → V z →L[ℝ] ℝ)
    (mask : ℝ × Mark → RetainedOldLineName n → ℝ)
    (hw : PaidPhysicalWindow (I := I) paid A ds base B row mask)
    (h : ∀ ε, 0<ε → (∀ x, couplingOperator (A.operator ds) (ε,x) (solvedScalarFamily A ds base ε x) = base x) →
      extra ε) : PaidPhysicalWindow (I := I) (fun ε => paid ε ∧ extra ε) A ds base B row mask := by
  obtain ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcover,hjet,hworks,hpaid⟩ := hw
  refine ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcover,hjet,hworks,?_⟩
  intro ε hε
  exact ⟨hpaid ε hε,h ε hε.1 (hworks ε (by rw [abs_of_pos hε.1]; exact hε.2)).2.1⟩

end Coupled

section Paid

variable {I₀ R U Flag : Type*} [Fintype I₀] [Fintype R] [Fintype U] [Fintype Flag]

/-- The paid positive window in the prescribed original metric is
strengthened by the lower positive and negative indices on its own held
kernel. All operator parameters are shared by the two conclusions. -/
def NativePaidInertiaWindow {pos : 0<n} (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin) (m : MasterChoices n)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n q → M → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (pulse : Fin q) (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (detector : Fin q → Fin (colors n) → ℝ) : Prop :=
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  let G := characterPhysicalFields (Iso := I₀) (z.integerRead axis) (fun j => raw (.inl j))
  let A := CoupledQuint.measuring pos name (upperSiteLabel (p := q) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
  let base (x : M) (i : Fin q) := restoredScalarList pos axis z m name ρ θ raw i x
  let ren := name.trans expandName
  let tag (s : RetainedSite n q) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  let B := coupledPhysicalHeld (n := n) foot σ A ds d base (fundedReceiver name) (paidPulse pulse) δ C detector harm
  PaidPhysicalWindow (I := I) (fun ε =>
    CoupledQuint.Returns (I := I) pos name (layout m) G θ upperSiteLabel (paidSiteColor (n := n)) d ε
      (solvedScalarFamily A ds base ε) ∧ HeldStressInertia foot σ B (n/8) ε) A ds base B
    (physicalOptionalReading (n := n) foot σ (fun l => G (.inl (.inl l))))
    (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2))

/-- On the given installed cutoffs and the original restored integer
data, adjoin both sign bounds without shrinking the previously paid interval. -/
theorem NativePaidWindow.withInertia (pos : 0<n) (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin) (m : MasterChoices n)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n q → M → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (pulse : Fin q) (lo hi δ : ℝ) (hlo : 0<lo) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (detector : Fin q → Fin (colors n) → ℝ)
    (sites : ∀ x, (activeSiteNames d x).card ≤ siteColorBound (oldDegree n))
    (hord : ordinaryInertia (I := I) pos name (fun i => raw (.inl (ordinaryRawInput i))) (n/8) (35*(Nat.sqrt n+1)))
    (hw : NativePaidWindow axis z m raw name ρ sf θ d ds b g pulse lo hi δ C detector) :
    NativePaidInertiaWindow axis z m raw name ρ sf θ d ds b g pulse lo hi δ C detector := by
  letI : CompactSpace Real.Angle := by
    letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
    change CompactSpace (AddCircle (2*Real.pi))
    infer_instance
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  let A := CoupledQuint.measuring pos name (upperSiteLabel (p := q) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
  let base (x : M) (i : Fin q) := restoredScalarList pos axis z m name ρ θ raw i x
  let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  have hu (i : I₀) : A.slot (ordinarySlot name i) = none := by
    change (CoupledQuint.measuring pos name _ _).slot (ordinarySlot name i) = none
    simp [CoupledQuint.measuring,ordinarySlot,ordinaryName]
  have hid : (fun i x => base x (ordinarySlot name i)) = fun i => raw (.inl (ordinaryRawInput i)) := by
    funext i
    exact restored_ordinary pos axis z m name ρ θ raw i
  have hc : siteColorBound (oldDegree n) ≤ 35*(Nat.sqrt n+1) := by
    have h := order_le_sqrt pos
    unfold siteColorBound oldDegree
    omega
  let G := characterPhysicalFields (Iso := I₀) (z.integerRead axis) (fun j => raw (.inl j))
  let returns (ε : ℝ) := CoupledQuint.Returns (I := I) pos name (layout m) G θ upperSiteLabel
    (paidSiteColor (n := n)) d ε (solvedScalarFamily A ds base ε)
  let B := coupledPhysicalHeld (I := I) (n := n) (V := (NativeStress.core (I := I) b foot continuous_fst).Fiber)
    foot σ A ds d base (fundedReceiver name) (paidPulse pulse) δ C detector harm
  unfold NativePaidWindow at hw
  unfold NativePaidInertiaWindow
  refine PaidPhysicalWindow.add_of_solve (I := I) (V := (NativeStress.core (I := I) b foot continuous_fst).Fiber)
    returns (fun ε => HeldStressInertia foot σ B (n/8) ε) A ds base B _ _ hw ?_
  intro ε _ hsolve
  exact coupled_ordinary_inertia (I := I) (V := (NativeStress.core (I := I) b foot continuous_fst).Fiber)
    pos name foot σ (NativeStress.reading_injective b foot continuous_fst) A hu ds d base
    (fundedReceiver name) (paidPulse pulse) δ C detector harm (35*(Nat.sqrt n+1))
    (fun x => (sites x).trans hc) (by rwa [hid]) ε hsolve
    (fun mark i => (pulseDiagonal_pos pulse (hlo.trans_le mark.2.2.property.1) i).ne')

end Paid

section Election

variable {pos : 0<n} (D : NativeInventory I M n pos)

/-- After choosing the material parameter, one donor code and the very same
integer pair carry the full-rank master rows, the terminal Fourier bounds,
and both real indices on the positive paid held kernel. -/
def NativeFullInertiaFiber (Cdrop : ℕ) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := I) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := I) (rewrittenList pos D.name raw ρ θ base) D.name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := I) pos D.name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms D.name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows I (rewrittenList pos D.name raw ρ θ base) (fundedReceiver D.name) (Fin.last D.beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m ∧
          (∀ mark : PaidMark n M lo hi, LinearIndependent ℝ (nativeGammaRows D raw z m ρ θ d δ C code mark)) ∧
          NativePaidInertiaWindow (fundedTorusAxis n) z m raw D.name ρ sf θ d ds b g (Fin.last D.beforePulse)
            lo hi δ C (restoredMasterCode z D.name (fundedReceiver D.name) (rowCode code))

theorem NativeFullRankFiber.addInertia
    (Cdrop : ℕ) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (hl : 0<lo)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (hord : ordinaryInertia (I := I) pos D.name
      (fun i => affineGlobalField D.atlas f₀ (D.jetCoordinates t) (.inl (ordinaryRawInput i))) (n/8) (35*(Nat.sqrt n+1)))
    (full : NativeFullRankFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C) :
    NativeFullInertiaFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := full
  have hsite (x : M) : (activeSiteNames d x).card ≤ siteColorBound (oldDegree n) := by
    simpa only [Fintype.card_fin] using colored_site_tsupport_card_le K d upperSiteColor sites.separate
      (fun j => (sites.layout.donor_incidence j).mpr) x
  unfold NativeFullInertiaFiber
  intro raw' base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,terminal,rank⟩ := choose δ hδ J hJ hbase
  refine ⟨z,m,hm,terminal,rank,?_⟩
  exact NativePaidWindow.withInertia pos (fundedTorusAxis n) z m raw D.name ρ sf θ d ds b g
    (Fin.last D.beforePulse) lo hi δ hl C (restoredMasterCode z D.name (fundedReceiver D.name) (rowCode code))
    hsite hord (terminal.2.2.2.2.1 δ)

/-- The absolute dimension threshold is chosen before the manifold, atlas,
base fields, codings and material neighborhoods. The actual raw region of
inertia is passed to the same full-rank election as all other tests. -/
theorem NativeInventory.elect_full_rank_inertia (Cdrop : ℕ)
    (hn : max (nativeCoefficientThreshold Cdrop) (fundedInertiaThreshold 35) ≤ n)
    (hd : Module.finrank ℝ E = n) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (Nmin : Fin 2 → ℕ)
    (lo hi : ℝ) (hl : 0<lo)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W)
    (hw : W.Nonempty) :
    let b := (Module.finBasis ℝ E).reindex (finCongr hd)
    ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
    ∃ w ∈ W, ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
      ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
        NativeFullInertiaFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  intro b
  let ord : Fin D.ordinaryCount ↪ D.Inputs := ordinaryRawInput.trans Function.Embedding.inl
  obtain ⟨O,hO,⟨v,hv⟩,hin⟩ := funded_affine_inertia_open pos ((le_max_right _ _).trans hn) D.heldCount
    D.name ord D.atlas b hd f₀ hf
  let P := D.jetCoordinates ⁻¹' O
  have hP : 0 < volume P :=
    (hO.preimage D.jetCoordinates.continuous).measure_pos volume ⟨D.jetCoordinates.symm v,by simpa using hv⟩
  obtain ⟨C,hC,h13,old,ho,bank,hb,lib,w,hW',t,ht,full⟩ :=
    D.elect_full_rank Cdrop ((le_max_left _ _).trans hn) hd g f₀ hf Nmin lo hi hl W hW hw P hP
  refine ⟨C,hC,h13,old,ho,bank,hb,lib,w,hW',t,?_⟩
  intro region hr
  exact NativeFullRankFiber.addInertia D Cdrop Nmin f₀ t b g old bank w region lo hi hl C
    (hin (D.jetCoordinates t) ht) (full region hr)

end Election

section OriginalKernel

open GlobalEmbedding.Paper CriticalEmbedding.Phase1 GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped TensorProduct Bundle

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNormed : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {Mark Site Color : Type*} [TopologicalSpace Mark] [CompactSpace Mark] [Fintype Site] {k m : ℕ}

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)

private local instance oldNormed (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))

private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))

variable (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (b : Module.Basis (Fin n) ℝ E) (foot : Mark → M) (hfoot : Continuous foot)

private abbrev signBundle : RiemannianBundle (NativeStress.core (I := I) b foot hfoot).Fiber :=
  ⟨(NativeStress.continuousMetric g b foot hfoot).toRiemannianMetric⟩

/-- The same two indices on the original prescribed stress tensor, for
each nonzero element of the original held kernel. The fiber equivalence
takes the inverse image before evaluating the coupled equations. -/
theorem originalHeld_signature
    (A : MeasuringLayout Site Color (Fin q)) (ds d : Site → M → ℝ) (base : M → Fin q → ℝ)
    (recv : Fin q → Fin 2) (diag : ℝ × Mark → Fin q → ℝ) (δ : ℝ)
    (C : Matrix (Fin k) (Fin m) ℝ) (det : Fin q → Fin m → ℝ)
    (H : (z : ℝ × Mark) → Fin 2 → Fin k → Old (foot z.2) →L[ℝ] ℝ) (ε : ℝ)
    (h :
      letI : RiemannianBundle (NativeStress.core (I := I) b foot hfoot).Fiber := signBundle g b foot hfoot
      HeldStressInertia (I := I) (V := (NativeStress.core (I := I) b foot hfoot).Fiber)
        foot (NativeStress.reading (I := I) b foot hfoot)
        (coupledPhysicalHeld (I := I) (n := n) (V := (NativeStress.core (I := I) b foot hfoot).Fiber)
          foot (NativeStress.reading (I := I) b foot hfoot) A ds d base recv diag δ C det
          (NativeStress.pullbackHarmonics b foot hfoot H)) (n/8) ε) :
    ∀ mark : Mark, ∀ v : Old (foot mark), v ≠ 0 →
      NativeStress.originalHeld foot A ds d base recv diag δ C det H (ε,mark) v = 0 →
      n/8 ≤ sigPos (Stress.referenceNormalSprayStressQuadratic I M (foot mark) v) ∧
      n/8 ≤ sigNeg (Stress.referenceNormalSprayStressQuadratic I M (foot mark) v) := by
  letI : RiemannianBundle (NativeStress.core (I := I) b foot hfoot).Fiber := signBundle g b foot hfoot
  intro mark v hv hker
  let e := NativeStress.fiberEquiv (I := I) b foot hfoot (ε,mark)
  have he : e.symm v ≠ 0 := fun eq => hv (e.symm.injective (eq.trans (map_zero e.symm).symm))
  have hh := NativeStress.nativeHeld_eq_original g b foot hfoot A ds d base recv diag δ C det H (ε,mark)
  have hk : coupledPhysicalHeld (I := I) (n := n) (V := (NativeStress.core (I := I) b foot hfoot).Fiber) foot (NativeStress.reading (I := I) b foot hfoot) A ds d base recv diag
      δ C det (NativeStress.pullbackHarmonics b foot hfoot H) (ε,mark) (e.symm v) = 0 := by
    calc
      _ = NativeStress.originalHeld foot A ds d base recv diag δ C det H (ε,mark) (e (e.symm v)) :=
        DFunLike.congr_fun hh (e.symm v)
      _ = 0 := by rw [e.apply_symm_apply]; exact hker
  have hsign := h mark (e.symm v) he hk
  change n/8 ≤ sigPos (Stress.referenceNormalSprayStressQuadratic I M (foot mark) (e (e.symm v))) ∧
    n/8 ≤ sigNeg (Stress.referenceNormalSprayStressQuadratic I M (foot mark) (e (e.symm v))) at hsign
  rwa [e.apply_symm_apply] at hsign

end OriginalKernel

#print axioms originalHeld_signature
#print axioms coupled_ordinary_inertia
#print axioms NativePaidWindow.withInertia
#print axioms NativeFullRankFiber.addInertia
#print axioms NativeInventory.elect_full_rank_inertia

end CriticalEmbedding.Coefficients.FlagStarRows
