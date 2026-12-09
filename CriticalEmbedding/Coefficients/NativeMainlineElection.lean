import CriticalEmbedding.Coefficients.OriginalBasicStressRank
import CriticalEmbedding.Coefficients.NativeOptionalKernelCharts
import CriticalEmbedding.Coefficients.NativeStableHeld
import CriticalEmbedding.Coefficients.PhysicalDonorStrength

/-!
# One coefficient election for the original stress mainline

The raw tuple, integer characters, receiver code, site masks and solved
scalar family are retained throughout. Intersecting positive coupling
intervals adds the original pencil ranks and moving kernel geometry to
the same paid window. No new material election enters this step.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Coefficients

open Bundle Set Function Filter Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.BaselineBlocks Incidence.FundedInventory Incidence.SharpBaseline Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
  Continuation MeasureTheory
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle AtlasParameterInstances

section Paid

variable {Site Color Mark E H M : Type*} [Fintype Site] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [TopologicalSpace Mark] [CompactSpace Mark] {n q : ℕ}
  {V : ℝ × Mark → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

/-- Discarding a conclusion changes none of the selected buffers,
finite-order prices, solving identity or quantitative metric floor. -/
theorem PaidPhysicalWindow.weaken (P Q : ℝ → Prop) (A : MeasuringLayout Site Color (Fin q))
    (sw : Site → M → ℝ) (base : M → Fin q → ℝ)
    (B : (z : ℝ × Mark) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × Mark) → OldLine n → V z →L[ℝ] ℝ) (mask : ℝ × Mark → OldLine n → ℝ)
    (h : PaidPhysicalWindow (I := I) P A sw base B row mask) (imp : ∀ ε, P ε → Q ε) :
    PaidPhysicalWindow (I := I) Q A sw base B row mask := by
  obtain ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcover,hjet,hsolve,hpaid⟩ := h
  exact ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcover,hjet,hsolve,fun ε he => imp ε (hpaid ε he)⟩

/-- Additional bundle conclusions need only hold for positive coupling.
The two-sided smooth inverse and jet window is kept at the same radius. -/
theorem PaidPhysicalWindow.add_positive (P Q : ℝ → Prop) (A : MeasuringLayout Site Color (Fin q))
    (sw : Site → M → ℝ) (base : M → Fin q → ℝ)
    (B : (z : ℝ × Mark) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × Mark) → OldLine n → V z →L[ℝ] ℝ) (mask : ℝ × Mark → OldLine n → ℝ)
    (h : PaidPhysicalWindow (I := I) P A sw base B row mask)
    (extra : ∃ r : ℝ, 0<r ∧ ∀ ε∈Ioc 0 r, Q ε) :
    PaidPhysicalWindow (I := I) (fun ε => P ε ∧ Q ε) A sw base B row mask := by
  obtain ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcover,hjet,hsolve,hpaid⟩ := h
  obtain ⟨r,hr,hnew⟩ := extra
  refine ⟨t,K,min a r,κ,lt_min ha hr,hκ,hK,hsrc,hcover,?_,?_,?_⟩
  · intro k
    obtain ⟨C,hC,hj⟩ := hjet k
    exact ⟨C,hC,fun ε he => hj ε (he.trans (min_le_left _ _))⟩
  · exact fun ε he => hsolve ε (he.trans (min_le_left _ _))
  · intro ε he
    exact ⟨hpaid ε ⟨he.1,he.2.trans (min_le_left _ _)⟩,
      hnew ε ⟨he.1,he.2.trans (min_le_right _ _)⟩⟩

end Paid

namespace FlagStarRows

open RewrittenPrefix
open GlobalEmbedding.Paper.SymmetricSquareNorms

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) :=
  Submodule.closed_of_finiteDimensional _

private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : NormedAddCommGroup (SymmetricSquare E) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

private local instance nativeMainlineElectionCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {pos : 0<n} («D» : NativeInventory I M n pos)

/-- Recover the original exact held map from the stronger common rank
window, without selecting a new positive interval. -/
theorem NativeBasicRankWindow.exact_held {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (h : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code) :
    NativeExactHeldWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code := by
  obtain ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcover,hjet,hsolve,hpaid⟩ := h
  exact ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcover,hjet,hsolve,fun ε he => (hpaid ε he).1.1⟩

/-- Geometry of the same original stress kernel and its same optional
rows, at one coupling and all material, angle and pulse marks. -/
def NativeMainlineGeometry {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (ε κ : ℝ) : Prop :=
  NativeStableHeldAt b metric «D» raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
  NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d metric lo hi δ C code ε κ ∧
    ∀ mark : PaidMark n M lo hi,
      let L := NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark
      Module.finrank ℝ (TangentSpace I mark.1 →L[ℝ] ℝ) = n ∧
      Module.finrank ℝ (NativeStress.originalHeldForms mark.1 L) = 2*n-1 ∧
      NativeStress.OriginalPencilRanks «D» raw b mark.1 L

/-- The complete original paid predicate plus its actual moving kernel
geometry. The two-sided jets, solving identity and original metric
floor remain fields of this single physical window. -/
def NativeMainlineWindow {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) : Prop :=
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric metric b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver «D».name
  let detector := restoredMasterCode z «D».name recv (rowCode code)
  let G := characterPhysicalFields (Iso := Fin «D».ordinaryCount) (z.integerRead axis) (fun j => raw (.inl j))
  let A := CoupledQuint.measuring pos «D».name (upperSiteLabel (p := «D».beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin («D».beforePulse+1)) => restoredScalarList pos axis z m «D».name ρ θ raw i x
  let ren := «D».name.trans expandName
  let tag (s : RetainedSite n («D».beforePulse+1)) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  let B := coupledPhysicalHeld (n := n) foot σ A ds d base recv (paidPulse (Fin.last «D».beforePulse)) δ C detector harm
  ∃ κ : ℝ, 0<κ ∧ PaidPhysicalWindow (I := I)
    (fun ε => (((CoupledQuint.Returns (I := I) pos «D».name (layout m) G θ upperSiteLabel (paidSiteColor (n := n)) d ε
      (solvedScalarFamily A ds base ε) ∧ (∀ mark : PaidMark n M lo hi,
        LinearIndependent ℝ (nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark)) ∧
      HeldStressInertia foot σ B (n/8) ε ∧
      ∀ mark : PaidMark n M lo hi, NativeExactHeldAt «D» raw z m ρ θ d ds b metric δ C code ε mark) ∧
      ∀ mark : PaidMark n M lo hi, PlateauDirections «D».atlas b mark.1
        (nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark)) ∧
      ∀ mark : PaidMark n M lo hi, NativeBasicRankAt «D» raw b mark.1 (nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark)) ∧
      NativeMainlineGeometry «D» raw z m ρ sf θ d ds b metric lo hi δ C code ε κ)
    A ds base B
    (physicalOptionalReading (n := n) foot σ (fun l => G (.inl (.inl l))))
    (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2))

/-- All chart and bundle conclusions are attached to one smaller
positive window of the very same measuring solution. -/
theorem NativeBasicRankWindow.mainline (hn : 100≤n) {Nmin : Fin 2 → ℕ}
    (raw : «D».Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (hsf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sf i)) (hds : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ds i))
    (hd : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d i))
    (paid : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code) :
    NativeMainlineWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code := by
  have exactHeld := NativeBasicRankWindow.exact_held «D» raw z m ρ sf θ d ds b metric lo hi δ C code paid
  obtain ⟨a₁,κ,ha₁,hκ,frames⟩ := NativeExactHeldWindow.optional_frames «D» raw z sf ds b m ρ θ d metric lo hi δ C code
    hn hf hsf hds hd exactHeld
  obtain ⟨a₂,ha₂,stable⟩ := NativeExactHeldWindow.stable (b := b) (g := metric) («D» := «D») (raw := raw)
    (z := z) (m := m) (ρ := ρ) (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) sf hf hd exactHeld
  have preserved := paid
  obtain ⟨_,_,a₀,_,ha₀,_,_,_,_,_,_,works⟩ := preserved
  have extra : ∃ a : ℝ, 0<a ∧ ∀ ε∈Ioc 0 a,
      NativeMainlineGeometry «D» raw z m ρ sf θ d ds b metric lo hi δ C code ε κ := by
    refine ⟨min a₀ (min a₁ a₂),lt_min ha₀ (lt_min ha₁ ha₂),?_⟩
    intro ε he
    have basic := works ε ⟨he.1,he.2.trans (min_le_left _ _)⟩
    refine ⟨stable ε ⟨he.1,he.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩,
      frames ε ⟨he.1,he.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩,?_⟩
    intro mark
    exact ⟨NativeStress.originalCotangent_finrank b mark.1,
      NativeStress.native_original_pencil_dimension «D» raw z m ρ θ d ds b metric δ C code ε mark (basic.1.1.2.2.2 mark),
      NativeStress.native_original_pencil_ranks «D» raw hf z m ρ θ d ds b δ C code ε mark (basic.2 mark) (basic.1.2 mark)⟩
  unfold NativeMainlineWindow
  refine ⟨κ,hκ,?_⟩
  obtain ⟨t,K,a,σ,ha,hσ,hK,hsrc,hcover,hjet,hsolve,hpaid⟩ := paid
  obtain ⟨r,hr,hnew⟩ := extra
  refine ⟨t,K,min a r,σ,lt_min ha hr,hσ,hK,hsrc,hcover,?_,?_,?_⟩
  · intro k
    obtain ⟨B,hB,hj⟩ := hjet k
    exact ⟨B,hB,fun ε he => hj ε (he.trans (min_le_left _ _))⟩
  · exact fun ε he => hsolve ε (he.trans (min_le_left _ _))
  · intro ε he
    exact ⟨hpaid ε ⟨he.1,he.2.trans (min_le_left _ _)⟩,
      hnew ε ⟨he.1,he.2.trans (min_le_right _ _)⟩⟩

/-- The common window can be consumed directly by all earlier native
rank interfaces; its geometry is additional information. -/
theorem NativeMainlineWindow.basic {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (full : NativeMainlineWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code) :
    NativeBasicRankWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code := by
  obtain ⟨κ,hκ,paid⟩ := full
  obtain ⟨t,K,a,σ,ha,hσ,hK,hsrc,hcover,hjet,hsolve,hpaid⟩ := paid
  exact ⟨t,K,a,σ,ha,hσ,hK,hsrc,hcover,hjet,hsolve,fun ε he => (hpaid ε he).1⟩

/-- Any later positive upper bound may be imposed on the same coupling;
all angle and pulse marks still use the same original stress pencil. -/
theorem NativeMainlineWindow.choose {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (full : NativeMainlineWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code) (upper : ℝ) (hu : 0<upper) :
    ∃ ε∈Ioo 0 upper, ∃ κ : ℝ, 0<κ ∧
      NativeMainlineGeometry «D» raw z m ρ sf θ d ds b metric lo hi δ C code ε κ ∧
      ∀ mark : PaidMark n M lo hi,
        NativeExactHeldAt «D» raw z m ρ θ d ds b metric δ C code ε mark ∧
        NativeBasicRankAt «D» raw b mark.1 (nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark) ∧
        PlateauDirections «D».atlas b mark.1 (nativeCoupledGammaRows «D» raw z m ρ θ d ds δ C code ε mark) := by
  obtain ⟨κ,hκ,paid⟩ := full
  obtain ⟨_,_,a,_,ha,_,_,_,_,_,_,works⟩ := paid
  let ε := min a upper / 2
  have he : 0<ε := half_pos (lt_min ha hu)
  have hlt := half_lt_self (lt_min ha hu)
  have h := works ε ⟨he,hlt.le.trans (min_le_left _ _)⟩
  exact ⟨ε,⟨he,hlt.trans_le (min_le_right _ _)⟩,κ,hκ,h.2,
    fun mark => ⟨h.1.1.1.2.2.2 mark,h.1.2 mark,h.1.1.2 mark⟩⟩

/-- All direction tests concern complex members of the original pencil,
on the same positive coupling interval used for the material geometry. -/
def NativeComplexDirectionWindow {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) : Prop :=
  ∀ upper : ℝ, 0 < upper → ∃ ε ∈ Ioo 0 upper, ∃ κ : ℝ, 0 < κ ∧
    NativeMainlineGeometry «D» raw z m ρ sf θ d ds b metric lo hi δ C code ε κ ∧
    ∀ mark : PaidMark n M lo hi,
      NativeExactHeldAt «D» raw z m ρ θ d ds b metric δ C code ε mark ∧
      NativeStress.OriginalComplexDirections «D» b mark.1
        (NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε mark)

theorem NativeMainlineWindow.complex_directions {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (full : NativeMainlineWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code) :
    NativeComplexDirectionWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code := by
  intro upper hu
  obtain ⟨ε,he,κ,hκ,geom,all⟩ :=
    NativeMainlineWindow.choose «D» raw z m ρ sf θ d ds b metric lo hi δ C code full upper hu
  refine ⟨ε,he,κ,hκ,geom,?_⟩
  intro mark
  obtain ⟨held,_,directions⟩ := all mark
  exact ⟨held,NativeStress.original_complex_direction_bounds «D» b _ _
    (NativeStress.native_original_products «D» raw hf z m ρ θ d ds δ C code ε mark) directions⟩

/-- The strengthening remains inside the same original raw fiber.
The named copies and later code region are preserved verbatim. -/
def NativeMainlineFiber (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := I) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := I) (rewrittenList pos «D».name raw ρ θ base) «D».name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := I) pos «D».name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms «D».name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows I (rewrittenList pos «D».name raw ρ θ base) (fundedReceiver «D».name) (Fin.last «D».beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lo hi C code z m ∧
          NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
          RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held

/-- Keep the preselected old masks, two banks, original receiver code, integer
table and material prefix when imposing all complex radical tests. -/
def NativeComplexDirectionFiber (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := I) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := I) (rewrittenList pos «D».name raw ρ θ base) «D».name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := I) pos «D».name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms «D».name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows I (rewrittenList pos «D».name raw ρ θ base) (fundedReceiver «D».name) (Fin.last «D».beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lo hi C code z m ∧
          NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code ∧
          NativeComplexDirectionWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw
          plateauInitialBound pos «D».name «D».reserve «D».atlas b held ∧
          RestoredPrefixPass 35 pos «D».name «D».reserve «D».atlas b held

theorem NativeMainlineFiber.complex_directions (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (full : NativeMainlineFiber «D» Nmin f₀ t b g old bank w region lo hi C) :
    NativeComplexDirectionFiber «D» Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := full
  unfold NativeComplexDirectionFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,cand,paid,initial,prefixPass⟩ := choose δ hδ J hJ hbase
  have hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) :=
    fun i => (hf i).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) i)
  exact ⟨z,m,hm,cand,paid,NativeMainlineWindow.complex_directions «D» raw hr z m ρ sf θ d ds b
    g lo hi δ C code paid,initial,prefixPass⟩

theorem NativeBasicRankFiber.mainline (hn : 100≤n) (Nmin : Fin 2 → ℕ) (f₀ : «D».Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (full : NativeBasicRankFiber «D» Nmin f₀ t b g old bank w region lo hi C) :
    NativeMainlineFiber «D» Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := full
  unfold NativeMainlineFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,cand,paid,initial,prefixPass⟩ := choose δ hδ J hJ hbase
  exact ⟨z,m,hm,cand,NativeBasicRankWindow.mainline «D» hn raw
    (fun i => (hf i).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) i))
    z m ρ sf θ d ds b g lo hi δ C code prog.switch_smooth sites.layout.selector_smooth
      sites.layout.donor_smooth paid,initial,prefixPass⟩

/-- The dimension threshold is fixed before the inventory, manifold,
metric and raw offset. All subsequent witnesses come from one election. -/
theorem NativeInventory.elect_mainline (hn : nativeBasicRankThreshold ≤ n)
    (hd : Module.finrank ℝ E = n) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f₀ : «D».Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (Nmin : Fin 2 → ℕ)
    (lo hi : ℝ) (hl : 0<lo)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W)
    (hw : W.Nonempty) :
    let b := (Module.finBasis ℝ E).reindex (finCongr hd)
    ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
    ∃ w ∈ W, ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
      NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
      NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
      ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0 < volume region →
        NativeMainlineFiber «D» Nmin f₀ t b g old bank w region lo hi C := by
  intro b
  obtain ⟨C,hC,dist,old,ho,bank,hbank,lib,w,hw',t,seed,basic,full⟩ :=
    «D».elect_basic_rank_directions hn hd g f₀ hf Nmin lo hi hl W hW hw
  have h100 : 100≤n := by
    have h : nativeCoefficientThreshold 35 ≤ n :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    dsimp only [nativeCoefficientThreshold] at h
    omega
  exact ⟨C,hC,dist,old,ho,bank,hbank,lib,w,hw',t,seed,basic,fun region hreg =>
    NativeBasicRankFiber.mainline «D» h100 Nmin f₀ hf t b g old bank w region lo hi C (full region hreg)⟩

/-- A coefficient family exists without supplying a combinatorial
inventory, raw seed or cutoff library. The absolute natural threshold
is independent of all those data. The zero offset is followed by the
same original affine material election used in the general theorem. -/
theorem exists_native_mainline (hn : nativeBasicRankThreshold ≤ n)
    (hd : Module.finrank ℝ E = n) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo) :
    ∃ hpos : 0<n, ∃ «D» : NativeInventory I M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ U c) ∧
      let b := (Module.finBasis ℝ E).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          NativeMainlineFiber «D» Nmin f₀ t b g old bank w region lo hi C := by
  have hnat : nativeCoefficientThreshold 35 ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hpos : 0<n := by dsimp only [nativeCoefficientThreshold] at hnat; omega
  obtain ⟨«D»,hD⟩ := exists_native_inventory (I := I) (M := M) hpos 35 hnat U hU
  let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
  have hf₀ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i) := fun _ => contMDiff_const
  obtain ⟨C,hC,dist,old,ho,bank,hbank,lib,w,_,t,seed,basic,full⟩ :=
    «D».elect_mainline hn hd g f₀ hf₀ Nmin lo hi hl univ isOpen_univ ⟨0,mem_univ _⟩
  exact ⟨hpos,«D»,hD,C,hC,dist,old,ho,bank,hbank,lib,w,t,seed,basic,full⟩

/-- The second entry makes the two-direction error strictly less than
one percent of the material dimension. Neither entry depends on a manifold. -/
def nativeComplexDirectionThreshold : ℕ :=
  max nativeBasicRankThreshold ((2*(100*13603)+1)^2)

private theorem sqrt_direction_fee_lt (a n : ℕ) (hn : (2*a+1)^2 ≤ n) :
    a*(Nat.sqrt n+1) < n := by
  let r := Nat.sqrt n
  have hr : 2*a+1 ≤ r := Nat.le_sqrt'.mpr hn
  have hrpos : 0 < r := by omega
  have hrsq : r^2 ≤ n := Nat.le_sqrt'.mp (le_refl (Nat.sqrt n))
  calc
    a*(r+1) ≤ a*(r+r) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*a)*r := by ring
    _ < r*r := Nat.mul_lt_mul_of_pos_right (by omega) hrpos
    _ = r^2 := by ring
    _ ≤ n := hrsq

theorem nativeComplexDirectionThreshold_fee (hn : nativeComplexDirectionThreshold ≤ n) :
    100*(13603*(Nat.sqrt n+1)) < n := by
  rw [← Nat.mul_assoc]
  exact sqrt_direction_fee_lt _ _ ((le_max_right _ _).trans hn)

/-- Strict absolute dimension slack and the original complex direction
bounds hold for one chosen affine raw field and every positive-volume
code region. Its later integer choices and positive couplings are those
of the original mainline window. -/
theorem exists_native_complex_directions (hn : nativeComplexDirectionThreshold ≤ n)
    (hd : Module.finrank ℝ E = n) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (U : M → Set M) (hU : ∀ x, U x ∈ 𝓝 x) (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo) :
    100*(13603*(Nat.sqrt n+1)) < n ∧ ∃ hpos : 0<n, ∃ «D» : NativeInventory I M n hpos,
      (∀ c, tsupport («D».atlas.bump c : M → ℝ) ⊆ U c) ∧
      let b := (Module.finBasis ℝ E).reindex (finCongr hd)
      let f₀ : «D».Inputs → M → ℝ := fun _ _ => 0
      ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
        (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
      ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
      ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
      ∃ w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n),
      ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ,
        NativeRewrittenSeed «D» 35 Nmin f₀ t b old bank w ∧
        NativeBasicSeed «D» (affineGlobalField «D».atlas f₀ («D».jetCoordinates t)) b ∧
        ∀ region : Set (Fin ((«D».beforePulse+1)*colors n) → ℝ), 0<volume region →
          NativeComplexDirectionFiber «D» Nmin f₀ t b g old bank w region lo hi C := by
  have dim : nativeBasicRankThreshold ≤ n := (le_max_left _ _).trans hn
  obtain ⟨hpos,«D»,cover,C,hC,support,old,ho,bank,hb,lib,w,t,seed,basic,regions⟩ :=
    exists_native_mainline dim hd g U hU Nmin lo hi hl
  refine ⟨nativeComplexDirectionThreshold_fee hn,hpos,«D»,cover,C,hC,support,old,ho,bank,hb,lib,
    w,t,seed,basic,?_⟩
  intro region hr
  exact NativeMainlineFiber.complex_directions «D» Nmin (fun _ _ => 0) (fun _ => contMDiff_const)
    t ((Module.finBasis ℝ E).reindex (finCongr hd)) g old bank w region lo hi C (regions region hr)

#print axioms NativeBasicRankWindow.mainline
#print axioms NativeMainlineWindow.choose
#print axioms NativeInventory.elect_mainline
#print axioms exists_native_mainline

end FlagStarRows

end CriticalEmbedding.Coefficients

