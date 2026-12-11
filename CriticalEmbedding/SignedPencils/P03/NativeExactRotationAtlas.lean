import CriticalEmbedding.SignedPencils.P03.NativeExactRegisteredGroups

/-! # One original rotation for every independent and physical mark -/

noncomputable section

set_option quotPrecheck false
namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open SignedPencilScratch
open Filter CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances MeasureTheory InnerProductSpace


section Actual

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

local notation "Vold" => (stressBundleCore I M).Fiber
private local instance (x : M) : NormedAddCommGroup (Vold x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance (x : M) : NormedSpace ℝ (Vold x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance (x : M) : FiniteDimensional ℝ (Vold x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private local instance (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
private local instance (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _


variable («D» : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)


variable (b : Basis (Fin n) ℝ E) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

local notation "Marks" => HeldChartMark E (n/20)
local notation "Native" => StressCoordinateModel n
local notation "RawStress" => PencilStressCoordinates n
local notation "Slots" => EuclideanSpace ℝ (Fin (2*n-1))
local notation "HeldRows" => EuclideanSpace ℝ (Fin («D».beforePulse+1))

variable (lo hi ε : ℝ)
local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi


local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)
local notation "Cov" => StrongDual ℝ (Eu n)
local notation "Erase" => (31*n+9)/10
local notation:max "Rows" T:arg i:arg => nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code lo hi ε T i
local notation "Paid" => PaidMark n M lo hi

variable (sf : OldLine n → M → ℝ) (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))

variable {N L J : ℕ}
variable (f : M → Eu N) (R χ : OldLine n → M × ℝ → ℝ) (A : OldLine n → M × ℝ → (Eu 4 →L[ℝ] Eu N))
    (hnA : ∀ y j v, A j y v∈normalSpace (I := I) f y.1)
    (hΩ : ∀ q y j v, referenceNormalSprayGlobalFamily (I := I) f Prod.fst R χ A q y j v∈normalSpace (I := I) f y.1)


variable {Reg Lab Donor Copy S F : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {q₁ m₁ s₁ v₁ d₁ p₁ : ℕ}
local notation "Actual" => RegisteredMaterialGroupData Reg Lab Donor Copy F (Eu L) n q₁ m₁ s₁ v₁ d₁ p₁
local notation "Jcost" => 13603*(Nat.sqrt n+1)

/-- After the physical torus has been restricted, any actual registered
table with these measured primitive columns has both group charts. The
same predicate also records the model conclusion at independent marks. -/
def nativeExactRegisteredAt (T : Atlas) (i : T.ids)
    (primal : Basis (Fin n) ℝ (Eu n)) (G : OldLine n → Eu L) (a : Marks) : Prop :=
  let db := terminalCovectorBasis primal
  let β := nativeChartTerminalLabel «D» raw z b (T.center i:M) db a.1
  let mask := nativeChartTerminalMask «D» (T.center i:M) sf ds a.1
  let B := Rows T i a
  measuredSignedPatchConclusion (measuredHeldForms db B)
    (measuredHeldResidual db B ((exactColumnResidual db β mask G).toLinearMap.domRestrict B.ker))
    β mask n Jcost (n/20) Erase (n/20) ∧
  ∀ (D₁ : Actual) (j : S ≃ₗ[ℝ] SymmetricSquare (Eu n)), D₁.primal=primal → D₁.held=B →
    (∀ h : Fin ((n+1).choose 2), registeredPrimitiveResidual D₁ h=∑ k, originalMaskedSquareEntry db β mask k h • G k) →
    RegisteredSignedGroupPair D₁ j β mask

local notation:max "Accepted" eps:arg T:arg i:arg => nativeExactRegisteredAt (Reg := Reg) (Lab := Lab) (Donor := Donor)
  (Copy := Copy) (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁)
  (d₁ := d₁) (p₁ := p₁) «D» raw z b m ρ θ d ds δ C code lo hi eps sf T i

include hr in
/-- One rotation over all original chart representatives, including every
independent angular mark and every subsequent true physical restriction
at every positive installation scale where the exact packet identities
apply. The fixed rotation acts on a single prescribed-energy field. -/
theorem native_finite_exact_registered_rotation
    (τ : ℝ) (hτ : 0≤τ) (hn : measuredSignedGroupThreshold τ hτ≤n) (hJ : ((Jcost : ℕ):ℝ)≤τ*Real.sqrt (n:ℝ))
    (hp : 1≤n/20) (hL : L=n-1)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := I) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)

    (T : Atlas)
    (H : NativeHeldNormalAtlas (V := Eu L) «D» raw z b m ρ θ d ds δ C code lo hi ε f T)
    (primal : T.ids → Basis (Fin n) ℝ (Eu n))
    (term : ∀ i a (ha : a∈T.K i), nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i a ha (primal i))
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,(Eu 4 →L[ℝ] Eu N)) ∞ (A i))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)

    (frame : T.ids → ∀ x : M, Eu L ≃ₗᵢ[ℝ] normalSpace (I := I) f x)
    (hframe : ∀ i j, ContMDiffOn I 𝓘(ℝ,Eu N) ∞ (fun x => (frame i x (EuclideanSpace.basisFun _ ℝ j)).val)
      (nativePhysicalFrameWindow (I := I) f (H.anchor i)))
    (plateau : ∀ i a, a∈T.K i → ∀ j, χ j (nativeFiniteSlowPoint «D» T i a)=1)
    (rank : ∀ i a, a∈T.K i → ∀ j, let y := nativeFiniteSlowPoint «D» T i a
      3≤finrank ℝ (((A j y).codRestrict (normalSpace (I := I) f y.1) (hnA y j)).toLinearMap.range))
    (seed : ∀ i a, a∈T.K i → let p := T.decode i a
      let B := NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p
      let y := nativeFiniteSlowPoint «D» T i a
      let cols := fun j => ((A j y).codRestrict (normalSpace (I := I) f y.1) (hnA y j)).toLinearMap
      Function.Surjective ((NativeStress.originalFourierResidual «D» raw z sf ds p.1 cols p.2.1).domRestrict B.ker)) :
    let G := fun (q : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N)))) (i : T.ids) (a : Marks) =>
      nativeFrameFourierRead z f R χ A hΩ (T.center i:M) (frame i) 0 (0,q,a)
    ∃ r > (0 : ℝ), ∀ᵐ q : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N))), q∈Metric.closedBall (0 : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N)))) r →
      (∀ i a, a∈T.K i → Accepted ε T i (primal i) (G q i a) a) ∧
        ∀ p : PaidMark n M lo hi, ∃ i a, a∈T.K i ∧ T.decode i a=p ∧ Accepted ε T i (primal i) (G q i a) a := by
  classical
  intro G
  let good := fun i (_ : ℝ) (q : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N)))) => ∀ a∈T.K i, Accepted ε T i (primal i) (G q i a) a
  have each (i : T.ids) : ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), ∀ t : ℝ, 0<t → t<η →
      ∀ᵐ q : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N))), q∈Metric.closedBall (0 : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N)))) r → good i t q := by
    obtain ⟨r,hr',hw⟩ := ae_native_exact_columns «D» raw z b m ρ θ d ds δ C code lo hi ε sf hr
      f R χ A hnA hΩ τ hτ hn hJ hp hL sw choices K₀ O₀ dw sites T i (T.K i) (T.compactK i) Subset.rfl
      H (primal i) (term i) hf hinj hR hRs hχ hA henergy (frame i) (hframe i) (plateau i) (rank i) (seed i)
    refine ⟨r,hr',1,zero_lt_one,?_⟩
    intro t _ _
    filter_upwards [hw] with q hq
    intro hball a ha
    have hm := hq hball a ha
    refine ⟨hm,?_⟩
    intro D₁ j hpr hheld hcol
    have term' : nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i a ha D₁.primal := hpr.symm ▸ term i a ha
    have hg := native_exact_registered_groups_at «D» raw z b m ρ θ d ds δ C code lo hi ε sf T i a ha D₁ j
      (G q i a) term' hheld (H.full_kernel i a ha).2.2
    have hcol' : ∀ h : Fin ((n+1).choose 2), registeredPrimitiveResidual D₁ h =
        ∑ k, originalMaskedSquareEntry (terminalCovectorBasis D₁.primal)
          (nativeChartTerminalLabel «D» raw z b (T.center i:M) (terminalCovectorBasis D₁.primal) a.1)
          (nativeChartTerminalMask «D» (T.center i:M) sf ds a.1) k h • G q i a k := by
      rw [hpr]; exact hcol
    have hm' : measuredSignedPatchConclusion (measuredHeldForms (terminalCovectorBasis D₁.primal) (Rows T i a))
        (measuredHeldResidual (terminalCovectorBasis D₁.primal) (Rows T i a)
          ((exactColumnResidual (terminalCovectorBasis D₁.primal)
            (nativeChartTerminalLabel «D» raw z b (T.center i:M) (terminalCovectorBasis D₁.primal) a.1)
            (nativeChartTerminalMask «D» (T.center i:M) sf ds a.1) (G q i a)).toLinearMap.domRestrict (Rows T i a).ker))
        (nativeChartTerminalLabel «D» raw z b (T.center i:M) (terminalCovectorBasis D₁.primal) a.1)
        (nativeChartTerminalMask «D» (T.center i:M) sf ds a.1) n (13603*(Nat.sqrt n+1)) (n/20) Erase (n/20) := by
      rw [hpr]; exact hm
    have hres := hg hcol' hm'
    rw [hpr] at hres
    exact hres
  obtain ⟨r,hr',hcommon⟩ := finite_registered_raw_full_measure good each
  refine ⟨r,hr',?_⟩
  filter_upwards [hcommon (r/2) (half_pos hr') (half_lt_self hr')] with q hq
  intro hqball
  have hall := hq hqball
  refine ⟨hall,?_⟩
  intro p
  obtain ⟨i,a,ha,hp⟩ := T.cover p
  exact ⟨i,a,ha,hp,hall i a ha⟩

/-- Universal dimension threshold before the original manifold, metric,
native field, slow marks and installed scales have been chosen. -/
def exactNativeGroupThreshold : ℕ :=
  max (6400*(2048+1)) (measuredSignedGroupThreshold 27206 (by norm_num))

include hr in
/-- The actual positive native measuring interval supplies both frames and
all terminal estimates. After a single fixed-energy seed has been paid on
the slab, the same rotation works over the entire native atlas. -/
theorem native_basic_window_exact_registered_election
    (hlarge : exactNativeGroupThreshold≤n) (hL : L=n-1) (hN : N=n+(n-1))
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := I) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (hw : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b metric lo hi δ C code)
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,(Eu 4 →L[ℝ] Eu N)) ∞ (A i))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2) :
    ∃ η κ : ℝ, 0<η ∧ 0<κ ∧ ∀ ε∈Ioc 0 η,
      nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b metric (lo := lo) (hi := hi) δ C code ε κ ∧
      ∃ (T : Atlas) (H : NativeHeldNormalAtlas (V := Eu L) «D» raw z b m ρ θ d ds δ C code lo hi ε f T),
      ∀ (primal : T.ids → Basis (Fin n) ℝ (Eu n))
        (frame : T.ids → ∀ x : M, Eu L ≃ₗᵢ[ℝ] normalSpace (I := I) f x),
      (∀ i j, ContMDiffOn I 𝓘(ℝ,Eu N) ∞ (fun x => (frame i x (EuclideanSpace.basisFun _ ℝ j)).val)
        (nativePhysicalFrameWindow (I := I) f (H.anchor i))) →
      (∀ y : M × ℝ, y.2∈Icc lo hi → ∀ j, χ j y=1) →
      (∀ y : M × ℝ, y.2∈Icc lo hi → ∀ j,
        3≤finrank ℝ (((A j y).codRestrict (normalSpace (I := I) f y.1) (hnA y j)).toLinearMap.range)) →
      (∀ p : PaidMark n M lo hi, let B := NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p
        let y : M × ℝ := (p.1,p.2.2.val)
        let cols := fun j => ((A j y).codRestrict (normalSpace (I := I) f y.1) (hnA y j)).toLinearMap
        Function.Surjective ((NativeStress.originalFourierResidual «D» raw z sf ds p.1 cols p.2.1).domRestrict B.ker)) →
      let G := fun (q : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N)))) (i : T.ids) (a : Marks) =>
        nativeFrameFourierRead z f R χ A hΩ (T.center i:M) (frame i) 0 (0,q,a)
      ∃ r > (0 : ℝ), ∀ᵐ q : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N))), q∈Metric.closedBall (0 : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N)))) r →
        (∀ i a, a∈T.K i → Accepted ε T i (primal i) (G q i a) a) ∧
          ∀ p : PaidMark n M lo hi, ∃ i a, a∈T.K i ∧ T.decode i a=p ∧ Accepted ε T i (primal i) (G q i a) a := by
  have hd : 6400*(2048+1)≤n := (le_max_left _ _).trans hlarge
  have hn : measuredSignedGroupThreshold 27206 (by norm_num)≤n := (le_max_right _ _).trans hlarge
  have hp : 1≤n/20 := by omega
  have hdim : finrank ℝ E=n := by simpa using finrank_eq_card_basis b
  have hnormal : finrank ℝ (Eu L)=N-finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨r,κ,hr',hκ,hterm⟩ := native_every_finite_terminal_atlas «D» raw z m ρ sf θ sw d ds
    b metric δ C code hd hr choices K₀ O₀ dw sites hw
  have hex := nativeExact_of_basic_window «D» raw z m ρ sf θ d ds b metric δ C code hw
  obtain ⟨s,hs,hfull⟩ := native_window_finite_held_normal_atlas «D» raw z b m ρ θ d ds δ C code lo hi f
    sf metric hr sites.layout.donor_smooth hex hf hinj hnormal
  refine ⟨min r s,κ,lt_min hr' hs,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,terms⟩ := hterm ε ⟨hε.1,hε.2.trans (min_le_left _ _)⟩
  obtain ⟨T,⟨H⟩⟩ := hfull ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩
  refine ⟨floor,T,H,?_⟩
  intro primal frame hframe plateau rank seed
  exact native_finite_exact_registered_rotation «D» raw z b m ρ θ d ds δ C code lo hi ε sf hr
    f R χ A hnA hΩ 27206 (by norm_num) hn (funded_direction_fee_bound pos) hp hL sw choices K₀ O₀ dw sites
    T H primal (fun i a ha => terms T i a ha (primal i)) hf hinj hR hRs hχ hA henergy frame hframe
    (fun i a _ => plateau (nativeFiniteSlowPoint «D» T i a) (T.decode i a).2.2.property)
    (fun i a _ => rank (nativeFiniteSlowPoint «D» T i a) (T.decode i a).2.2.property)
    (fun i a _ => seed (T.decode i a))

end «Actual»
end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.native_finite_exact_registered_rotation

#print axioms CriticalEmbedding.SignedPencils.P03.native_basic_window_exact_registered_election
