import CriticalEmbedding.Coefficients.RewrittenInstalledElection
import CriticalEmbedding.Incidence.CoupledQuintuplePayment

/-! The restored scalar family uses the actual receiver-specific measuring
slots of each funded quintuple. The same closed coupling interval gives
the stress window and all finite jet estimates. Its positive part also
gives the exact fourth-difference payments on the installed sites. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Bundle Function Filter Manifold Matrix Incidence Incidence.OldRows Incidence.OldClassification Continuation
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister DenseFundedCharacters DenseRewrittenFunding
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {Site Color Mark E H M : Type*} [Fintype Site] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [IsManifold I ∞ M]
  [TopologicalSpace Mark] [CompactSpace Mark] {n q k m : ℕ}
  {V : ℝ × Mark → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

def PaidPhysicalWindow (paid : ℝ → Prop) (layout : MeasuringLayout Site Color (Fin q)) (sw : Site → M → ℝ)
    (base : M → Fin q → ℝ) (B : (z : ℝ × Mark) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × Mark) → RetainedOldLineName n → V z →L[ℝ] ℝ)
    (mask : ℝ × Mark → RetainedOldLineName n → ℝ) : Prop :=
  ∃ (t : Finset M) (K : t → Set M) (a κ : ℝ), 0 < a ∧ 0 < κ ∧
    (∀ c, IsCompact (K c)) ∧ (∀ c, K c ⊆ (extChartAt I (c : M)).source) ∧
    (∀ x : M, ∃ c : t, x ∈ interior (K c)) ∧
    (∀ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, |ε| ≤ a → ∀ c : t, ∀ s : {u : ℝ // 0 < u}, (s : ℝ) ≤ 1 →
      let e := extChartAt I (c : M)
      Installation.WeightedJetBound r s (e '' K c) (solvedScalarFamily layout sw base ε ∘ e.symm) C) ∧
    (∀ ε : ℝ, |ε| ≤ a →
      ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ (solvedScalarFamily layout sw base ε) ∧
      (∀ x, couplingOperator (layout.operator sw) (ε,x) (solvedScalarFamily layout sw base ε x) = base x) ∧
      ∀ mark : Mark, let z := (ε,mark)
        let T := maskedRestriction (B z) (row z) (mask z)
        (∀ s : Finset (RetainedOldLineName n), s.card = (31*n+9)/10 → ∀ v : V z, B z v = 0 →
          κ*‖v‖^2 ≤ ∑ i ∈ s, (mask z i * row z i v)^2) ∧
        (∀ s : Finset (RetainedOldLineName n), (31*n+9)/10 ≤ s.card →
          Submodule.span ℝ (range fun i : s => T i.val) = ⊤) ∧
        (∀ s : Finset (RetainedOldLineName n), s.card ≤ (31*n+9)/10 →
          CompletedListFloor T s ((31*n+9)/10) κ ∧
          Module.finrank ℝ (B z).toLinearMap.ker + s.card - (31*n+9)/10 ≤
            Module.finrank ℝ (Stress.markedRowSpan T s)) ∧
        (∀ s : Finset (RetainedOldLineName n), s.card = 7*n/5 →
          2*(n/20)+8 < Module.finrank ℝ (Stress.markedRowSpan T s))) ∧
    ∀ ε ∈ Ioc 0 a, paid ε

theorem PhysicalWindow.with_positive_returns (paid : ℝ → Prop)
    (layout : MeasuringLayout Site Color (Fin q)) (sw : Site → M → ℝ) (base : M → Fin q → ℝ)
    (B : (z : ℝ × Mark) → V z →L[ℝ] (Fin q → ℝ)) (row : (z : ℝ × Mark) → OldLine n → V z →L[ℝ] ℝ)
    (mask : ℝ × Mark → OldLine n → ℝ) (hw : PhysicalWindow (I := I) layout sw base B row mask)
    (hp : ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ Ioc 0 δ, paid ε) :
    PaidPhysicalWindow (I := I) paid layout sw base B row mask := by
  obtain ⟨t,K,a,κ,ha,hκ,hK,hsrc,hcover,hjet,hmain⟩ := hw
  obtain ⟨δ,hδ,hpaid⟩ := hp
  refine ⟨t,K,min a δ,κ,lt_min ha hδ,hκ,hK,hsrc,hcover,?_,?_,?_⟩
  · intro r
    obtain ⟨C,hC,works⟩ := hjet r
    exact ⟨C,hC,fun ε hε => works ε (hε.trans (min_le_left _ _))⟩
  · exact fun ε hε => hmain ε (hε.trans (min_le_left _ _))
  · exact fun ε hε => hpaid ε ⟨hε.1,hε.2.trans (min_le_right _ _)⟩

namespace FlagStarRows

variable {I₀ R U Flag : Type*} [Fintype I₀] [Fintype R] [Fintype U] [Fintype Flag]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- The site colors embed in the paid code coordinates; the four
additional coordinates carry no new sites. -/
def paidSiteColor (s : RetainedSite n q) : Fin (colors n) :=
  (upperSiteColor s).castLE (by dsimp [colors,codeDimension,oldDegree]; omega)

theorem paidSiteColor_injective_on_colors (s t : RetainedSite n q) (h : paidSiteColor s = paidSiteColor t) :
    upperSiteColor s = upperSiteColor t := by
  apply Fin.ext
  exact congrArg (fun i : Fin (colors n) => i.val) h

private theorem selected_supports_disjoint {J : Type*} [Fintype J] (K : J → Set M) (d : J → M → ℝ)
    (h : ∀ t : Finset J, (⋂ j ∈ t, tsupport (d j)) = ∅ ↔ (⋂ j ∈ t, K j) = ∅)
    (i j : J) (hk : Disjoint (K i) (K j)) : Disjoint (tsupport (d i)) (tsupport (d j)) := by
  have he : (⋂ k ∈ ({i,j} : Finset J), K k) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact Set.disjoint_left.mp hk (mem_iInter₂.mp hx i (by simp)) (mem_iInter₂.mp hx j (by simp))
  apply Set.disjoint_left.mpr
  intro x hi hj
  apply eq_empty_iff_forall_notMem.mp ((h {i,j}).mpr he) x
  refine mem_iInter₂.mpr fun k hk => ?_
  rcases Finset.mem_insert.mp hk with rfl | hkj
  · exact hi
  · simpa only [Finset.mem_singleton.mp hkj] using hj

theorem installed_receiver_zero (pos : 0 < n) (name : Fin q ≃ FullPositions n pos I₀)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (w : AllCoordinates n pos U R)
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n q → Set M) (d ds : RetainedSite n q → M → ℝ) (η : ℝ)
    (installed : InstalledRewrittenSites (I := I) pos name raw w ρ sf θ sw K O d ds η)
    (tubes : NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw) :
    ∀ s, ∀ x ∈ tsupport (d s), θ (fundedReceiver name (upperSiteLabel s)) x = 0 := by
  intro s x hx
  by_contra h
  exact Set.disjoint_left.mp (installed.region s).2.2.2 (installed.layout.donor_buffer s hx)
    (interior_subset (tubes.support _ (subset_tsupport _ h)))

/-- Both square maps, all old optional line potentials and every
receiving quintuple use the actual integer reads. The raw deletion test
and the stress realization enter in their native material types. -/
theorem installed_paid_physical_window (pos : 0 < n) (htail : 6400*(2048+1) ≤ n)
    (hq : q = (n-1).choose 2) (name : Fin q ≃ FullPositions n pos I₀) (b : Module.Basis (Fin n) ℝ E)
    (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20)) {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin) (m₀ : MasterChoices n)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (hsmooth : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (w : AllCoordinates n pos U R) (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n q → Set M) (d ds : RetainedSite n q → M → ℝ) (η : ℝ)
    (installed : InstalledRewrittenSites (I := I) pos name raw w ρ sf θ sw K O d ds η)
    (tubes : NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw)
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1)
    (foot : Mark → M) (hfoot : Continuous foot)
    (σ : ∀ v : ℝ × Mark, V v →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot v.2) →L[ℝ] ℝ))
    (hσ : ∀ v, Injective (σ v)) (hσc : NativeStressContinuous (V := V) b foot σ)
    (diag : ℝ × Mark → Fin q → ℝ) (hD : ∀ i, Continuous (fun v => diag v i)) (hne : ∀ mark j, diag (0,mark) j ≠ 0)
    (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
    (harm : (v : ℝ × Mark) → Fin 2 → Fin k → V v →L[ℝ] ℝ)
    (hh : ∀ (mark : Mark) (u : StressCoordinateModel n) i j,
      ContinuousAt (fun v => harm v i j (localStressVector (V := V) mark u v)) (0,mark)) :
    let G := characterPhysicalFields (Iso := I₀) (z.integerRead axis) (fun j => raw (.inl j))
    let opt (i : OldLine n) := G (.inl (.inl i))
    let base (x : M) (i : Fin q) := restoredScalarList pos axis z m₀ name ρ θ raw i x
    let A := CoupledQuint.measuring pos name (upperSiteLabel (p := q) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
    let ren := name.trans expandName
    let tag (s : RetainedSite n q) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
    MaterialDeletedSquares (I := I) base opt (siteColorBound (oldDegree n)) ((123*n+39)/40) →
    (∀ s, ∀ x ∈ tsupport (d s), θ (fundedReceiver name (upperSiteLabel s)) x = 0) ∧
    PaidPhysicalWindow (I := I)
      (fun ε => CoupledQuint.Returns (I := I) pos name (layout m₀) G θ upperSiteLabel (paidSiteColor (n := n)) d ε
        (solvedScalarFamily A ds base ε)) A ds base
      (coupledPhysicalHeld (n := n) foot σ A ds d base (fundedReceiver name) diag δ code detector harm)
      (physicalOptionalReading (n := n) foot σ opt)
      (fun v i => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) i (foot v.2)) := by
  intro G opt base A ren tag hraw
  have hG (i : PhysicalVertices n I₀) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) :=
    linearMaterialPotential_smooth _ _ (fun _ => hsmooth _)
  let sup (j : Edge (oldIncidence pos)) (x : M) := oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1 * raw (.inr (.inl j)) x
  let bank (a : Fin 2) (j : PaidName (Quints n) (Triples n)) (x : M) := (z.masterScale a : ℝ) * raw (.inr (.inr (a,j))) x
  have hsup (j) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (sup j) := contMDiff_const.mul (hsmooth _)
  have hbank (a j) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (bank a j) := contMDiff_const.mul (hsmooth _)
  have hb : ContMDiff I 𝓘(ℝ,Fin q → ℝ) ∞ base :=
    CoupledQuint.baseFields_smooth pos name (layout m₀) z.actualShift G ρ sup θ bank hG installed.layout.flag_smooth
      hsup (fun a => (hθ a).1) hbank
  have hsite (x : M) : (activeSiteNames d x).card ≤ siteColorBound (oldDegree n) := by
    simpa only [Fintype.card_fin] using colored_site_tsupport_card_le K d upperSiteColor installed.separate
      (fun j => (installed.layout.donor_incidence j).mpr) x
  let mask (v : ℝ × Mark) (i : OldLine n) := oldOptionalMask (retainedPointStar pos) tag sf ds i (foot v.2)
  let B := coupledPhysicalHeld (n := n) foot σ A ds d base (fundedReceiver name) diag δ code detector harm
  let row := physicalOptionalReading (n := n) foot σ opt
  have hphys : PhysicalWindow (I := I) A ds base B row mask := by
    apply physicalWindow_of_active_site_bound htail hq A tag K O _ _ ρ sf d ds installed.layout hsite
      base hb opt hraw foot σ hσ (fundedReceiver name) diag hne δ code detector harm
    exact fun s _ mark => coupled_named_readout_continuousAt b foot hfoot σ hσc A ds d
      installed.layout.selector_smooth installed.layout.donor_smooth base hb opt (fun i => hG _)
      _ (fun i => (installed.layout.mask_smooth i).continuous) _ diag hD δ code detector harm hh s mark
  have hfull := physicalWindow_of_mask_le (by omega : 100 ≤ n) hq A ds base B row mask
    (fun v i => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) i (foot v.2))
    (fun v i => ⟨(installed.layout.mask_range i (mem_range_self (foot v.2))).1,
      oldOptionalMask_le_actual _ (.inl ⟨0,by omega⟩ : OldLine n) ren upperSiteLabel sf ds
        installed.layout.flag_selector_range installed.layout.selector_range i (foot v.2)⟩) hphys
  have hone (s : RetainedSite n q) : ∀ᶠ y in 𝓝ˢ (tsupport (d s)), ds s y = 1 :=
    mem_nhdsSet_iff_forall.mpr fun x hx => mem_interior_iff_mem_nhds.mp (installed.layout.selector_plateau s hx)
  have hds (s v : RetainedSite n q) (hne : s ≠ v) (hc : paidSiteColor s = paidSiteColor v) :
      Disjoint (tsupport (ds s)) (tsupport (ds v)) :=
    selected_supports_disjoint K ds installed.layout.selector_incidence s v
      (installed.separate s v hne (paidSiteColor_injective_on_colors s v hc))
  obtain ⟨a,ha,works⟩ := CoupledQuint.actual_paid_interval pos name (layout m₀) z.actualShift G ρ sup θ bank
    hG installed.layout.flag_smooth hsup (fun a => (hθ a).1) hbank (fun a x => ((hθ a).2 (mem_range_self x)).1)
    upperSiteLabel (paidSiteColor (n := n)) ds d installed.layout.selector_smooth hone hds
  refine ⟨installed_receiver_zero pos name raw w ρ sf θ sw K O d ds η installed tubes,?_⟩
  exact PhysicalWindow.with_positive_returns _ A ds base B row _ hfull ⟨a,ha,fun ε hε => (works ε hε).2.2⟩

#print axioms installed_paid_physical_window

end FlagStarRows

end CriticalEmbedding.Coefficients
