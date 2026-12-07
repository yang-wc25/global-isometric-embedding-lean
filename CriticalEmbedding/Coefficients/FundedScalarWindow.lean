import CriticalEmbedding.Coefficients.FundedDonorEligibility

/-! One elected tuple, one donor layout, and its physical coefficient
window. Every pure-point, first-kernel, and funding-name condition of
the geometric cutoff construction is supplied by the actual funded
tables and their registered scalar fields. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Function Set Matrix Bundle Manifold Filter MeasureTheory Incidence Incidence.JointDetector
  Incidence.OldRows Incidence.OldClassification Incidence.BaselineBlocks Incidence.MasterGroup
  Incidence.FundedBaseline Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {O A B L R U J E H M N I₀ Q T Mark : Type*} [Fintype O] [Fintype A] [Fintype B]
  [Fintype L] [Fintype R] [Fintype U] [Fintype J] [Fintype N] [Fintype I₀] [Fintype Q] [Fintype T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {p n q v m k : ℕ}
  [TopologicalSpace Mark] [CompactSpace Mark] {V : ℝ × Mark → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) := Fintype.ofFinite _

theorem ae_funded_scalar_window (htail : 6400*(2048+1) ≤ n) (hq : q = (n-1).choose 2)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (w : RegisterCells O U A L B R → ℝ)
    (hw : RegisteredShort.SmallRegisterRanks (J := J) (siteColorBound (2^retainedPlaneExponent n+1)) w)
    (inputs : RegisteredInputs L R U J ↪ N) (e₀ : Fin v ≃ RegisteredNames O A B J)
    (layout : Fin 2 → Layout (Fin (m+12)) Q T) (enabled : Fin 2 → Prop)
    (c : RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n (by omega : 0<n)) → ℝ) (hc : ∀ j, c j ≠ 0)
    (full : Fin q ≃ FullName (Name (fun i a => a∈oldRetainedLines n (by omega : 0<n) i) I₀) Q T)
    (e : Fin v ≃ FullVertex (OldVertices (RetainedOldLineName n) (RetainedPlanePoint n) I₀ Q T) (Fin (m+12)) Q T)
    (disabled : Fin 2 → Set M) (hD : ∀ a, IsClosed (disabled a))
    (hdis : ∀ a b, a ≠ b → Disjoint (disabled a) (disabled b)) :
    let d := siteColorBound (2^retainedPlaneExponent n+1)
    let ren := full.trans (expandName (I := I₀) (Q := Q) (T := T))
    let r := inverseShifts (O := OldIsolates I₀ Q T) c
    let bank := SharpBaseline.fundedSquares layout enabled c full
    let support := fun u => columnSet (combination bank u)
    let P₀ (k : atlas.centers) (t : Fin p → ℝ) (x : M) (a : Fin n) (j) :=
      affineRegisteredPlaneTable atlas coords f₀ b inputs (Equiv.refl (Fin n)).toEmbedding k.val e₀ oL oR w
        (t,extChartAt I k.val x) a (e.symm j)
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
    let G j := registeredScalarFields oL oR w inputs (affineGlobalField atlas f₀ (coords t)) (e₀ (e.symm j))
    let F i := linearMaterialPotential (tableFirst layout enabled (old c) (fallback c) (full i)) G
    (∀ x : M, ∃ k : atlas.centers, x ∈ (extChartAt I k.val).source ∧
      let Pₓ := Matrix.of (P₀ k t x)
      let actual := actualRows Pₓ bank
      (∀ u, combination actual u = 0 → (combination bank u).rank ≤ 2) ∧
      (∀ u z, combination actual u = 0 → combination actual z = 0 → u ≠ 0 → z ≠ 0 →
        Module.finrank ℝ (Funded.supportedFirstKernel Pₓ (support u ∪ support z)) ≤ 1) ∧
      (∀ j, Issued r j → flagReading r j (Pₓ.submatrix id Sum.inl) ≠ 0) ∧
      (∀ u, combination actual u = 0 → u ≠ 0 → ∀ a, enabled a →
        LinearIndependent ℝ (fun j : {i // i∈support u ∧ tag i = some a} => Pₓ.col j.val)) ∧
      (∀ a, x ∈ disabled a → LinearIndependent ℝ (fun j : {j : Fin q // j ∉ fundedPositions full a} => actual j.val))) →
    ∀ opt : RetainedOldLineName n → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (opt i)) →
      MaterialDeletedSquares (I := I) (fun x i => F i x) opt d ((123*n+39)/40) →
    let fb : RetainedOldLineName n := .inl ⟨0,(by omega : 0<2*n)⟩
    let tag (s : RetainedSite n q) := boundedOldTag fb (ren (upperSiteLabel s))
    let star := retainedPointStar (n := n) (by omega : 0<n)
    let P := fun x => fiberGram (fun i => atlasFirstSection atlas b (G (.inl i)) x)
    let Z := intrinsicSquareLoss (I := I) F
    let Vf := fun l => regularRegion r P (fun j => j.1 ≠ l)
    ∃ S₀ : Set (RetainedSite n q → M → ℝ), ∃ L₀ : Set (RetainedOldLineName n → M → ℝ), S₀.Countable ∧ L₀.Countable ∧
      ∃ core allowed : RetainedSite n q → Set M, ∃ η : ℝ, 0 < η ∧
      (∀ s, IsCompact (core s) ∧ IsOpen (allowed s) ∧ core s ⊆ Z ∩ allowed s ∧
        Disjoint (allowed s) (disabled (fundedReceiver full (upperSiteLabel s)))) ∧
      (∀ s t, s ≠ t → upperSiteColor s = upperSiteColor t → Disjoint (core s) (core t)) ∧
      (∀ x ∈ Z, ∃ s : RetainedSite n q, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Z ∩ U ⊆ core s) ∧
      (∀ s x, x ∈ core s → ∀ w : Fin q → ℝ, (∀ i, |w i| ≤ 1) → (∃ j, |w j| = 1) →
        (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) = 0 → η ≤ |w (upperSiteLabel s)|) ∧
      ∃ f ∈ L₀, ∃ sf ∈ L₀, ∃ donor ∈ S₀, ∃ sw ∈ S₀,
        OldMaskLayout I star tag core allowed (criticalLine r P) Vf (retainedOldMaskLoss n) f sf donor sw ∧
        ∀ (slot : Fin q → Option (Fin d × Fin 5)) (foot : Mark → M), Continuous foot →
        ∀ (σ : ∀ z : ℝ × Mark, V z →ₗ[ℝ] QuadraticForm ℝ (TangentSpace I (foot z.2) →L[ℝ] ℝ)),
        (∀ z, Injective (σ z)) → NativeStressContinuous (V := V) b foot σ →
        ∀ (diag : ℝ × Mark → Fin q → ℝ), (∀ i, Continuous (fun z => diag z i)) → (∀ mark j, diag (0,mark) j ≠ 0) →
        ∀ (δ : ℝ) (code : Matrix (Fin k) (Fin m) ℝ) (detector : Fin q → Fin m → ℝ)
          (harm : (z : ℝ × Mark) → Fin 2 → Fin k → V z →L[ℝ] ℝ),
        (∀ (mark : Mark) (u : StressCoordinateModel n) i j,
          ContinuousAt (fun z => harm z i j (localStressVector (V := V) mark u z)) (0,mark)) →
        let layout : MeasuringLayout (RetainedSite n q) (Fin d) (Fin q) := ⟨upperSiteColor,upperSiteLabel,slot⟩
        let base := fun x i => F i x
        PhysicalWindow (I := I) layout sw base
          (coupledPhysicalHeld (n := n) foot σ layout sw donor base (fundedReceiver full) diag δ code detector harm)
          (physicalOptionalReading (n := n) foot σ opt)
          (fun z i => oldOptionalMask star tag sf (oldDonorSelectors ren upperSiteLabel sw) i (foot z.2)) := by
  intro d ren r bank support P₀
  let f : OldVertices (RetainedOldLineName n) (RetainedPlanePoint n) I₀ Q T ↪ Fin v :=
    ⟨fun i => e.symm (.inl i),fun _ _ h => Sum.inl.inj (e.symm.injective h)⟩
  have hs := ae_registered_firsts_proportional (by omega : 12 ≤ n) atlas coords f₀ hf b oL oR w
    (d := d) (by dsimp [d,siteColorBound]; omega) hw inputs e₀ f
  have hc₀ := ae_funded_registered_material_sites (by omega : 0 < n) atlas coords f₀ hf b oL oR w hw
    inputs e₀ layout enabled c hc full e
  filter_upwards [hs,hc₀] with t hshort hboth
  intro G F tests opt hopt hraw
  have hsG (i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) :=
    registeredScalarFields_smooth oL oR w inputs _ (fun i => (hf i).add (finiteJetField_contMDiff atlas (coords t) i)) _
  have hsF (i : Fin q) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i) := linearMaterialPotential_smooth _ G hsG
  have both := hboth (fun x => by
    obtain ⟨k,hx,hr,hu,hf,hb,_⟩ := tests x
    exact ⟨k,hx,hr,hu,hf,hb⟩)
  have heq (k : atlas.centers) (x : M) (hx : x ∈ (extChartAt I k.val).source) :
      basisFirstMatrix (materialChartBasis b hx) (fun j => intrinsicScalarFirst (I := I) (G j) x) =
        Matrix.of (P₀ k t x) := by
    ext a j
    exact (affineRegisteredPlaneTable_intrinsic atlas coords f₀ hf b oL oR w inputs e₀ t k.val x hx a (e.symm j)).symm
  apply install_elected_scalar_window (V := V) atlas b htail hq c ren F hsF opt hopt hraw
    (fun i => G (.inl i)) (fun i => hsG (.inl i)) both.1 _ hshort (fundedReceiver full) disabled hD hdis
    (fundedPositions full) (fun a => (fundedPositions_eligible full a).1)
    (fun a => (fundedPositions_eligible full a).2) _ both.2
  · intro x
    obtain ⟨k,hx,hr,_⟩ := tests x
    apply intrinsic_purePoint_rank x (materialChartBasis b hx) layout enabled c full G hsG
    simpa only [heq k x hx] using hr
  · intro a x hax
    obtain ⟨k,hx,_,_,_,_,hcomp⟩ := tests x
    apply intrinsic_funding_complement x (materialChartBasis b hx) layout enabled c full G hsG a
    simpa only [heq k x hx] using hcomp a hax

#print axioms ae_funded_scalar_window
end CriticalEmbedding.Coefficients
