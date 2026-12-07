import CriticalEmbedding.Coefficients.MaterialSquareRows
import CriticalEmbedding.Coefficients.JointSiteOffsets
import CriticalEmbedding.Incidence.SharpBaselineWitness

/-! Joint site and coefficient election on the original scalar family.
A single raw tuple handles both deleted stress squares and every later
eligible open cover. The true short list, the cutoffs, the measuring
solution and the old optional masks retain their original names. -/

noncomputable section

namespace CriticalEmbedding.Coefficients

open Set Function Bundle Manifold MeasureTheory Filter Incidence Incidence.JointDetector Continuation
open Incidence.OldClassification
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance {n : ℕ} (hn : 0 < n) : Fintype (OldRows.Edge (OldRetainedInc (n := n) hn)) := Fintype.ofFinite _

section ScalarLoss

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n q : ℕ}

theorem intrinsicSquareLoss_compact (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (F : Fin q → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i)) : IsCompact (intrinsicSquareLoss (I := I) F) := by
  let Y := EuclideanSpace ℝ (AtlasDirection A n × AtlasDirection A n)
  let held (x : M) (i : Fin q) : Bundle.Trivial M Y x := atlasSquareSection A b (F i) x
  have h := materialLoss_compact (S := Y) (W := Bundle.Trivial M Y) held (fun i =>
    (Bundle.Trivial.homeomorphProd M Y).symm.continuous.comp
      (continuous_id.prodMk (atlasSquareSection_continuous A b (F i) (hf i))))
  rwa [show materialLoss held = intrinsicSquareLoss (I := I) F from atlasSquareSection_loss A b F hf] at h

end ScalarLoss

section Joint

variable {O A B L R U J E H M N K C : Type*}
  [Fintype O] [Fintype A] [Fintype B] [Fintype L] [Fintype R] [Fintype U] [Fintype J] [Fintype N] [Fintype K] [Fintype C]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {p n v q : ℕ}

/-- Pick the tuple in the conull registered-site section and the conull
erased-square section at once. The short-list witness is read only at
the actual loss of the same named baseline potentials. -/
theorem elect_colored_material_squares
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ j)) (b : Module.Basis (Fin n) ℝ E)
    (w : RegisterCells O U A L B R → ℝ)
    (hw : RegisteredShort.SmallRegisterRanks (J := J) (siteColorBound (2^retainedPlaneExponent n+1)) w)
    (oL : Matrix O L ℝ) (oR : Matrix O R ℝ) (e : Fin v ≃ RegisteredNames O A B J)
    (inputs : RegisteredInputs L R U J ↪ N)
    (protectedNames : Finset (Fin q)) (names : K ⊕ OrdinaryScoreName protectedNames ↪ N)
    (recipe : Fin q → M × (K → ℝ) → ℝ) (hr : ∀ i, ContMDiff (I.prod 𝓘(ℝ,K → ℝ)) 𝓘(ℝ,ℝ) ∞ (recipe i))
    (chars : Matrix (RetainedOldLineName n) C ℤ) (reg : C → K) {v₀ Δ₀ A₀ : ℕ}
    (hq : q = (n-1).choose 2) (htail : 6400*(A₀+1) ≤ n)
    (hcost : (siteColorBound (2^retainedPlaneExponent n+1) + 2*(Δ₀+1))^2 ≤ A₀*n)
    (region : Set (Fin p → ℝ)) (hregion : 0 < volume region)
    (hprior : ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), t ∈ region → ∀ c : atlas.centers,
      AffineChartSparseTest atlas coords f₀ b c.val protectedNames names chars reg
        (protectedChartRows (I := I) b c.val recipe) v₀ Δ₀ (siteColorBound (2^retainedPlaneExponent n+1)) t) :
    let d := siteColorBound (2^retainedPlaneExponent n+1)
    let P (c : atlas.centers) := affineRegisteredPlaneTable atlas coords f₀ b inputs (Equiv.refl (Fin n)).toEmbedding c.val e oL oR w
    ∃ t ∈ region, let g := affineGlobalField atlas f₀ (coords t)
      let F := namedPotential protectedNames names recipe g
      let opt := namedCharacter names chars reg g
      (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i)) ∧ (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (opt i)) ∧
      MaterialDeletedSquares (I := I) (fun x i => F i x) opt d ((123*n+39)/40) ∧
      ((∀ x ∈ intrinsicSquareLoss (I := I) F, ∃ c : atlas.centers, x ∈ (extChartAt I c.val).source ∧
        ShortWitness d (P c (t,extChartAt I c.val x))) → HasColoredMaterialSites q d (intrinsicSquareLoss (I := I) F)) := by
  intro d P
  have hd : d-1 < d := by dsimp [d,siteColorBound]; omega
  have hc := ae_affine_registered_colored_sites w hw oL oR e atlas coords f₀ hf b inputs q d hd
  let old := fun c : atlas.centers => protectedChartRows (I := I) b c.val recipe
  have hraw := ae_affineAtlasRawDeletion (v := v₀) atlas coords f₀ hf b protectedNames names chars reg old
    (fun c => (extChartAt I c.val).target ×ˢ univ) (fun c => (isOpen_extChartAt_target (I := I) c.val).prod isOpen_univ)
    (fun c => protectedChartRows_smooth b c.val recipe hr) (fun _ _ _ hx => ⟨hx,mem_univ _⟩) hq htail hcost
  obtain ⟨t,ht,htc,hp,htr⟩ := ((frequently_ae_mem_iff.mpr hregion.ne').and_eventually (hc.and (hprior.and hraw))).exists
  let g := affineGlobalField atlas f₀ (coords t)
  let F := namedPotential protectedNames names recipe g
  have hg (i : N) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (g i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  have hF := namedPotential_smooth protectedNames names recipe hr g hg
  refine ⟨t,ht,hF,namedCharacter_smooth names chars reg g hg,?_,?_⟩
  · exact affineRawDeletion_intrinsic atlas coords f₀ hf b protectedNames names recipe hr chars reg t d
      (fun c => htr c (hp ht c))
  · exact htc _ (intrinsicSquareLoss_compact atlas b F hF)

end Joint

section Cutoffs

variable {E H M O Mark : Type*} [Fintype O]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace Mark] [CompactSpace Mark] {n q k m : ℕ}
  {V : ℝ × Mark → Type*} [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

/-- A single certificate for the binary selector program, its eligible
cover, and every physical marked readout on the same measured fields.
The layout uses the elected site color and its actual nominated row. -/
theorem install_elected_scalar_window (atlas : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (htail : 6400*(2048+1) ≤ n) (hq : q = (n-1).choose 2)
    (c : OldRows.Edge (OldRetainedInc (n := n) (by omega)) → ℝ)
    (name : Fin q ≃ OldRows.Name (OldRetainedInc (n := n) (by omega)) O)
    (F : Fin q → M → ℝ) (hF : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i))
    (opt : RetainedOldLineName n → M → ℝ) (ho : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (opt i))
    (hraw : MaterialDeletedSquares (I := I) (fun x i => F i x) opt
      (siteColorBound (2^retainedPlaneExponent n+1)) ((123*n+39)/40))
    (G : OldRows.Vertex (RetainedOldLineName n) (RetainedPlanePoint n) O → M → ℝ)
    (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i))
    (hcor : ∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)).ker ≤ 1)
    (hformal : ∀ x w, (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) = 0 →
      (∀ i ∉ range (oldPointSlot name), w i = 0) → (combination (fun i => OldRows.formalRow c (name i)) w).rank ≤ 2)
    (hshort : ∀ x u v, u ≠ 0 → supportCard u ≤ 3 → (∑ i, u i • intrinsicScalarFirst (I := I) (G i) x) = 0 →
      v ≠ 0 → supportCard v ≤ 3 → (∑ i, v i • intrinsicScalarFirst (I := I) (G i) x) = 0 → ∃ a : ℝ, a ≠ 0 ∧ v = a • u)
    (receiver : Fin q → Fin 2) (disabled : Fin 2 → Set M) (hD : ∀ a, IsClosed (disabled a))
    (hdis : ∀ a b, a ≠ b → Disjoint (disabled a) (disabled b))
    (funding : Fin 2 → Set (Fin q)) (hpoint : ∀ a, Disjoint (funding a) (range (oldPointSlot name)))
    (hpay : ∀ a i, i ∈ funding a → receiver i ≠ a)
    (hcomp : ∀ a x, x ∈ disabled a → LinearIndependent ℝ (fun i : {j : Fin q // j ∉ funding a} => intrinsicScalarSquare (I := I) (F i.val) x))
    (hcolored : HasColoredMaterialSites q (siteColorBound (2^retainedPlaneExponent n+1)) (intrinsicSquareLoss (I := I) F)) :
    let d := siteColorBound (2^retainedPlaneExponent n+1)
    let fb : RetainedOldLineName n := .inl ⟨0,by omega⟩
    let tag (s : RetainedSite n q) := boundedOldTag fb (name (upperSiteLabel s))
    let star := retainedPointStar (n := n) (by omega)
    let r := inverseShifts (O := O) c
    let P := fun x => fiberGram (fun i => atlasFirstSection atlas b (G i) x)
    let Z := intrinsicSquareLoss (I := I) F
    let Vf := fun l => regularRegion r P (fun j => j.1 ≠ l)
    ∃ S₀ : Set (RetainedSite n q → M → ℝ), ∃ L₀ : Set (RetainedOldLineName n → M → ℝ), S₀.Countable ∧ L₀.Countable ∧
      ∃ core allowed : RetainedSite n q → Set M, ∃ η : ℝ, 0 < η ∧
      (∀ s, IsCompact (core s) ∧ IsOpen (allowed s) ∧ core s ⊆ Z ∩ allowed s ∧
        Disjoint (allowed s) (disabled (receiver (upperSiteLabel s)))) ∧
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
          (coupledPhysicalHeld (n := n) foot σ layout sw donor base receiver diag δ code detector harm)
          (physicalOptionalReading (n := n) foot σ opt)
          (fun z i => oldOptionalMask star tag sf (oldDonorSelectors name upperSiteLabel sw) i (foot z.2)) := by
  intro d fb tag star r P Z Vf
  obtain ⟨S₀,L₀,hS,hL,K,U,η,hη,hK,hsep,hcov,hfloor,f,hf,sf,hsf,donor,hdo,sw,hsw,hm⟩ :=
    exists_intrinsic_scalar_sites atlas b htail c name F hF G hG hcor hformal hshort receiver disabled hD hdis
      funding hpoint hpay hcomp hcolored
  refine ⟨S₀,L₀,hS,hL,K,U,η,hη,hK,hsep,hcov,hfloor,f,hf,sf,hsf,donor,hdo,sw,hsw,hm,?_⟩
  intro slot foot hfoot σ hσ hσc diag hdc hdiag δ code detector harm hh
  exact actualWindow_of_retained_cutoffs htail hq name b slot K U (criticalLine r P) Vf f sf donor sw
    (fun x i => F i x) (contMDiff_pi_module_iff.mpr hF) opt ho hraw foot hfoot σ hσ hσc receiver diag
    hdc hdiag δ code detector harm hh hm hsep

end Cutoffs

#print axioms elect_colored_material_squares
#print axioms install_elected_scalar_window

end CriticalEmbedding.Coefficients
