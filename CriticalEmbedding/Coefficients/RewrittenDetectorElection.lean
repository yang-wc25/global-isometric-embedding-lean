import CriticalEmbedding.Coefficients.RewrittenPurePoint
import CriticalEmbedding.Coefficients.RewrittenInstalledElection

/-! One detector for the rewritten scalar row kernel on the full positive
pulse axis. Its chart rows are computed from the affine scalar jets,
including the cutoff derivatives. The short-list family on a zero or
positive branch is used for transversality only. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.RegisteredShort
  Incidence.DetectorElection Incidence.JointDetector Incidence.LargeSupport Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ V U M E H : Type*} [Fintype I₀] [Fintype V] [Fintype U] {n p f q v h k : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- All nonpulse rows have unit diagonal throughout the election. -/
def pulseDiagonal (pulse : Fin q) (s : ℝ) (i : Fin q) : ℝ := if i = pulse then s else 1

theorem pulseDiagonal_pos (pulse : Fin q) {s : ℝ} (hs : 0 < s) (i : Fin q) : 0 < pulseDiagonal pulse s i := by
  by_cases hi : i = pulse <;> simp [pulseDiagonal,hi,hs]

/-- The actual measured matrix in a marked coordinate chart, computed
even outside the baseline rank-loss set. -/
def detectorChartRows {N : Type*} [Fintype N]
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N) (f₀ : N → M → ℝ)
    (center : M) (F : NamedMaterialFamily n (f+1) 0 0 E N E) (t : (Fin p → ℝ) × E) (i : Fin (f+1)) :=
  Funded.covectorSquare (F.firsts t.2 (markedAffineAtlasJets atlas coords f₀ center id t) i)

theorem detectorChartRows_smooth {N : Type*} [Fintype N]
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas N)
    (f₀ : N → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (center : M) (F : NamedMaterialFamily n (f+1) 0 0 E N E) (hfoot : F.host ⊆ (extChartAt I center).target)
    (i : Fin (f+1)) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun z => detectorChartRows atlas coords f₀ center F z i a b) (univ ×ˢ F.host) := by
  let W := (univ : Set (Fin p → ℝ)) ×ˢ F.host
  let jet := markedAffineAtlasJets atlas coords f₀ center id
  have hjet : ContDiffOn ℝ ∞ jet W :=
    (contDiffOn_affineGlobalChartJets atlas f₀ hf (extChartAt I center).symm _
      (isOpen_extChartAt_target (I := I) center) (contMDiffOn_extChartAt_symm center)).comp
      ((coords.contDiff.comp contDiff_fst).contDiffOn.prodMk contDiff_snd.contDiffOn)
      (fun z hz => ⟨mem_univ _,hfoot hz.2⟩)
  have hfirst : ContDiffOn ℝ ∞ (fun z : (Fin p → ℝ) × E => F.firsts z.2 (jet z) i) W := by
    by_cases hi : i ∈ F.unrelated
    · simp only [NamedMaterialFamily.firsts,dif_pos hi]
      exact (contDiff_apply ℝ _ (⟨i,hi⟩ : F.unrelated)).comp_contDiffOn
        ((ordinaryRead F.basis F.names).contDiff.comp_contDiffOn hjet)
    · simp only [NamedMaterialFamily.firsts,dif_neg hi]
      exact (contDiff_apply ℝ _ (⟨i,hi⟩ : {j // j ∉ F.unrelated})).comp_contDiffOn
        (F.otherSmooth.comp (contDiff_snd.contDiffOn.prodMk ((companionRead F.names).contDiff.comp_contDiffOn hjet))
          (fun z hz => ⟨hz.2,mem_univ _⟩))
  exact ((contDiffOn_pi.mp hfirst) a).mul ((contDiffOn_pi.mp hfirst) b)

/-- Equality of the nullspaces with the named global tensor sum. No
assumption concerning a stratum, bank rank or numerical minors is used
to identify the two row systems. -/
theorem detectorChartRows_relation (pos : 0<n) (b : Module.Basis (Fin n) ℝ E) (center : M)
    (num : CharacterNumbers n U V (Bank n)) (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) (hθ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i))
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin p → ℝ) (x : M) (hx : x ∈ (extChartAt I center).source) :
    let cut := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) ρ θ
    let hs (i : Supplies pos) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (cut i) := by cases i <;> first | exact hρ _ | exact hθ _
    let Fam := rewrittenFamily pos b center num layout c name cut hs
    let raw := affineGlobalField atlas f₀ (coords t)
    let G := characterPhysicalFields num (fun i => raw (.inl i))
    let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
    let rows := detectorChartRows atlas coords f₀ center Fam (t,extChartAt I center x)
    ∀ w, combination rows w = 0 ↔ (∑ i, w i • intrinsicScalarSquare (I := I) (F (name i)) x) = 0 := by
  intro cut hs Fam raw G F rows w
  let β := materialChartBasis b hx
  let y := extChartAt I center x
  let jet := markedAffineAtlasJets atlas coords f₀ center id (t,y)
  have hraw j : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j) := (hf j).add (finiteJetField_contMDiff atlas (coords t) j)
  have hG j : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G j) := linearMaterialPotential_smooth _ _ (fun _ => hraw _)
  have hF j : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F j) :=
    (rewrittenScalar_atlasFirstFamily atlas b layout (fun _ : ℝ => c) (fun _ => continuous_const)
      (fun i _ => G i) (fun i => AtlasFirstFamily.fixed atlas b _ (hG i)) ρ (fun s => raw (.inr (.inl s)))
      θ (fun a s => raw (.inr (.inr (a,s)))) hρ (fun _ => hraw _) hθ (fun _ _ => hraw _) j).1 0
  have he (i : Fin (f+1)) (a : Fin n) : Fam.firsts y jet i a = intrinsicScalarFirst (I := I) (F (name i)) x (β a) :=
    (rewrittenFamily_chart_first pos b center num layout c name ρ θ hρ hθ atlas coords f₀ hf t y
      ((extChartAt I center).map_source hx) i a).trans (materialChartBasis_first b hx _ (hF _) a).symm
  let T := ∑ i, w i • intrinsicScalarSquare (I := I) (F (name i)) x
  have entry (a z : Fin n) : combination rows w a z = T (β a) (β z) := by
    change (∑ i, w i • Funded.covectorSquare (Fam.firsts y jet i)) a z = _
    simp only [T,intrinsicScalarSquare,Funded.covectorSquare,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,
      LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.smulRight_apply,smul_eq_mul,he,mul_assoc] <;> rfl
  constructor
  · intro h
    apply β.ext
    intro a
    apply β.ext
    intro z
    exact (entry a z).symm.trans (congrFun (congrFun h a) z)
  · intro h
    change T = 0 at h
    ext a z
    exact (entry a z).trans (by rw [h]; rfl)

/-- The material detector records the actual sums at the two receiver
banks for every nonzero relation and every positive pulse value. -/
def DetectsScalarRows (I : ModelWithCorners ℝ E H) (F : Fin q → M → ℝ) (receiver : Fin q → Fin 2)
    (pulse : Fin q) (amp : Fin q → M → ℝ) {m : ℕ} (code : Fin q → Fin m → ℝ) : Prop :=
  ∀ x s, 0<s → ∀ w : Fin q → ℝ, w ≠ 0 →
    (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) = 0 →
    ∃ a : Fin 2, aggregate receiver (pulseDiagonal pulse s) (fun i => amp i x) code w a ≠ 0

/-- A detector pivot for an arbitrary nonzero tensor relation. The
installed floor needs to be checked only for normalized relations. -/
theorem donorCover_pivot {S : Type*} [Fintype S]
    {F : Fin q → M → ℝ} {target : S → Fin q} {χ : S → M → ℝ} {η : ℝ} (hη : 0<η)
    (hχ : ∀ s x, 0 ≤ χ s x) (cover : physicalDonorCover (I := I) F target χ η)
    (x : M) (w : Fin q → ℝ) (hn : w ≠ 0)
    (hz : (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) = 0) :
    ∃ i, w i * siteAmplitude target χ i x ≠ 0 := by
  obtain ⟨a,ha⟩ : ∃ a, w a ≠ 0 := by simpa only [Function.ne_iff,Pi.zero_apply] using hn
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q)) (fun i => |w i|) ⟨a,Finset.mem_univ _⟩
  have hpos : 0 < |w j| := (abs_pos.mpr ha).trans_le (hj a (Finset.mem_univ _))
  let u (i : Fin q) := |w j|⁻¹ * w i
  have hu (i) : |u i| = |w i| / |w j| := by simp only [u,abs_mul,abs_of_pos (inv_pos.mpr hpos),div_eq_inv_mul]
  have hsum : (∑ i, u i • intrinsicScalarSquare (I := I) (F i) x) = 0 := by
    simp only [u,mul_smul,← Finset.smul_sum,hz,smul_zero]
  obtain ⟨s,hcore,hfloor⟩ := cover x u (fun i => by rw [hu,div_le_one hpos]; exact hj i (Finset.mem_univ _))
    ⟨j,by rw [hu,div_self hpos.ne']⟩ hsum
  have hi : w (target s) ≠ 0 := by
    intro h
    apply (abs_pos.mp (hη.trans_le hfloor))
    simp [u,h]
  have hs := site_le_siteAmplitude target χ hχ s x
  have hone : χ s x = 1 := (interior_subset (s := {y : M | χ s y = 1})) hcore
  exact ⟨target s,mul_ne_zero hi ((zero_lt_one.trans_le (hone ▸ hs)).ne')⟩

section Pattern

variable {S : Type*} [Fintype S]

/-- For one open activation pattern the actual pulse contributes one
real mark. The only normalized kernel coordinates belong to the short
list; no material eigenline or parameterized defect is postulated. -/
theorem ae_detector_branch (pos : 0<n) (atlas : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n)) (c : Edge (oldIncidence pos) → ℝ)
    (name : Fin (f+1) ≃ FullPositions n pos I₀) (w : CharacterNumbers n U V (Bank n))
    (hw : smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (siteColorBound (oldDegree n)) w)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i))
    (hθ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ i)) (center : M) (o : Option (OldLine n)) (d : Fin 2 → Prop)
    (target : S → Fin (f+1)) (χ : S → M → ℝ) (hχ : ∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (χ s))
    (recv : Fin (f+1) → Fin 2) (pulse : Fin (f+1)) :
    let cut := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) ρ θ
    let hs (i : Supplies pos) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (cut i) := by cases i <;> first | exact hρ _ | exact hθ _
    let Fam := rewrittenFamily pos b center w layout c name cut hs
    let dom := rewriteOpen (I := I) center (activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o d) cut
    let plane := patternPlane pos atlas coords f₀ b e layout c w ρ θ center o d
    let rows := detectorChartRows atlas coords f₀ center Fam
    ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ᵐ code ∂(volume : Measure (Fin ((f+1)*colors n) → ℝ)),
      ∀ (y : E) (s : ℝ), y ∈ dom → 0<s → BaselineCorankAtMostOne (rows (t,y)) →
      (∀ z, z ≠ 0 → combination (rows (t,y)) z = 0 → ShortWitness (siteColorBound (oldDegree n)) (plane (t,y)) ∧
        ∃ i, z i * siteAmplitude target χ i ((extChartAt I center).symm y) ≠ 0) →
      DetectsRelations (rows (t,y)) recv (pulseDiagonal pulse s)
        (fun i => siteAmplitude target χ i ((extChartAt I center).symm y)) (rowCode code) := by
  intro cut hs Fam dom plane rows
  let π (z : (Fin p → ℝ) × E × ℝ) := (z.1,z.2.1)
  let W := (univ : Set (Fin p → ℝ)) ×ˢ (dom ×ˢ Ioi (0:ℝ))
  let amp (z : (Fin p → ℝ) × E × ℝ) (i : Fin (f+1)) := siteAmplitude target χ i ((extChartAt I center).symm z.2.1)
  let D (z : (Fin p → ℝ) × E × ℝ) := pulseDiagonal pulse z.2.2
  have reg := patternPlane_regular pos atlas coords f₀ hf b e layout c w hw ρ θ hρ hθ center o d
  have hopen : IsOpen W := isOpen_univ.prod (reg.1.prod isOpen_Ioi)
  have hπ : ContDiff ℝ ∞ π := by dsimp [π]; fun_prop
  have hmap : MapsTo π W (univ ×ˢ dom) := fun z hz => ⟨mem_univ _,hz.2.1⟩
  have hreg : ShortListRegular W (plane ∘ π) (siteColorBound (oldDegree n)) := by
    refine ⟨reg.2.1.comp hπ.contDiffOn hmap,?_⟩
    intro a ha ix z hz
    exact reg.2.2 a ha ix (π z) (hmap hz)
  have hrows i a b' : ContDiffOn ℝ ∞ (fun z => rows (π z) i a b') W :=
    (detectorChartRows_smooth atlas coords f₀ hf center Fam (fun _ hx => hx) i a b').comp hπ.contDiffOn
      (fun z hz => ⟨mem_univ _,hz.2.1.1⟩)
  have hy : ContDiff ℝ ∞ (fun z : (Fin p → ℝ) × E × ℝ => z.2.1) := by fun_prop
  have hgain i : ContDiffOn ℝ ∞ (fun z => amp z i / D z i) W := by
    have ham := (((siteAmplitude_contMDiff (I := I) target χ hχ i).comp_contMDiffOn
      (contMDiffOn_extChartAt_symm center)).contDiffOn).comp hy.contDiffOn (fun z (hz : z ∈ W) => hz.2.1.1)
    have hD : ContDiff ℝ ∞ (fun z : (Fin p → ℝ) × E × ℝ => D z i) := by
      by_cases hi : i = pulse
      · simp only [D,pulseDiagonal,if_pos hi]; fun_prop
      · simp only [D,pulseDiagonal,if_neg hi]; exact contDiff_const
    exact ham.div hD.contDiffOn (fun z hz => (pulseDiagonal_pos pulse hz.2.2 i).ne')
  have hfee : Module.finrank ℝ (E × ℝ) + (siteColorBound (oldDegree n)-1) < n+colors n := by
    rw [Module.finrank_prod,Module.finrank_self,(Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)]
    unfold colors codeDimension
    omega
  have el := ae_ae_detects_short_witness W hopen (plane ∘ π) _ hreg (fun z => rows (π z)) hrows recv D amp hgain hfee
  filter_upwards [el] with t ht
  filter_upwards [ht] with code hc
  intro y s hy hs₀ hcor hmarks
  exact hc (y,s) ⟨mem_univ _,hy,hs₀⟩ hcor (pulseDiagonal_pos pulse hs₀) hmarks

/-- Work on every branch of every member of a countable library. The
geometric program, eligible masks and cores may be selected after the
original raw tuple. At that point the detector still ranges over a
full-measure subset of its original Euclidean space. -/
theorem ae_program_detector {J : Type*} [Countable J] (pos : 0<n) (hn : 12 ≤ n)
    (hq : f+1 = (n-1).choose 2)
    (hnL : max 600 (max (inertiaSquareRootReserve 6000000000).choose (largeProjectedSparseRealBill 6000000000).choose) ≤ n)
    (hnS : (absoluteBoundedSparseGramFee 6000000000).choose ≤ n) (hsize : 2*(4*(extendedDegree (oldDegree n)+1)) ≤ n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (idx : FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ Edge (oldIncidence pos))) n ≃ Fin k)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ i, c i ≠ 0) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (ρ : J → OldLine n → M → ℝ) (θ : J → Fin 2 → M → ℝ) (χ : J → S → M → ℝ)
    (hρ : ∀ j i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ j i)) (hθ : ∀ j i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ j i))
    (hnθ : ∀ j a x, 0 ≤ θ j a x) (hχ : ∀ j s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (χ j s)) (hnχ : ∀ j s x, 0 ≤ χ j s x)
    (target : S → Fin (f+1)) (recv : Fin (f+1) → Fin 2) (pulse : Fin (f+1)) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ᵐ code ∂(volume : Measure (Fin ((f+1)*colors n) → ℝ)),
        let raw := affineGlobalField atlas f₀ (coords t)
        let G := characterPhysicalFields (num u) (fun i => raw (.inl i))
        let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
        ∀ j : J, ∀ sf, MaterialFlagProgram (I := I) (pointShift c) (originalFields G) (ρ j) sf →
        (∀ a x, θ j a x = 0 → x ∉ intrinsicBankLoss (I := I) pos raw a) →
        let F := fun i => scalar layout c G (ρ j) (fun z => raw (.inr (.inl z))) (θ j)
          (fun a z => raw (.inr (.inr (a,z)))) (name i)
        (∀ x, Module.finrank ℝ (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)).ker ≤ 1) →
        ∀ η, 0<η → physicalDonorCover (I := I) F target (χ j) η →
          DetectsScalarRows I F recv pulse (siteAmplitude target (χ j)) (rowCode code) := by
  let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  have short := ae_menu_short_witness pos hn hq hnL hnS hsize e idx u₀ v₀ atlas coords num f₀ hf b
    l r hl hr c hc name ρ θ hρ hθ hnθ
  filter_upwards [short] with u hu
  intro hw
  have hlow : smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (siteColorBound (oldDegree n)) (num u) :=
    fun s hs => hw s (by rw [extendedDegree_formula]; unfold siteColorBound at hs; omega)
  let T := (J × atlas.centers) × Option (OldLine n) × (Fin 2 → Bool)
  have branch (z : T) := ae_detector_branch pos atlas coords f₀ hf b e layout c name (num u) hlow
    (ρ z.1.1) (θ z.1.1) (hρ z.1.1) (hθ z.1.1) (z.1.2 : M) z.2.1 (fun a => z.2.2 a = true)
    target (χ z.1.1) (hχ z.1.1) recv pulse
  filter_upwards [hu hw,ae_all_iff.mpr branch] with t hshort hcodes
  filter_upwards [ae_all_iff.mpr hcodes] with code hall
  intro raw G layout' j sf prog hbank F hcor η hη cover x s hs z hn hz
  obtain ⟨center,hx,_⟩ := atlas.covers x
  let y := extChartAt I (center : M) x
  let cut := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) (ρ j) (θ j)
  have hcut (i : Supplies pos) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (cut i) := by cases i <;> first | exact hρ _ _ | exact hθ _ _
  let Fam := rewrittenFamily pos b (center : M) (num u) layout c name cut hcut
  let rows := detectorChartRows atlas coords f₀ (center : M) Fam (t,y)
  let o := activeLine (ρ j) x
  let d (a : Fin 2) := decide (θ j a x ≠ 0)
  let key : T := ((j,center),o,d)
  have hpattern : (fun a => d a = true) = (fun a => θ j a x ≠ 0) := by funext a; simp [d]
  have hy : y ∈ rewriteOpen (I := I) (center : M) (activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n)
      o (fun a => d a = true)) cut := by
    rw [hpattern]
    exact activeSupply_at (ρ j) (θ j) (hnθ j) (center : M) x hx
  have same (v : Fin (f+1) → ℝ) : combination rows v = 0 ↔
      (∑ i, v i • intrinsicScalarSquare (I := I) (F i) x) = 0 :=
    detectorChartRows_relation pos b (center : M) (num u) layout c name (ρ j) (θ j) (hρ j) (hθ j) atlas coords f₀ hf t x hx v
  have hker : (combinationLinearMap rows).ker = (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)).ker := by
    ext v
    change combination rows v = 0 ↔ _
    simpa only [LinearMap.mem_ker,Fintype.linearCombination_apply] using same v
  have hbase : BaselineCorankAtMostOne rows := by unfold BaselineCorankAtMostOne; rw [hker]; exact hcor x
  have h := hall key y s hy hs hbase (by
    intro a hne ha
    have hrel := (same a).mp ha
    have H := hshort j sf prog center x hx (fun i hi => hbank i x hi) ⟨a,hne,hrel⟩
    change ShortWitness _ (patternPlane pos atlas coords f₀ b e layout c (num u) (ρ j) (θ j)
      (center : M) o (fun a => d a = true) (t,y)) ∧ _
    refine ⟨by rwa [hpattern],?_⟩
    simpa only [key,y,(extChartAt I (center : M)).left_inv hx] using donorCover_pivot hη (hnχ j) cover x a hne hrel)
  simpa only [key,y,(extChartAt I (center : M)).left_inv hx] using h.2 z hn ((same z).mpr hz)

end Pattern

open DenseRewrittenFunding

/-- Specialize to the very cutoff menu used to elect the installed sites.
The row labels, receivers and positive plateaus come from the fitted
geometry, and the old and bank cutoffs may be selected from their
countable libraries after the raw draw. -/
theorem ae_installed_detector [CompactSpace M] (pos : 0<n) (hn : 12 ≤ n) (hq : f+1 = (n-1).choose 2)
    (hnL : max 600 (max (inertiaSquareRootReserve 6000000000).choose (largeProjectedSparseRealBill 6000000000).choose) ≤ n)
    (hnS : (absoluteBoundedSparseGramFee 6000000000).choose ≤ n) (hsize : 2*(4*(extendedDegree (oldDegree n)+1)) ≤ n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (idx : FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ Edge (oldIncidence pos))) n ≃ Fin k)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (c : PhysicalShift n pos) (hc : ∀ i, c i ≠ 0)
    (m₀ : MasterChoices n) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (old : Set (OldLine n → M → ℝ)) (ho : old.Countable)
    (bank : Set (Fin 2 → M → ℝ)) (hb : bank.Countable) (lib : BankCutoffLibrary (I := I) bank) (pulse : Fin (f+1)) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ᵐ code ∂(volume : Measure (Fin ((f+1)*colors n) → ℝ)),
        let raw := affineGlobalField A f₀ (coords t)
        let base : AllCoordinates n pos U V := ((num u,c),m₀)
        ∀ ρ ∈ old, ∀ sf, MaterialFlagProgram (I := I) (pointShift c)
          (originalFields (characterPhysicalFields (num u) (fun j => raw (.inl j)))) ρ sf →
        ∀ θ ∈ bank, ∀ sw, NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw →
        let F := rewrittenList pos name raw ρ θ base
        rewrittenRowsGood (I := I) F name (fun a => tsupport (sw a)) →
        ∀ K O d ds η, InstalledRewrittenSites (I := I) pos name raw base ρ sf θ sw K O d ds η →
          DetectsScalarRows I F (fundedReceiver name) pulse (siteAmplitude upperSiteLabel d) (rowCode code) := by
  let X := {ρ : OldLine n → M → ℝ | ρ ∈ old ∧ ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ a)}
  let D := {d : RetainedSite n (f+1) → M → ℝ | d ∈ retainedDonorMenu (M := M) I n (f+1) ∧
    (∀ s, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d s)) ∧ ∀ s x, 0 ≤ d s x}
  letI : Countable X := (ho.mono (fun _ hx => hx.1)).to_subtype
  letI : Countable bank := hb.to_subtype
  letI : Countable D := ((retainedDonorMenu_countable (M := M) I n (f+1)).mono (fun _ hx => hx.1)).to_subtype
  let J := X × bank × D
  have el := ae_program_detector (J := J) pos hn hq hnL hnS hsize e idx u₀ v₀ A coords num f₀ hf b
    m₀.val.1 m₀.val.2 (fun a j => (m₀.property a j).1) (fun a j => (m₀.property a j).2) c hc name
    (fun j => j.1.val) (fun j => j.2.1.val) (fun j => j.2.2.val)
    (fun j => j.1.property.2) (fun j a => (lib.1 _ j.2.1.property a).1)
    (fun j a x => ((lib.1 _ j.2.1.property a).2 ⟨x,rfl⟩).1) (fun j => j.2.2.property.2.1)
    (fun j => j.2.2.property.2.2) upperSiteLabel (fundedReceiver name) pulse
  filter_upwards [el] with u hu
  intro hw
  filter_upwards [hu hw] with t ht
  filter_upwards [ht] with code hcode
  intro raw base ρ hρ sf prog θ hθ sw tubes F good K O d ds η sites
  let j : J := (⟨ρ,hρ,prog.smooth⟩,⟨θ,hθ⟩,⟨d,sites.donor_mem,sites.layout.donor_smooth,
    fun s x => (sites.layout.donor_range s ⟨x,rfl⟩).1⟩)
  exact hcode j sf prog (fun a x haz hk => zero_ne_one (haz.symm.trans
    ((interior_subset (s := {y : M | θ a y = 1})) (tubes.core a hk))))
    good.1 η sites.positive sites.detect

#print axioms ae_detector_branch
#print axioms ae_installed_detector

end CriticalEmbedding.Coefficients.FlagStarRows
