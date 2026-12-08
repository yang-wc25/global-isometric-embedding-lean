import CriticalEmbedding.Coefficients.RewrittenDonorWindow
import CriticalEmbedding.Coefficients.RewrittenPurePoint
import CriticalEmbedding.Coefficients.IntegerMetricElection

/-! The installed site, optional masks, positive metric and arithmetic
data are elected on the same tuple of scalar potentials. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Continuation
open DenseFundedCharacters DenseRewrittenFunding
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ V U M E H Mark : Type*} [Fintype I₀] [Fintype V] [Fintype U] [Fintype Mark] {n p q v h k f : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [CompactSpace M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

def rewrittenList (pos : 0 < n) (name : Fin q ≃ FullPositions n pos I₀)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (v : AllCoordinates n pos U V) (i : Fin q) : M → ℝ :=
  scalar (layout v.2) v.1.2 (characterPhysicalFields v.1.1 (fun j => raw (.inl j))) ρ
    (fun e => raw (.inr (.inl e))) θ (fun a j => raw (.inr (.inr (a,j)))) (name i)

/-- The old flag, bank cutoff, colored cores and the installed selectors
all refer to the original real seed. The core and support conditions
are retained for the protected-copy allocation. -/
structure InstalledRewrittenSites (pos : 0 < n) (name : Fin q ≃ FullPositions n pos I₀)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (v : AllCoordinates n pos U V)
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n q → Set M) (d ds : RetainedSite n q → M → ℝ) (η : ℝ) : Prop where
  donor_mem : d ∈ retainedDonorMenu (M := M) I n q
  selector_mem : ds ∈ retainedDonorMenu (M := M) I n q
  positive : 0 < η
  region : ∀ s, IsCompact (K s) ∧ IsOpen (O s) ∧ K s ⊆ intrinsicSquareLoss (I := I) (rewrittenList pos name raw ρ θ v) ∩ O s ∧
    Disjoint (O s) (tsupport (sw (fundedReceiver name (upperSiteLabel s))))
  separate : ∀ s t, s ≠ t → upperSiteColor s = upperSiteColor t → Disjoint (K s) (K t)
  cover : ∀ x ∈ intrinsicSquareLoss (I := I) (rewrittenList pos name raw ρ θ v),
    ∃ s, ∃ A : Set M, IsOpen A ∧ x ∈ A ∧ intrinsicSquareLoss (I := I) (rewrittenList pos name raw ρ θ v) ∩ A ⊆ K s
  floor : ∀ s x, x ∈ K s → ∀ w : Fin q → ℝ, (∀ i, |w i| ≤ 1) → (∃ j, |w j| = 1) →
    (∑ i, w i • intrinsicScalarSquare (I := I) (rewrittenList pos name raw ρ θ v i) x) = 0 → η ≤ |w (upperSiteLabel s)|
  layout : OldMaskLayout I (retainedPointStar pos)
    (fun s => boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) ((name.trans expandName) (upperSiteLabel s))) K O
    (materialCriticalFlags (I := I) (pointShift v.1.2) (originalFields (characterPhysicalFields v.1.1 (fun j => raw (.inl j)))))
    (fun l => interior {x | sf l x = 1}) (retainedOldMaskLoss n) ρ sf d ds
  detect : physicalDonorCover (I := I) (rewrittenList pos name raw ρ θ v) upperSiteLabel d η

theorem install_donors_on_rewritten_seed (pos : 0 < n) (hsize : 6400*(2048+1) ≤ n)
    (name : Fin q ≃ FullPositions n pos I₀) (A : FiniteJetAtlas I M) (b : Module.Basis (Fin n) ℝ E)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (w : AllCoordinates n pos U V) (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (prog : MaterialFlagProgram (I := I) (pointShift w.1.2) (originalFields (characterPhysicalFields w.1.1 (fun j => raw (.inl j)))) ρ sf)
    (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (tubes : NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw)
    (good : rewrittenRowsGood (I := I) (rewrittenList pos name raw ρ θ w) name (fun a => tsupport (sw a)))
    (pure : PurePointRank (I := I) pos name raw)
    (colored : HasColoredMaterialSites q (siteColorBound (oldDegree n)) (intrinsicSquareLoss (I := I) (rewrittenList pos name raw ρ θ w))) :
    ∃ K O d ds η, InstalledRewrittenSites (I := I) pos name raw w ρ sf θ sw K O d ds η := by
  let Y := EuclideanSpace ℝ (AtlasDirection A n × AtlasDirection A n)
  let F := rewrittenList pos name raw ρ θ w
  let G := characterPhysicalFields w.1.1 (fun i => raw (.inl i))
  have hG (i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun _ => hraw _)
  have hf (i : Fin q) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F i) :=
    (rewrittenScalar_atlasFirstFamily A b (layout w.2) (fun _ : ℝ => w.1.2) (fun _ => continuous_const)
      (fun i _ => G i) (fun i => AtlasFirstFamily.fixed A b _ (hG i)) ρ (fun j => raw (.inr (.inl j))) θ
      (fun a j => raw (.inr (.inr (a,j)))) prog.smooth (fun _ => hraw _) hθ (fun _ _ => hraw _) (name i)).1 0
  let held (x : M) (i : Fin q) : Bundle.Trivial M Y x := atlasSquareSection A b (F i) x
  have hh (i : Fin q) : Continuous (fun x => TotalSpace.mk' Y x (held x i)) :=
    (Bundle.Trivial.homeomorphProd M Y).symm.continuous.comp
      (continuous_id.prodMk (atlasSquareSection_continuous A b (F i) (hf i)))
  have hc (x : M) : Module.finrank ℝ (Fintype.linearCombination ℝ (held x)).ker ≤ 1 := by
    have eq : (Fintype.linearCombination ℝ (held x)).ker =
        (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)).ker := by
      ext u
      simpa only [LinearMap.mem_ker,Fintype.linearCombination_apply] using atlasSquareSection_relation A b F hf x u
    rw [eq]
    exact good.1 x
  let ren := name.trans expandName
  have formal (x : M) (u : Fin q → ℝ) (hz : (∑ i, u i • held x i) = 0)
      (hp : ∀ i ∉ range (oldPointSlot ren), u i = 0) : (combination (fun i => formalRow w.1.2 (ren i)) u).rank ≤ 2 :=
    pure.on_scalar w.1.1 (layout w.2) w.1.2 ρ θ x u ((atlasSquareSection_relation A b F hf x u).mp hz) hp
  have ddis (a a' : Fin 2) (hne : a ≠ a') : Disjoint (tsupport (sw a)) (tsupport (sw a')) := by
    fin_cases a <;> fin_cases a' <;> first | exact (hne rfl).elim | exact tubes.disjoint | exact tubes.disjoint.symm
  have comp (a : Fin 2) (x : M) (hx : x ∈ tsupport (sw a)) :
      LinearIndependent ℝ (fun i : {j : Fin q // j ∉ fundedPositions name a} => held x i.val) := by
    let rows (i : {j : Fin q // j ∉ fundedPositions name a}) : M → ℝ := F i.val
    exact (atlasSquareSection_linearIndependent A b rows (fun i => hf i.val) x).mpr (good.2 a x hx)
  have loss : materialLoss held = intrinsicSquareLoss (I := I) F := atlasSquareSection_loss A b F hf
  have color : HasColoredMaterialSites q (siteColorBound (oldDegree n)) (materialLoss held) := loss.symm ▸ colored
  have pick := installed_sites_on_flag_program_in_menu (S := Y) (B := Bundle.Trivial M Y) (E := E) (H := H)
    (I := I) hsize w.1.2 ren held hh hc formal (fundedReceiver name) (fun a => tsupport (sw a))
    (fun _ => isClosed_tsupport _) ddis (fundedPositions name) (fun a => (fundedPositions_eligible name a).1)
    (fun a => (fundedPositions_eligible name a).2) comp color
  obtain ⟨K,O,η,hη,region,sep,cover,floor,d,hd,ds,hds,installed⟩ := pick (pointShift w.1.2) (originalFields G) ρ sf prog
  refine ⟨K,O,d,ds,η,hd,hds,hη,?_,sep,?_,?_,installed,
    physicalDonorCover_of_cores A b F hf K upperSiteLabel d η installed.donor_core cover floor⟩
  · simpa only [loss] using region
  · simpa only [loss] using cover
  · intro s x hx u hb hu hz
    exact floor s x hx u ⟨hb,hu,(atlasSquareSection_relation A b F hf x u).mpr hz⟩

/-- All numerical tests in this conclusion concern one restored table.
In particular the detected square relation is a relation of the very
same list that is separated from the prescribed metric. -/
structure InstalledIntegerTable (pos : 0 < n) (Cdrop : ℕ)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) {T : Fin 2 → Matrix Mark (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (orig : Fin v ≃ PhysicalVertices n I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (b : Module.Basis (Fin n) ℝ E) (t : Fin p → ℝ)
    (name : Fin q ≃ FullPositions n pos I₀) (ρ : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (d : RetainedSite n q → M → ℝ)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n) : Prop where
  member : IsCandidatePair pos axis T Nmin z m
  direction : DirectedMasterFunding.Good m
  «prefix» : Pass Cdrop pos name orig (Function.Embedding.inl : Original n I₀ V U ↪ _) reserve A coords f₀ b t
    (layout m) z.actualShift (z.integerRead axis)
  rows : rewrittenRowsGood (I := I)
    (restoredScalarList pos axis z m name ρ θ (affineGlobalField A f₀ (coords t))) name (fun a => tsupport (sw a))
  metric : ∀ x, intrinsicPrescribedSeparation g (restoredScalarList pos axis z m name ρ θ (affineGlobalField A f₀ (coords t))) x
  donor : ∃ ζ : ℝ, 0 < ζ ∧ physicalDonorCover (I := I)
    (restoredScalarList pos axis z m name ρ θ (affineGlobalField A f₀ (coords t))) upperSiteLabel d ζ
  graph : ∀ x : M, ∃ center : A.centers, x ∈ (extChartAt I (center : M)).source ∧
    let α := affineRestrictedElementaryReadings A f₀ b (Function.Embedding.inl : Original n I₀ V U ↪ _)
      (Equiv.refl (Fin n)).toEmbedding (center : M) (coords t,extChartAt I (center : M) x)
    ∀ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
      ∀ a ≥ n-2, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a →
      sampledGraphNullity g.val (H₀ * actualSparseColumns (orig.trans channel) (z.integerRead axis) α) ≤
        16*(extendedDegree (oldDegree n)+1)

def InstalledIntegerFiber (pos : 0 < n) (Cdrop : ℕ)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (orig : Fin v ≃ PhysicalVertices n I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (name : Fin q ≃ FullPositions n pos I₀) (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (base : AllCoordinates n pos U V) (t : Fin p → ℝ) : Prop :=
  let raw := affineGlobalField A f₀ (coords t)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := I) (pointShift base.1.2) (originalFields (characterPhysicalFields base.1.1 (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := I) (rewrittenList pos name raw ρ θ base) name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := I) pos name raw base ρ sf θ sw K O d ds η ∧
    ∀ J : Set (AllCoordinates n pos U V), IsOpen J → base ∈ J →
      ∃ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n),
        ((z.normalized axis,z.normalizedShift),m) ∈ J ∧ InstalledIntegerTable pos Cdrop axis orig reserve A coords f₀ b t name ρ θ sw d g z m

/-- Countable selections of all three cutoff families are established
before the common draw. The eligible cores use the actual unscaled
seed. Their chosen masks detect the final integer rows in every later
numerical neighborhood of that same seed. -/
theorem ae_installed_integer_geometry (pos : 0 < n) (htail : 6400*(2048+1) ≤ n) (hq : f+1 = (n-1).choose 2)
    (hg : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n)
    (Cdrop : ℕ) (hpref : (absoluteComplexStallRealFee 0).choose ≤ n) (hreserve : max 36 (4*Cdrop+4) ≤ n)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (orig : Fin v ≃ PhysicalVertices n I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (c : PhysicalShift n pos) (hc : ∀ j, c j ≠ 0)
    (m₀ : MasterChoices n) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) :
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ lib : Set (Fin 2 → M → ℝ), lib.Countable ∧ BankCutoffLibrary (I := I) lib ∧
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n I₀) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), InstalledIntegerFiber pos Cdrop axis T Nmin orig reserve A coords f₀ b name old lib g ((num u,c),m₀) t := by
  let C : ℕ := 6000000000
  let Δ := extendedDegree (oldDegree n)
  let E₀ := Edge (oldIncidence pos)
  let D := Original n I₀ V U
  let inputs : D ↪ D ⊕ Supplies pos := Function.Embedding.inl
  have hcommon : sparseCommonTail C ≤ n := (le_max_left _ _).trans hg
  have hs : (absoluteBoundedSparseGramFee C).choose ≤ n := (le_max_right _ _).trans hg
  have hnL : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n := by
    dsimp [sparseCommonTail] at hcommon
    omega
  have hcap : (absoluteSmallPivotRegisterCapacity C).choose ≤ n := by dsimp [sparseCommonTail] at hcommon; omega
  have hΔ : Δ ≤ C*(Nat.sqrt n+1) := (retained_extendedDegree pos).trans (Nat.mul_le_mul_right _ (by norm_num [C]))
  have hK : 10000*(Δ+1) ≤ selectedRegisterWidth n := ((absoluteSmallPivotRegisterCapacity C).choose_spec n hcap Δ hΔ).trans (min_le_left _ _)
  have hsiz : 2*(4*(Δ+1)) ≤ n := by dsimp [selectedRegisterWidth] at hK; omega
  have hwidth : 2*Fintype.card V ≤ n+1 := by
    have h := Fintype.card_congr axis
    simp only [Fintype.card_sum,Fintype.card_fin] at h
    omega
  let e := (Fintype.equivFin (PhysicalVertices n (I₀ ⊕ E₀))).symm
  let all₁ := Fintype.equivFin (FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ E₀)) n)
  let all₀ := Fintype.equivFin (FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n I₀) n)
  let ord := Fintype.equivFin (D × Fin n)
  obtain ⟨old,hold,lib,hlib,hl,election⟩ := ae_colored_rewritten_seed pos (by omega) hq hwidth hnL hs hsiz e all₁ u₀ v₀
    A coords num f₀ hf b m₀.val.1 m₀.val.2 (fun i j => (m₀.property i j).1) (fun i j => (m₀.property i j).2) c hc name
  have pure := ae_raw_purePoint_rank pos (by omega) hnL hs hsiz hcap e all₁ u₀ v₀ A coords num f₀ hf b name
  have graphs := ae_common_sparse_support_menu C hg all₀ ord (orig.trans channel) u₀ v₀ v₀ Δ hΔ A coords num f₀ hf b inputs
  have integer := DirectedMasterFunding.ae_paid_rewritten_graph_and_prefix_in_menu C Δ Cdrop hpref hreserve pos axis T Nmin name orig
    inputs reserve A coords f₀ hf b
  have metric := ae_restoredMetricFromSeedCutoffs pos (by omega) hq axis T Nmin name old hold lib hlib A coords f₀ hf b g
  refine ⟨old,hold,lib,hlib,hl,?_⟩
  filter_upwards [election,graphs] with u hu hgraph
  intro smallOrig smallPadded
  filter_upwards [hu smallPadded,pure,hgraph smallOrig,integer,metric] with t seed hpure hsp hchoose hmetric
  unfold InstalledIntegerFiber
  intro raw
  let w : AllCoordinates n pos U V := ((num u,c),m₀)
  have hraw (i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff A (coords t) i)
  obtain ⟨ρ,hρ,sf,hsf,prog,θ,hθ,sw,hsw,tubes,good,colored⟩ := seed
  have hθs (a) := (hl.1 θ hθ a).1
  obtain ⟨K,O,d,ds,η,installed⟩ := install_donors_on_rewritten_seed pos htail name A b raw hraw w ρ sf θ sw
    prog hθs tubes good hpure colored
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,installed,?_⟩
  obtain ⟨V₀,hV₀,hbase,keep⟩ := integer_donor_window pos axis T Nmin A b name ρ θ prog.smooth hθs raw hraw w
    upperSiteLabel d η installed.positive installed.detect
  intro J hJ hj
  obtain ⟨z,m,pair,hz,hm,hpass,hrows,hgraphs⟩ := hchoose w ρ (fun e => raw (.inr (.inl e))) θ
    (fun a j => raw (.inr (.inr (a,j)))) prog.smooth (fun _ => hraw _) hθs (fun _ _ => hraw _)
    (fun a => tsupport (sw a)) (fun _ => isClosed_tsupport _) (J ∩ V₀) (hJ.inter hV₀) ⟨hj,hbase⟩ hsp good
  refine ⟨z,m,hz.1,{
    member := pair
    direction := hm
    «prefix» := hpass
    rows := hrows
    metric := ?_
    donor := keep z m hz.2
    graph := hgraphs }⟩
  obtain ⟨i,j,hi,hj⟩ := pair
  rw [hi,hj]
  exact hmetric i j ρ hρ θ hθ c (num u) sf prog (hl.1 θ hθ)

theorem elect_installed_integer_geometry (pos : 0 < n) (htail : 6400*(2048+1) ≤ n) (hq : f+1 = (n-1).choose 2)
    (hg : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n)
    (Cdrop : ℕ) (hpref : (absoluteComplexStallRealFee 0).choose ≤ n) (hreserve : max 36 (4*Cdrop+4) ≤ n)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (orig : Fin v ≃ PhysicalVertices n I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (c : PhysicalShift n pos) (hc : ∀ j, c j ≠ 0)
    (m₀ : MasterChoices n) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (W : Set (CharacterNumbers n U V (Bank n))) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ lib : Set (Fin 2 → M → ℝ), lib.Countable ∧ BankCutoffLibrary (I := I) lib ∧
    ∃ w ∈ W, ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      InstalledIntegerFiber pos Cdrop axis T Nmin orig reserve A coords f₀ b name old lib g ((w,c),m₀) t := by
  obtain ⟨old,ho,lib,hl,hlib,main⟩ := ae_installed_integer_geometry pos htail hq hg Cdrop hpref hreserve
    axis T Nmin u₀ v₀ orig reserve A coords num f₀ hf b c hc m₀ name g
  let C : ℕ := 6000000000
  let Δ := extendedDegree (oldDegree n)
  let K := 10000*(Δ+1)
  let E₀ := Edge (oldIncidence pos)
  let original : Set (CharacterNumbers n U V (Bank n)) :=
    {w | smallNumericalRegisters (J := Free n I₀) K w}
  let padded : Set (CharacterNumbers n U V (Bank n)) :=
    {w | smallNumericalRegisters (J := Free n (I₀ ⊕ E₀)) K w}
  have htail : sparseCommonTail C ≤ n := (le_max_left _ _).trans hg
  have hcap : (absoluteSmallPivotRegisterCapacity C).choose ≤ n := by dsimp [sparseCommonTail] at htail; omega
  have hΔ : Δ ≤ C*(Nat.sqrt n+1) := (retained_extendedDegree pos).trans (Nat.mul_le_mul_right _ (by norm_num [C]))
  have hK : K ≤ selectedRegisterWidth n := ((absoluteSmallPivotRegisterCapacity C).choose_spec n hcap Δ hΔ).trans (min_le_left _ _)
  have enoughU : K ≤ Fintype.card U := hK.trans (by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective u₀ u₀.injective)
  have enoughV : K ≤ Fintype.card V := hK.trans (by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective v₀ v₀.injective)
  let W₀ := W ∩ original
  have originalOpen : IsOpen original := smallNumericalRegisters_open K
  have h₀ : IsOpen W₀ := hW.inter originalOpen
  have hn₀ : W₀.Nonempty := smallNumericalRegisters_in_open
    (O := OldLine n) (U := U) (A := Bank n) (L := V) (B := Bank n) (R := V)
    (J := Free n I₀) K enoughU enoughV enoughV W hW hne
  let W₁ := W₀ ∩ padded
  have paddedOpen : IsOpen padded := smallNumericalRegisters_open K
  have h₁ : IsOpen W₁ := h₀.inter paddedOpen
  have hn₁ : W₁.Nonempty := smallNumericalRegisters_in_open
    (O := OldLine n) (U := U) (A := Bank n) (L := V) (B := Bank n) (R := V)
    (J := Free n (I₀ ⊕ E₀)) K enoughU enoughV enoughV W₀ h₀ hn₀
  obtain ⟨z,hz⟩ := hn₁
  have nh : (num ⁻¹' W₁).Nonempty := ⟨num.symm z,by simpa using hz⟩
  have freq := frequently_ae_mem_iff.mpr (((h₁.preimage num.continuous).measure_pos volume nh).ne')
  obtain ⟨u,hu,hglobal⟩ := (freq.and_eventually main).exists
  exact ⟨old,ho,lib,hl,hlib,num u,hu.1.1,hglobal hu.1.2 hu.2⟩

#print axioms elect_installed_integer_geometry

end CriticalEmbedding.Coefficients.FlagStarRows
