import CriticalEmbedding.Coefficients.InstalledPaidWindow

/-! The duplicate-copy exclusion on the installed rewrite program and
the smooth funding partitions on the actual closed selector supports. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.RegisteredShort
  Incidence.JointDetector Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ V U M E H : Type*} [Fintype I₀] [Fintype V] [Fintype U] {n p q v h k f : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- At each supported seed point every enabled bank carries at most one
private paid group of a scalar relation. The numerical choice precedes
the raw draw and every candidate cutoff pair is tested on the same draw. -/
theorem ae_menu_single_paid_group {J : Type*} [Countable J]
    (pos : 0<n) (hn : 12 ≤ n) (hq : f+1 = (n-1).choose 2)
    (hnL : max 600 (max (inertiaSquareRootReserve 6000000000).choose
      (largeProjectedSparseRealBill 6000000000).choose) ≤ n)
    (hnS : (absoluteBoundedSparseGramFee 6000000000).choose ≤ n) (hsize : 2*(4*(extendedDegree (oldDegree n)+1)) ≤ n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (idx : FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ Edge (oldIncidence pos))) n ≃ Fin k)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ i, c i ≠ 0) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (ρ : J → OldLine n → M → ℝ) (θ : J → Fin 2 → M → ℝ)
    (hρ : ∀ j a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ j a)) (hθ : ∀ j a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ j a))
    (hnn : ∀ j a x, 0 ≤ θ j a x) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
        let raw := affineGlobalField atlas f₀ (coords t)
        let G := characterPhysicalFields (num u) (fun i => raw (.inl i))
        let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
        ∀ j : J, ∀ sf, MaterialFlagProgram (I := I) (pointShift c) (originalFields G) (ρ j) sf →
        ∀ center : atlas.centers, ∀ x (hx : x ∈ (extChartAt I (center : M)).source),
          (∀ a, θ j a x = 0 → x ∉ intrinsicBankLoss (I := I) pos raw a) →
          let F := scalar layout c G (ρ j) (fun z => raw (.inr (.inl z))) (θ j) (fun a z => raw (.inr (.inr (a,z))))
          ∀ z : Fin (f+1) → ℝ, z ≠ 0 → (∑ i, z i • intrinsicScalarSquare (I := I) (F (name i)) x) = 0 →
            ∀ a, θ j a x = 0 → ActualCopies.OnePaidGroup (fun j => z (name.symm (.inr (a,j)))) := by
  classical
  let K := J × Option (OldLine n) × (Fin 2 → Bool)
  let act (k : K) := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) k.2.1 (fun a => k.2.2 a = true)
  let cut (k : K) := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) (ρ k.1) (θ k.1)
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  let g := physicalWeights (I₀ := I₀) (V := V) (U := U) (n := n)
  let Δ := extendedDegree (oldDegree n)
  have hΔ : Δ ≤ 6000000000*(Nat.sqrt n+1) := (retained_extendedDegree pos).trans (Nat.mul_le_mul_right _ (by norm_num))
  have hcut (k : K) (i : Supplies pos) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (cut k i) := by
    cases i <;> first | exact hρ _ _ | exact hθ _ _
  have main := ae_joint_rewritten_sparse_sections 6000000000 hnL hnS Δ hΔ hsize idx (e.trans channel)
    u₀ v₀ v₀ atlas coords num f₀ hf b names act (fun _ => slotBase layout c g)
    (fun _ i => slotBase_smooth layout c g physicalWeights_smooth i) cut hcut
  filter_upwards [main] with u hu
  intro hw
  have long (j : J) := ae_rewritten_long pos (by omega) hq b (num u) layout c name (ρ j) (θ j)
    (hρ j) (hθ j) atlas coords f₀ hf
  filter_upwards [hu hw,ae_all_iff.mpr long] with t hrank hlonge
  intro raw G layout' j sf prog center x hx hbank F
  let o := activeLine (ρ j) x
  let en a := θ j a x = 0
  let k : K := (j,o,fun a => decide (¬ en a))
  have ha : act k = activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) o (fun a => ¬ en a) := by
    funext i
    rcases i with z | z
    · rfl
    · simp [act,k,activeSupply]
  have hy : extChartAt I (center : M) x ∈ rewriteOpen (I := I) (center : M) (act k) (cut k) := by
    rw [ha]
    exact activeSupply_at (ρ j) (θ j) (hnn j) (center : M) x hx
  let atoms := effectiveAtoms layout c (g (num u)) (ρ j) (θ j) (act k) raw
  let fields := characterPhysicalFields (num u) (fun j => atoms (names j))
  let P := basisFirstMatrix (materialChartBasis b hx) (fun i => intrinsicScalarFirst (I := I) (fields i) x)
  have h := hrank k center _ hy
  have he := physical_effective_table pos atlas coords f₀ hf layout c (num u) (ρ j) (θ j)
    (hρ j) (hθ j) (act k) (center : M) t x hx b e
  dsimp only at h
  rw [he] at h
  have tests := reduced_sections (by omega) pos e l r hl hr en c hc name o P h.1 h.2
  let α := rawAt atlas coords f₀ b (Function.Embedding.inl : Original n I₀ V U ↪ _) (center : M) (t,extChartAt I (center : M) x)
  have basic (a : Fin 2) (ha : en a) : (Matrix.of fun k (i : V) => α (basicInput n I₀ U a i) k).rank = Fintype.card V := by
    have h := (bankLoss_chart_iff pos atlas coords f₀ hf b (center : M) x hx t a).not.mp (hbank a ha)
    exact le_antisymm (Matrix.rank_le_card_width _) (le_of_not_gt h)
  exact (material_corank_and_paid_group_at pos (by omega) l r hl hr c hc name (num u) hw (ρ j) sf (θ j)
    (hθ j) (hnn j) atlas coords f₀ hf b (center : M) t x hx prog (by
      simpa only [programRowTests,P,fields,atoms,ha] using tests) (hlonge j x)
    (by
      intro hzero
      change (Matrix.of fun k (i : V) => α (.inl i) k).rank = Fintype.card V
      simpa [basicInput] using! (basic 0 hzero))
    (by
      intro hzero
      change (Matrix.of fun k (i : V) => α (.inr (.inl i)) k).rank = Fintype.card V
      simpa [basicInput] using! (basic 1 hzero))).2

open DenseRewrittenFunding DenseFundedCharacters Incidence.ActualCopies

variable [CompactSpace M]

/-- M2 concerns the original labeled cores. One normalized relation
at their common point detects both purportedly weak copies. The genuine
enabled-bank classification rules this out even for repeated targets. -/
theorem InstalledRewrittenSites.protected_cores (pos : 0 < n) (name : Fin q ≃ FullPositions n pos I₀)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (w : AllCoordinates n pos U V)
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n q → Set M) (d ds : RetainedSite n q → M → ℝ) (η : ℝ)
    (installed : InstalledRewrittenSites (I := I) pos name raw w ρ sf θ sw K O d ds η)
    (tubes : NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw)
    (group : ∀ x (u : Fin q → ℝ), u ≠ 0 →
      (∑ i, u i • intrinsicScalarSquare (I := I) (rewrittenList pos name raw ρ θ w i) x) = 0 →
      ∀ a, θ a x = 0 → OnePaidGroup (fun j => u (name.symm (.inr (a,j))))) :
    ProtectedCopies (typeSites K upperSiteLabel (fundedReceiver name)) Prod.fst (weakSites K upperSiteLabel name) := by
  intro g
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨⟨s,hx,hs⟩,⟨s₀,h₀,hn₀⟩⟩,⟨s₁,h₁,hn₁⟩⟩
  have hθ : θ g.1 x = 0 := hs ▸ installed_receiver_zero pos name raw w ρ sf θ sw K O d ds η installed tubes s x
    (subset_tsupport _ ((interior_subset (installed.layout.donor_core s hx)).trans_ne one_ne_zero))
  obtain ⟨u,hne,hz⟩ := ((installed.region s).2.2.1 hx).1
  obtain ⟨a,ha⟩ : ∃ a, u a ≠ 0 := by simpa only [Function.ne_iff,Pi.zero_apply] using hne
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin q)) (fun i => |u i|) ⟨a,Finset.mem_univ _⟩
  have hpos : 0 < |u j| := (abs_pos.mpr ha).trans_le (hj a (Finset.mem_univ _))
  let v (i : Fin q) := |u j|⁻¹ * u i
  have hv (i) : |v i| = |u i| / |u j| := by simp only [v,abs_mul,abs_of_pos (inv_pos.mpr hpos),div_eq_inv_mul]
  have hvz : (∑ i, v i • intrinsicScalarSquare (I := I) (rewrittenList pos name raw ρ θ w i) x) = 0 := by
    simp only [v,mul_smul,← Finset.smul_sum,hz,smul_zero]
  have detect (k : RetainedSite n q) (hk : x ∈ K k) : u (upperSiteLabel k) ≠ 0 := by
    have hfloor := installed.floor k x hk v (fun i => by rw [hv,div_le_one hpos]; exact hj i (Finset.mem_univ _))
      ⟨j,by rw [hv,div_self hpos.ne']⟩ hvz
    intro he
    exact (abs_pos.mp (installed.positive.trans_le hfloor)) (by simp [v,he])
  exact distinct_copy_exclusion name u g (group x u hne hz g.1 hθ) _ _ hn₀ hn₁ (detect s₀ h₀) (detect s₁ h₁)

/-- This property depends only on the installed closed supports, so
all subsequent numerical elections retain it without any new rank test. -/
def ClosedCopyPrograms {pos : 0<n} (name : Fin q ≃ FullPositions n pos I₀) (K : RetainedSite n q → Set M)
    (d ds : RetainedSite n q → M → ℝ) : Prop :=
  ProtectedCopies (typeSites K upperSiteLabel (fundedReceiver name)) Prod.fst (weakSites K upperSiteLabel name) ∧
  ProtectedCopies (typeSites (fun s => tsupport (d s)) upperSiteLabel (fundedReceiver name)) Prod.fst
    (weakSites (fun s => tsupport (d s)) upperSiteLabel name) ∧
  ProtectedCopies (typeSites (fun s => tsupport (ds s)) upperSiteLabel (fundedReceiver name)) Prod.fst
    (weakSites (fun s => tsupport (ds s)) upperSiteLabel name)

theorem InstalledRewrittenSites.closed_copy_programs (pos : 0 < n) (name : Fin q ≃ FullPositions n pos I₀)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (w : AllCoordinates n pos U V)
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n q → Set M) (d ds : RetainedSite n q → M → ℝ) (η : ℝ)
    (installed : InstalledRewrittenSites (I := I) pos name raw w ρ sf θ sw K O d ds η)
    (tubes : NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw)
    (group : ∀ x (u : Fin q → ℝ), u ≠ 0 →
      (∑ i, u i • intrinsicScalarSquare (I := I) (rewrittenList pos name raw ρ θ w i) x) = 0 →
      ∀ a, θ a x = 0 → OnePaidGroup (fun j => u (name.symm (.inr (a,j))))) :
    ClosedCopyPrograms (M := M) name K d ds := by
  have hk := installed.protected_cores pos name raw w ρ sf θ sw K O d ds η tubes group
  exact ⟨hk,protected_tsupport name K d _ _ (fun f => (installed.layout.donor_incidence f).mpr) hk,
    protected_tsupport name K ds _ _ (fun f => (installed.layout.selector_incidence f).mpr) hk⟩

/-- A single partition for each original duplicate group is available
for every slow coefficient with the matching receiving support. -/
theorem ClosedCopyPrograms.partitions {pos : 0<n} (name : Fin q ≃ FullPositions n pos I₀)
    (K : RetainedSite n q → Set M) (d ds : RetainedSite n q → M → ℝ) (hp : ClosedCopyPrograms name K d ds) :
    let W := fun s => tsupport (ds s)
    ∃ ψ : (g : DuplicateGroup (Primary (count n) × Fin (colors n)) (PairIndex (count n))) →
        SmoothPartitionOfUnity (Fin 2) I M (typeSites W upperSiteLabel (fundedReceiver name) g.1),
      ∀ g, (ψ g).IsSubordinate (goodCopy W upperSiteLabel name g) ∧
        ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ,ℝ) ∞ f → support f ⊆ typeSites W upperSiteLabel (fundedReceiver name) g.1 →
          (∀ b, ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => ψ g b x • f x) ∧
            tsupport (fun x => ψ g b x • f x) ⊆ goodCopy W upperSiteLabel name g b) ∧
          (∀ x, ∑ b, ψ g b x • f x = f x) ∧
          ∀ (slot : Fin 2 → Fin q), (∀ b, copyOf (name (slot b)) = some (g,b)) → ∀ C : ℝ,
            (∀ x, ∑ b, donorStrength ds upperSiteLabel C (slot b) x • (ψ g b x • f x) = C • f x) ∧
            ∀ b x, (mvfderiv I (donorStrength ds upperSiteLabel C (slot b)) x).smulRight (ψ g b x • f x) = 0 := by
  intro W
  obtain ⟨ψ,good⟩ := exists_protected_partitions (J := I) (F := ℝ) W (fun _ => isClosed_tsupport _)
    upperSiteLabel name (fundedReceiver name) hp.2.2
  refine ⟨ψ,fun g => ⟨(good g).1,?_⟩⟩
  intro f hf hsup
  obtain ⟨pieces,hsum,full⟩ := (good g).2 f hf hsup
  exact ⟨pieces,hsum,fun slot hslot C => full (fun b => donorStrength ds upperSiteLabel C (slot b)) C
    (fun b x hx => donorStrength_on_good ds upperSiteLabel name C g b (slot b) (hslot b) x hx)⟩

/-- Every installed core/selector layout from the originally fixed old and bank menus
satisfies M2 for the same raw draw as the numerical and detector elections. -/
theorem ae_installed_closed_copies
    (pos : 0<n) (hn : 12 ≤ n) (hq : f+1 = (n-1).choose 2)
    (hnL : max 600 (max (inertiaSquareRootReserve 6000000000).choose
      (largeProjectedSparseRealBill 6000000000).choose) ≤ n)
    (hnS : (absoluteBoundedSparseGramFee 6000000000).choose ≤ n) (hsize : 2*(4*(extendedDegree (oldDegree n)+1)) ≤ n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (idx : FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ Edge (oldIncidence pos))) n ≃ Fin k)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ i, c i ≠ 0) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (old : Set (OldLine n → M → ℝ)) (hold : old.Countable) (lib : Set (Fin 2 → M → ℝ))
    (hcLib : lib.Countable) (hlib : BankCutoffLibrary (I := I) lib) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
        let raw := affineGlobalField atlas f₀ (coords t)
        let G := characterPhysicalFields (num u) (fun i => raw (.inl i))
        let m₀ : MasterChoices n := ⟨(l,r),fun a j => ⟨hl a j,hr a j⟩⟩
        ∀ ρ ∈ old, ∀ sf, MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf →
        ∀ θ ∈ lib, ∀ sw, NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw →
        ∀ K O d ds η, InstalledRewrittenSites (I := I) pos name raw ((num u,c),m₀) ρ sf θ sw K O d ds η →
          ClosedCopyPrograms name K d ds := by
  let S := {ρ : OldLine n → M → ℝ | ρ ∈ old ∧ ∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)}
  letI : Countable S := (hold.mono (fun _ h => h.1)).to_subtype
  letI : Countable lib := hcLib.to_subtype
  let J := S × lib
  let first (j : J) := j.1.val
  let second (j : J) := j.2.val
  have hfirst (j : J) := j.1.property.2
  have hsecond (j : J) a := (hlib.1 _ j.2.property a).1
  have hnonneg (j : J) a x := ((hlib.1 _ j.2.property a).2 (mem_range_self x)).1
  have group := ae_menu_single_paid_group pos hn hq hnL hnS hsize e idx u₀ v₀ atlas coords num f₀ hf b
    l r hl hr c hc name first second hfirst hsecond hnonneg
  filter_upwards [group] with u hu
  intro hsmall
  filter_upwards [hu hsmall] with t ht
  intro raw G m₀ ρ hρ sf prog θ hθ sw tubes K O d ds η installed
  let j : J := (⟨ρ,hρ,prog.smooth⟩,⟨θ,hθ⟩)
  apply installed.closed_copy_programs pos name raw ((num u,c),m₀) ρ sf θ sw K O d ds η tubes
  intro x v hne hz a hzero
  obtain ⟨z,hx,_⟩ := atlas.covers x
  have bank (c : Fin 2) (hc : second j c x = 0) : x ∉ intrinsicBankLoss (I := I) pos raw c := by
    intro hloss
    have one : θ c x = 1 :=
      (interior_subset : interior {y : M | θ c y = 1} ⊆ {y : M | θ c y = 1}) (tubes.core c hloss)
    exact zero_ne_one ((show θ c x = 0 from hc).symm.trans one)
  exact ht j sf prog z x hx bank v hne hz a hzero

#print axioms ae_installed_closed_copies
#print axioms ClosedCopyPrograms.partitions

end CriticalEmbedding.Coefficients.FlagStarRows
