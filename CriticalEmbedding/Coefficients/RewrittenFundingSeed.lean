import CriticalEmbedding.Coefficients.RewrittenBankCores

/-! Nested bank tubes and the full actual scalar corank on the same
globally elected material tuple. An arbitrary open neighborhood of each
true basic rank-loss set may be imposed after the election. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ V U M E H : Type*} [Fintype I₀] [Fintype V] [Fintype U] {n p q v h k f : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

structure NestedBankTubes (H O : Fin 2 → Set M) (θ sw : Fin 2 → M → ℝ) : Prop where
  core : ∀ a, H a ⊆ interior {x | θ a x = 1}
  inner : ∀ a, tsupport (θ a) ⊆ interior {x | sw a x = 1}
  outer : ∀ a, tsupport (sw a) ⊆ O a
  disjoint : Disjoint (tsupport (sw 0)) (tsupport (sw 1))

theorem BankCutoffLibrary.zero_mem {menu : Set (Fin 2 → M → ℝ)}
    (p : BankCutoffLibrary (I := I) menu) : 0 ∈ menu := by
  obtain ⟨θ,hθ,h,_⟩ := p.2 (fun _ => ∅) (fun _ => ∅)
    (fun _ => ⟨isCompact_empty,isOpen_empty,subset_refl _⟩)
  have he : θ = 0 := by
    funext a x
    by_contra hn
    exact (h a).2 (subset_tsupport (θ a) hn)
  simpa only [he] using hθ

theorem BankCutoffLibrary_nested {menu : Set (Fin 2 → M → ℝ)} (p : BankCutoffLibrary (I := I) menu)
    (K O : Fin 2 → Set M) (hK : ∀ a, IsCompact (K a)) (hd : Disjoint (K 0) (K 1))
    (hO : ∀ a, IsOpen (O a)) (hKO : ∀ a, K a ⊆ O a) :
    ∃ θ ∈ menu, ∃ sf ∈ menu, NestedBankTubes K O θ sf := by
  obtain ⟨sf,hsf,hU,hd'⟩ := p.2 K O (fun a => ⟨hK a,hO a,hKO a⟩)
  obtain ⟨θ,hθ,hI,_⟩ := p.2 K (fun a => interior {x | sf a x = 1}) (fun a => ⟨hK a,isOpen_interior,(hU a).1⟩)
  exact ⟨θ,hθ,sf,hsf,fun a => (hI a).1,fun a => (hI a).2,fun a => (hU a).2,hd' hd⟩

theorem NestedBankTubes.support {K O : Fin 2 → Set M} {θ sf : Fin 2 → M → ℝ}
    (p : NestedBankTubes K O θ sf) (a : Fin 2) : tsupport (θ a) ⊆ interior (tsupport (sf a)) := by
  refine (p.inner a).trans (interior_mono ?_)
  intro x hx
  exact subset_tsupport _ ((show sf a x = 1 from hx).trans_ne one_ne_zero)

theorem NestedBankTubes.other_zero {K O : Fin 2 → Set M} {θ sf : Fin 2 → M → ℝ}
    (p : NestedBankTubes K O θ sf) {a b : Fin 2} (hab : a ≠ b) {x : M} (hx : x ∈ tsupport (sf a)) : θ b x = 0 := by
  by_contra h
  have hy := interior_subset (p.support b (subset_tsupport _ h))
  fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | exact Set.disjoint_left.mp p.disjoint hx hy | exact Set.disjoint_left.mp p.disjoint hy hx

/-- On the outer disabled tube, every retained row after removing that
bank has the same intrinsic differential as its zero-bank baseline.
All old line interventions stay in force. -/
theorem complement_on_tube (pos : 0 < n) (layout : Fin 2 → Layout (Fin (count n)) (Quints n) (Triples n))
    (c : Edge (oldIncidence pos) → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (G : PhysicalVertices n I₀ → M → ℝ) (hG : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i))
    (ρ : OldLine n → M → ℝ) (sup : Edge (oldIncidence pos) → M → ℝ)
    (bank : Fin 2 → PaidName (Quints n) (Triples n) → M → ℝ) (hb : ∀ a j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (bank a j))
    (θ sf : Fin 2 → M → ℝ) (hθ : ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a)) (hpos : ∀ a x, 0 ≤ θ a x)
    {K O : Fin 2 → Set M} (tubes : NestedBankTubes K O θ sf) (a : Fin 2) (x : M) (hx : x ∈ tsupport (sf a))
    (i : Fin q) (hi : i ∉ fundedPositions name a) :
    intrinsicScalarSquare (I := I) (scalar layout c G ρ sup θ bank (name i)) x =
      intrinsicScalarSquare (I := I) (scalar layout c G ρ sup 0 bank (name i)) x := by
  rcases hn : name i with j | ⟨d,j⟩
  · rcases j with a | (e | k) <;> rfl
  · have hne : a ≠ d := by rintro rfl; exact hi ⟨j,hn⟩
    have hzero : θ d x = 0 := tubes.other_zero hne hx
    let φ := fundedPaidPotential layout G d j
    have hφ : ContMDiff I 𝓘(ℝ,ℝ) ∞ φ := linearMaterialPotential_smooth _ _ (fun j => hG (.inr (d,j)))
    have hf := (cutoff_rewrite_first_jet_at_zero (hφ.mdifferentiableAt (by simp)) ((hθ d).mdifferentiableAt (by simp))
      ((hb d j).mdifferentiableAt (by simp)) (hpos d) hzero).2
    have first : intrinsicScalarFirst (I := I) (scalar layout c G ρ sup θ bank (.inr (d,j))) x =
        intrinsicScalarFirst (I := I) (scalar layout c G ρ sup 0 bank (.inr (d,j))) x := by
      change (mvfderiv I (φ + θ d * bank d j) x).toLinearMap =
        (mvfderiv I (φ + 0 * bank d j) x).toLinearMap
      simp only [zero_mul,add_zero,hf]
    exact congrArg (fun A : TangentSpace I x →ₗ[ℝ] ℝ => A.smulRight A) first

/-- A whole parameter section, with both bank loss loci, a separated
old program and every later bank neighborhood. The global scalar
corank is paid with the real short and long incidences before choosing
the two nested bank cutoffs. -/
theorem ae_full_rewritten_corank (pos : 0 < n) (hn : 12 ≤ n) (hq : f+1 = (n-1).choose 2)
    (hwidth : 2*Fintype.card V ≤ n+1)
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
    (c : Edge (oldIncidence pos) → ℝ) (hc : ∀ i, c i ≠ 0) (name : Fin (f+1) ≃ FullPositions n pos I₀) :
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧ ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), let raw := affineGlobalField atlas f₀ (coords t)
        let G := characterPhysicalFields (num u) (fun i => raw (.inl i))
        let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
        let K := intrinsicBankLoss (I := I) pos raw
        ∃ ρ ∈ old, ∃ sf ∈ old, MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf ∧
        (∀ a, IsCompact (K a)) ∧ Disjoint (K 0) (K 1) ∧
        (∀ (z : atlas.centers) x (hx : x ∈ (extChartAt I (z : M)).source),
          programRowTests (I := I) pos l r hl hr c name (num u) ρ 0 raw x (materialChartBasis b hx)) ∧
        (let F₀ := scalar layout c G ρ (fun j => raw (.inr (.inl j))) 0 (fun a j => raw (.inr (.inr (a,j))))
         ∀ (x : M) u, 3*n < unrelatedCount (ordinarySlots name) u →
           (∑ i, u i • intrinsicScalarSquare (I := I) (F₀ (name i)) x) ≠ 0) ∧
        ∀ O : Fin 2 → Set M, (∀ a, IsOpen (O a)) → (∀ a, K a ⊆ O a) →
        ∃ θ ∈ bank, ∃ sw ∈ bank, NestedBankTubes K O θ sw ∧
          let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
          ∀ x : M, Module.finrank ℝ (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F (name i)) x)).ker ≤ 1 := by
  obtain ⟨old,ho,bank,hb,lib,main⟩ := ae_funded_rewritten_sections pos hn hnL hnS hsize e idx u₀ v₀ atlas coords num f₀ hf b l r hl hr c hc name
  refine ⟨old,ho,bank,hb,lib,?_⟩
  let F₀ := {ρ : OldLine n → M → ℝ | ρ ∈ old ∧ ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ a)}
  letI : Countable F₀ := (ho.mono (fun _ h => h.1)).to_subtype
  letI : Countable bank := hb.to_subtype
  let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  have dis := ae_disjoint_bank_loss pos hwidth atlas coords f₀ hf b
  filter_upwards [main] with u hs
  intro hw
  have lon (j : F₀ × bank) := ae_rewritten_long pos (by omega) hq b (num u) layout c name j.1.val j.2.val
    j.1.property.2 (fun a => (lib.1 _ j.2.property a).1) atlas coords f₀ hf
  filter_upwards [hs hw,dis,ae_all_iff.mpr lon] with t hshort hd hlong
  intro raw G layout' K
  obtain ⟨ρ,hρ,sf,hsf,prog,hrows⟩ := hshort
  have hraw i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  have hK a : IsCompact (K a) := banks_are_compact pos atlas b raw hraw a
  have hz : (0 : Fin 2 → M → ℝ) ∈ bank := lib.zero_mem
  refine ⟨ρ,hρ,sf,hsf,prog,hK,hd,hrows 0 hz,hlong (⟨ρ,hρ,prog.smooth⟩,⟨0,hz⟩),?_⟩
  intro O hopen hin
  obtain ⟨θ,hθ,sw,hsw,tubes⟩ := BankCutoffLibrary_nested lib K O hK hd hopen hin
  refine ⟨θ,hθ,sw,hsw,tubes,?_⟩
  intro F x
  obtain ⟨z,hx,_⟩ := atlas.covers x
  have basic (a : Fin 2) (ha : θ a x = 0) :
      (Matrix.of fun k (i : V) => rawAt atlas coords f₀ b (Function.Embedding.inl : Original n I₀ V U ↪ _)
        (z : M) (t,extChartAt I (z : M) x) (basicInput n I₀ U a i) k).rank = Fintype.card V := by
    have hout : x ∉ K a := by
      intro h
      have plateau : x ∈ ({y : M | θ a y = 1} : Set M) := interior_subset (tubes.core a h)
      exact zero_ne_one (ha.symm.trans plateau)
    have h := (bankLoss_chart_iff pos atlas coords f₀ hf b (z : M) x hx t a).not.mp hout
    exact le_antisymm (Matrix.rank_le_card_width _) (le_of_not_gt h)
  exact material_corank_at pos (by omega) l r hl hr c hc name (num u) hw ρ sf θ
    (fun a => (lib.1 θ hθ a).1) (fun a x => ((lib.1 θ hθ a).2 ⟨x,rfl⟩).1) atlas coords f₀ hf b (z : M) t x hx
    prog (hrows θ hθ z x hx) (hlong (⟨ρ,hρ,prog.smooth⟩,⟨θ,hθ⟩) x)
    (by simpa [basicInput] using basic 0) (by simpa [basicInput] using basic 1)

#print axioms ae_full_rewritten_corank
#print axioms complement_on_tube

end CriticalEmbedding.Coefficients.FlagStarRows
