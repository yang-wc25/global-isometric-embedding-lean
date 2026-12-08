import CriticalEmbedding.Coefficients.RewrittenCommonSeed
import CriticalEmbedding.Coefficients.DirectedMasterFunding

/-! Joint election of the genuine rewritten scalar family, all sparse
graph bounds and the integral character/shift data. The final open
numerical neighborhood can be decided after the raw scalar tuple and
its two nested cutoff programs have been selected. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Continuation
open DenseFundedCharacters DenseRewrittenFunding
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ V U M E H : Type*} [Fintype I₀] [Fintype V] [Fintype U] {n p q v h k f : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [CompactSpace M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {Mark : Type*} [Fintype Mark]

/-- The actual arithmetic conclusions at a numerical point and an
affine material tuple, retaining membership in all preselected menus. -/
def IntegerRewriteFiber (pos : 0 < n) (Cdrop : ℕ)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (orig : Fin v ≃ PhysicalVertices n I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (c : PhysicalShift n pos) (m₀ : MasterChoices n) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (old : Set (OldLine n → M → ℝ)) (lib : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n U V (Bank n)) (t : Fin p → ℝ) : Prop :=
      let raw := affineGlobalField atlas f₀ (coords t)
      let atoms := fun i => raw (.inl i)
      let supply := fun j => raw (.inr (.inl j))
      let bank := fun a j => raw (.inr (.inr (a,j)))
      ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ lib, ∃ sw ∈ lib,
        MaterialFlagProgram (I := I) (pointShift c) (originalFields (characterPhysicalFields w atoms)) ρ sf ∧
        (∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1) ∧
        (∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sw a) ∧ range (sw a) ⊆ Icc 0 1) ∧
        NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw ∧
        (let F := scalar (layout m₀) c (characterPhysicalFields w atoms) ρ supply θ bank
         rewrittenRowsGood (I := I) (fun i => F (name i)) name (fun a => tsupport (sw a))) ∧
        ∀ J : Set (AllCoordinates n pos U V), IsOpen J → ((w,c),m₀) ∈ J →
        ∃ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n),
          IsCandidatePair pos axis T Nmin z m ∧ ((z.normalized axis,z.normalizedShift),m) ∈ J ∧ DirectedMasterFunding.Good m ∧
          Pass Cdrop pos name orig (Function.Embedding.inl : Original n I₀ V U ↪ _) reserve atlas coords f₀ b t
            (layout m) z.actualShift (z.integerRead axis) ∧
          (let F := scalar (layout m) z.actualShift (characterPhysicalFields (z.integerRead axis) atoms) ρ
             (fun j x => oldBatchScale z.oldScale₁ z.oldScale₂ j.val.1 * supply j x) θ
             (fun a j x => (z.masterScale a : ℝ)*bank a j x)
           rewrittenRowsGood (I := I) (fun i => F (name i)) name (fun a => tsupport (sw a))) ∧
          ∀ x : M, ∃ center : atlas.centers, x ∈ (extChartAt I (center : M)).source ∧
            let α := affineRestrictedElementaryReadings atlas f₀ b (Function.Embedding.inl : Original n I₀ V U ↪ _)
              (Equiv.refl (Fin n)).toEmbedding (center : M) (coords t,extChartAt I (center : M) x)
            ∀ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)),
              ∀ a ≥ n-2, ∀ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a →
              sampledGraphNullity g.val (H₀ * actualSparseColumns (orig.trans channel) (z.integerRead axis) α) ≤
                16*(extendedDegree (oldDegree n)+1)

/-- At the jointly selected real seed, every later numerical neighborhood
contains actual integer old/master characters and directed master shifts.
The compact material corank and both closed-tube complements survive the
restoration factors applied to the corresponding supplementary fields. -/
theorem ae_integer_rewritten_geometry (pos : 0 < n) (hq : f+1 = (n-1).choose 2)
    (hg : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n)
    (Cdrop : ℕ) (hpref : (absoluteComplexStallRealFee 0).choose ≤ n) (hreserve : max 36 (4*Cdrop+4) ≤ n)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (orig : Fin v ≃ PhysicalVertices n I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (c : PhysicalShift n pos) (hc : ∀ j, c j ≠ 0)
    (m₀ : MasterChoices n) (name : Fin (f+1) ≃ FullPositions n pos I₀) :
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ lib : Set (Fin 2 → M → ℝ), lib.Countable ∧ BankCutoffLibrary (I := I) lib ∧
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n I₀) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), IntegerRewriteFiber pos Cdrop axis T Nmin orig reserve atlas coords f₀ b c m₀ name old lib (num u) t := by
  let C : ℕ := 6000000000
  let Δ := extendedDegree (oldDegree n)
  let K := 10000*(Δ+1)
  let E₀ := Edge (oldIncidence pos)
  let D := Original n I₀ V U
  let inputs : D ↪ D ⊕ Supplies pos := Function.Embedding.inl
  have htail : sparseCommonTail C ≤ n := (le_max_left _ _).trans hg
  have hs : (absoluteBoundedSparseGramFee C).choose ≤ n := (le_max_right _ _).trans hg
  have hnL : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n := by
    dsimp [sparseCommonTail] at htail
    omega
  have hcap : (absoluteSmallPivotRegisterCapacity C).choose ≤ n := by dsimp [sparseCommonTail] at htail; omega
  have hΔ : Δ ≤ C*(Nat.sqrt n+1) := (retained_extendedDegree pos).trans (Nat.mul_le_mul_right _ (by norm_num [C]))
  have hK : K ≤ selectedRegisterWidth n := ((absoluteSmallPivotRegisterCapacity C).choose_spec n hcap Δ hΔ).trans (min_le_left _ _)
  have hsiz : 2*(4*(Δ+1)) ≤ n := by dsimp [K,selectedRegisterWidth] at hK; omega
  have hwidth : 2*Fintype.card V ≤ n+1 := by
    have h := Fintype.card_congr axis
    simp only [Fintype.card_sum,Fintype.card_fin] at h
    omega
  let e := (Fintype.equivFin (PhysicalVertices n (I₀ ⊕ E₀))).symm
  let all₁ := Fintype.equivFin (FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ E₀)) n)
  let all₀ := Fintype.equivFin (FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n I₀) n)
  let ord := Fintype.equivFin (D × Fin n)
  obtain ⟨old,hold,lib,hlib,hl,newRows⟩ := ae_rewritten_rows_good pos (by omega) hq hwidth hnL hs hsiz e all₁ u₀ v₀
    atlas coords num f₀ hf b m₀.val.1 m₀.val.2 (fun i j => (m₀.property i j).1) (fun i j => (m₀.property i j).2) c hc name
  have graphs := ae_common_sparse_support_menu C hg all₀ ord (orig.trans channel) u₀ v₀ v₀ Δ hΔ atlas coords num f₀ hf b inputs
  refine ⟨old,hold,lib,hlib,hl,?_⟩
  filter_upwards [newRows,graphs] with u hglobal hsparse
  intro smallOrig smallPadded
  have ih := DirectedMasterFunding.ae_paid_rewritten_graph_and_prefix_in_menu C Δ Cdrop hpref hreserve pos axis T Nmin name orig
    inputs reserve atlas coords f₀ hf b
  filter_upwards [hglobal smallPadded,hsparse smallOrig,ih] with t hgeom hsp hi
  unfold IntegerRewriteFiber
  intro raw atoms supply bank
  obtain ⟨ρ,hρ,sf,hsf,prog,θ,hθ,sw,hsw,tubes,good⟩ := hgeom
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,hl.1 θ hθ,hl.1 sw hsw,tubes,good,?_⟩
  intro J hJ hj
  have hraw i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  obtain ⟨z,m,hpair,hz,hm,hpass,hgood,hgraph⟩ := hi ((num u,c),m₀) ρ supply θ bank prog.smooth (fun _ => hraw _)
    (fun a => (hl.1 θ hθ a).1) (fun _ _ => hraw _) (fun a => tsupport (sw a)) (fun _ => isClosed_tsupport _)
    J hJ hj hsp good
  exact ⟨z,m,hpair,hz,hm,hpass,hgood,hgraph⟩

/-- Every nonempty numerical open set meets the conull numerical election. -/
theorem elect_integer_rewritten_geometry (pos : 0 < n) (hq : f+1 = (n-1).choose 2)
    (hg : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n)
    (Cdrop : ℕ) (hpref : (absoluteComplexStallRealFee 0).choose ≤ n) (hreserve : max 36 (4*Cdrop+4) ≤ n)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (orig : Fin v ≃ PhysicalVertices n I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (c : PhysicalShift n pos) (hc : ∀ j, c j ≠ 0)
    (m₀ : MasterChoices n) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (W : Set (CharacterNumbers n U V (Bank n))) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ lib : Set (Fin 2 → M → ℝ), lib.Countable ∧ BankCutoffLibrary (I := I) lib ∧
    ∃ w ∈ W, ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), IntegerRewriteFiber pos Cdrop axis T Nmin orig reserve atlas coords f₀ b c m₀ name old lib w t := by
  obtain ⟨old,ho,lib,hl,hlib,main⟩ := ae_integer_rewritten_geometry pos hq hg Cdrop hpref hreserve axis T Nmin
    u₀ v₀ orig reserve atlas coords num f₀ hf b c hc m₀ name
  let C : ℕ := 6000000000
  let Δ := extendedDegree (oldDegree n)
  let K := 10000*(Δ+1)
  let E₀ := Edge (oldIncidence pos)
  have htail : sparseCommonTail C ≤ n := (le_max_left _ _).trans hg
  have hcap : (absoluteSmallPivotRegisterCapacity C).choose ≤ n := by dsimp [sparseCommonTail] at htail; omega
  have hΔ : Δ ≤ C*(Nat.sqrt n+1) := (retained_extendedDegree pos).trans (Nat.mul_le_mul_right _ (by norm_num [C]))
  have hK : K ≤ selectedRegisterWidth n := ((absoluteSmallPivotRegisterCapacity C).choose_spec n hcap Δ hΔ).trans (min_le_left _ _)
  have hu : K ≤ Fintype.card U :=
    hK.trans (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective u₀ u₀.injective)
  have hv : K ≤ Fintype.card V :=
    hK.trans (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective v₀ v₀.injective)
  let W₀ : Set (CharacterNumbers n U V (Bank n)) :=
    W ∩ {w | smallNumericalRegisters (J := Free n I₀) K w}
  have h₀ : IsOpen W₀ := hW.inter (smallNumericalRegisters_open (J := Free n I₀) K)
  have hn₀ : W₀.Nonempty := smallNumericalRegisters_in_open
    (O := OldLine n) (U := U) (A := Bank n) (L := V) (B := Bank n) (R := V)
    (J := Free n I₀) K hu hv hv W hW hne
  let W₁ : Set (CharacterNumbers n U V (Bank n)) :=
    W₀ ∩ {w | smallNumericalRegisters (J := Free n (I₀ ⊕ E₀)) K w}
  have h₁ : IsOpen W₁ :=
    h₀.inter (smallNumericalRegisters_open (J := Free n (I₀ ⊕ E₀)) K)
  have hn₁ : W₁.Nonempty := smallNumericalRegisters_in_open
    (O := OldLine n) (U := U) (A := Bank n) (L := V) (B := Bank n) (R := V)
    (J := Free n (I₀ ⊕ E₀)) K hu hv hv W₀ h₀ hn₀
  obtain ⟨z,hz⟩ := hn₁
  have nh : (num ⁻¹' W₁).Nonempty := ⟨num.symm z,by simpa using hz⟩
  have freq := frequently_ae_mem_iff.mpr (((h₁.preimage num.continuous).measure_pos volume nh).ne')
  obtain ⟨u,hu,hglobal⟩ := (freq.and_eventually main).exists
  exact ⟨old,ho,lib,hl,hlib,num u,hu.1.1,hglobal hu.1.2 hu.2⟩

#print axioms elect_integer_rewritten_geometry

end CriticalEmbedding.Coefficients.FlagStarRows
