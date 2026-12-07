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

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) :=
  Fintype.ofFinite _

variable {Mark : Type*} [Fintype Mark]

/-- At the jointly selected real seed, every later numerical neighborhood
contains actual integer old/master characters and directed master shifts.
The compact material corank and both closed-tube complements survive the
restoration factors applied to the corresponding supplementary fields. -/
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
    ∃ w ∈ W, ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      let raw := affineGlobalField atlas f₀ (coords t)
      let atoms := fun i => raw (.inl i)
      let supply := fun j => raw (.inr (.inl j))
      let bank := fun a j => raw (.inr (.inr (a,j)))
      ∃ (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ),
        MaterialFlagProgram (I := I) (pointShift c) (originalFields (characterPhysicalFields w atoms)) ρ sf ∧
        (∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (θ a) ∧ range (θ a) ⊆ Icc 0 1) ∧
        (∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (sw a) ∧ range (sw a) ⊆ Icc 0 1) ∧
        NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw ∧
        (let F := scalar (layout m₀) c (characterPhysicalFields w atoms) ρ supply θ bank
         rewrittenRowsGood (I := I) (fun i => F (name i)) name (fun a => tsupport (sw a))) ∧
        ∀ J : Set (AllCoordinates n pos U V), IsOpen J → ((w,c),m₀) ∈ J →
        ∃ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (m : MasterChoices n),
          ((z.normalized axis,z.normalizedShift),m) ∈ J ∧ DirectedMasterFunding.Good m ∧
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
                16*(extendedDegree (oldDegree n)+1) := by
  let C : ℕ := 6000000000
  let Δ := extendedDegree (oldDegree n)
  let K := 10000*(Δ+1)
  let E₀ := Edge (oldIncidence pos)
  let D := Original n I₀ V U
  let inputs : D ↪ D ⊕ Supplies pos := Function.Embedding.inl
  let S (j : Type*) [Fintype j] := {w : CharacterNumbers n U V (Bank n) | smallNumericalRegisters (J := j) K w}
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
  obtain ⟨old,_,lib,_,hl,newRows⟩ := ae_rewritten_rows_good pos (by omega) hq hwidth hnL hs hsiz e all₁ u₀ v₀
    atlas coords num f₀ hf b m₀.val.1 m₀.val.2 (fun i j => (m₀.property i j).1) (fun i j => (m₀.property i j).2) c hc name
  have graphs := ae_common_sparse_support_menu C hg all₀ ord (orig.trans channel) u₀ v₀ v₀ Δ hΔ atlas coords num f₀ hf b inputs
  have cap {A : Type*} [Fintype A] (i : Fin (selectedRegisterWidth n) ↪ A) : K ≤ Fintype.card A :=
    hK.trans (by simpa using Fintype.card_le_of_injective i i.injective)
  let W₀ := W ∩ S (Free n I₀)
  have h₀ : IsOpen W₀ := hW.inter (smallNumericalRegisters_open _)
  have hn₀ := smallNumericalRegisters_in_open (J := Free n I₀) K (cap u₀) (cap v₀) (cap v₀) W hW hne
  let W₁ := W₀ ∩ S (Free n (I₀ ⊕ E₀))
  have h₁ : IsOpen W₁ := h₀.inter (smallNumericalRegisters_open _)
  obtain ⟨z,hz⟩ := smallNumericalRegisters_in_open (J := Free n (I₀ ⊕ E₀)) K (cap u₀) (cap v₀) (cap v₀) W₀ h₀ hn₀
  have nh : (num ⁻¹' W₁).Nonempty := ⟨num.symm z,by simpa using hz⟩
  have freq := frequently_ae_mem_iff.mpr (((h₁.preimage num.continuous).measure_pos volume nh).ne')
  obtain ⟨u,hu,hglobal,hsparse⟩ := (freq.and_eventually (newRows.and graphs)).exists
  have ih := DirectedMasterFunding.ae_paid_rewritten_graph_and_prefix C Δ Cdrop hpref hreserve pos axis T Nmin name orig
    inputs reserve atlas coords f₀ hf b
  refine ⟨num u,hu.1.1,?_⟩
  filter_upwards [hglobal hu.2,hsparse hu.1.2,ih] with t hgeom hsp hi
  intro raw atoms supply bank
  obtain ⟨ρ,_,sf,_,prog,θ,hθ,sw,hsw,tubes,good⟩ := hgeom
  refine ⟨ρ,sf,θ,sw,prog,hl.1 θ hθ,hl.1 sw hsw,tubes,good,?_⟩
  intro J hJ hj
  have hraw i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  obtain ⟨z,m,hz,hm,hpass,hgood,hgraph⟩ := hi ((num u,c),m₀) ρ supply θ bank prog.smooth (fun _ => hraw _)
    (fun a => (hl.1 θ hθ a).1) (fun _ _ => hraw _) (fun a => tsupport (sw a)) (fun _ => isClosed_tsupport _)
    J hJ hj hsp good
  exact ⟨z,m,hz,hm,hpass,hgood,hgraph⟩

#print axioms elect_integer_rewritten_geometry

end CriticalEmbedding.Coefficients.FlagStarRows
