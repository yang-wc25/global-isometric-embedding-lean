import CriticalEmbedding.Coefficients.NativeCriticalHistoryTransport
import CriticalEmbedding.Coefficients.OriginalPulsePacketElection
import CriticalEmbedding.Reference.CriticalSeed
import CriticalEmbedding.Coefficients.Continuation.PreselectedSiteCutoffs
import CriticalEmbedding.Coefficients.PhysicalDonorStrength

/-! The elected held inventory has exactly the number of coordinates of
the reserved height. Its measured axes and its spare lie in the normal
of the original short graph. Together with the horizontal reference
normal they exhaust that normal at each material point. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open Function Set Manifold Topology Bundle GlobalEmbedding.Paper CriticalEmbedding.Reference
  NativeStress Installation Installation.FiniteInstallationFamily Stress
  Incidence Incidence.OldRows Incidence.FundedInventory Incidence.MasterGroup Incidence.PhysicalRegister
  Incidence.SharpBaseline Incidence.DetectorElection Incidence.FundedBaseline Continuation
  DenseFundedCharacters DenseRewrittenFunding Incidence.FundedGraph
open scoped ContDiff Topology InnerProductSpace Classical BigOperators

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {pos : 0<n}
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Amb" => ReferenceAmbient n
local notation "Q" => ((n-2)*(n-1)/2)

theorem inventory_height_count («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) : «D».beforePulse+1=Q :=
  HistoryCoordinates.inventory_height_count (M := M) (n := n) (pos := pos) «D»

/-- Reindexing by equality makes both block embeddings commute with
the stored finite name, including the last pulse. -/
abbrev blockIndexIsometry {a b : ℕ} (h : a=b) : CriticalEmbedding.E a ≃ₗᵢ[ℝ] CriticalEmbedding.E b :=
  HistoryCoordinates.blockIndexIsometry h

variable («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
local notation "Paid" => CriticalEmbedding.E («D».beforePulse+1)
local notation "Graph" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

abbrev inventoryHeight («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) : M → CriticalEmbedding.E («D».beforePulse+1) :=
  HistoryCoordinates.inventoryHeight «D» height

abbrev inventoryGraphCoordinates («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (h₇ : 7≤n) :
    CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1)) ≃ₗᵢ[ℝ] CriticalEmbedding.E (criticalDim n) :=
  HistoryCoordinates.inventoryGraphCoordinates «D» h₇

theorem inventoryGraphCoordinates_graph (h₇ : 7≤n) (f : M → Amb) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (x : M) : inventoryGraphCoordinates «D» h₇ (referenceGraph f (inventoryHeight «D» height) s x)=
      criticalGraphCoordinates n h₇ (referenceGraph f height s x) :=
  HistoryCoordinates.inventoryGraphCoordinates_graph «D» h₇ f height s x

theorem inventoryHeight_smooth {height : M → CriticalEmbedding.E Q}
    (h : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height) : ContMDiff IM 𝓘(ℝ,Paid) ∞ (inventoryHeight «D» height) :=
  (blockIndexIsometry (inventory_height_count (M := M) (n := n) (pos := pos) «D»).symm).toContinuousLinearEquiv.contDiff.contMDiff.comp h

theorem inventory_graph_tensor (h₇ : 7≤n) (f : M → Amb) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) (hf : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E Q) ∞ height)
    (x : M) (v w : TangentSpace IM x) :
    inducedMetric (I := IM) (referenceGraph f (inventoryHeight «D» height) s) x v w =
      inducedMetric (I := IM) (criticalGraphCoordinates n h₇ ∘ referenceGraph f height s) x v w := by
  let P := referenceGraph f (inventoryHeight «D» height) s
  let A := (inventoryGraphCoordinates «D» h₇).toLinearIsometry
  have smooth : ContMDiff IM 𝓘(ℝ,Graph) ∞ P :=
    contMDiff_referenceGraph hf (inventoryHeight_smooth «D» hh) s
  have same : A ∘ P=criticalGraphCoordinates n h₇ ∘ referenceGraph f height s :=
    funext (inventoryGraphCoordinates_graph «D» h₇ f height s)
  rw [←same]
  exact (inducedMetric_linear_isometry A (smooth.mdifferentiableAt (by simp)) v w).symm

theorem inventory_graph_height_margin (h₇ : 7≤n) (f : M → Amb) (height : M → CriticalEmbedding.E Q)
    (s : ℝ) {d : M → M → ℝ} {cb db : ℝ}
    (hm : Draft.heightMargins (criticalHeightReadout n h₇ ∘
      (criticalGraphCoordinates n h₇ ∘ referenceGraph f height s)) d cb db) :
    let P := referenceGraph f (inventoryHeight «D» height) s
    Draft.heightMargins (graphHeight (2*n-1) («D».beforePulse+1) ∘ P) d cb db ∧
      Draft.heightMargins P d cb db := by
  intro P
  let A := blockIndexIsometry (inventory_height_count (M := M) (n := n) (pos := pos) «D»).symm
  have old : Draft.heightMargins (fun x => s • height x) d cb db := by
    simpa only [comp_def,criticalHeightReadout_graph] using hm
  have moved := heightMargins_scaled_isometry old (show (0:ℝ)<1 by norm_num) A.toLinearIsometry
  have projected : Draft.heightMargins (graphHeight (2*n-1) («D».beforePulse+1) ∘ P) d cb db := by
    simp only [P,comp_def,graphHeight_referenceGraph,inventoryHeight,A,map_smul,one_smul,one_mul] at moved ⊢
    exact moved
  exact ⟨projected,heightMargins_of_linear_projection (graphHeight _ _) (graphHeight_norm_le _ _) projected⟩

theorem same_horizontal_door (f : M → Amb) : ProjectionDoor (n := n) f f := by
  intro x
  simp

/-- The normal dimension is computed from the actual derivative. This
also applies to the graph, whose vertical target is the named inventory. -/
private theorem actual_normal_dimension {a : ℕ} (P : M → CriticalEmbedding.E a) (x : M)
    (inj : Injective (mfderiv IM 𝓘(ℝ,CriticalEmbedding.E a) P x)) :
    n+Module.finrank ℝ (normalSpace (I := IM) P x)=a := by
  let L := (mvfderiv IM P x).toLinearMap
  have hi : Injective L := (NormedSpace.fromTangentSpace (P x)).injective.comp inj
  have h := L.range.finrank_add_finrank_orthogonal
  rw [LinearMap.finrank_range_of_inj hi] at h
  have dSource : Module.finrank ℝ (TangentSpace IM x)=n := finrank_euclideanSpace_fin
  have dTarget : Module.finrank ℝ (CriticalEmbedding.E a)=a := finrank_euclideanSpace_fin
  rw [dSource,dTarget] at h
  exact h

variable (f : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E ((n-2)*(n-1)/2)) (s : ℝ)
  (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f) (hh : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,CriticalEmbedding.E ((n-2)*(n-1)/2)) ∞ height)
  (inj : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
local notation "height₀" => inventoryHeight «D» height
local notation "P₀" => referenceGraph f height₀ s
local notation "sourceNormal" x => normalSpace (I := IM) f x
local notation "targetNormal" x => normalSpace (I := IM) P₀ x
local notation "slope" x => actualGraphSlope (n := n) (d := 2*n-1) (m := «D».beforePulse) f height₀ s inj x
local notation "polar" x => horizontalPolarReader (n := n) (d := 2*n-1) f f (same_horizontal_door (n := n) f) x

/-- The surjectivity of this split is internal. The source dimension is
the vertical inventory plus the original horizontal normal dimension. -/
def inventoryNormalSplit (x : M) :
    WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × normalSpace (I := IM) f x) ≃ₗᵢ[ℝ]
      normalSpace (I := IM) (referenceGraph f (inventoryHeight «D» height) s) x := by
  let S := graphSplitReader (slope x) (polar x)
  have mem (v : WithLp 2 (Paid × sourceNormal x)) : S v∈targetNormal x := by
    have space : (targetNormal x) = (Reference.graphTangentPlane (slope x))ᗮ :=
      actualGraphNormal_eq (n := n) (d := 2*n-1) (m := «D».beforePulse)
        f height₀ s hf (inventoryHeight_smooth «D» hh) inj x
    exact (congrArg (fun U : Submodule ℝ Graph => S v ∈ U) space).mpr
      (graphSplitReader_mem (slope x) (polar x) v)
  let A : WithLp 2 (Paid × sourceNormal x) →ₗᵢ[ℝ] (targetNormal x) :=
    ⟨S.toLinearMap.codRestrict (targetNormal x) mem,fun v => S.norm_map v⟩
  have graphInj := injective_mfderiv_referenceGraph (hf.mdifferentiableAt (by simp))
    ((inventoryHeight_smooth «D» hh).mdifferentiableAt (by simp)) (inj x) s
  have source := actual_normal_dimension (n := n) f x (inj x)
  have target := actual_normal_dimension (n := n) P₀ x graphInj
  have dim : Module.finrank ℝ (WithLp 2 (Paid × sourceNormal x))=
      Module.finrank ℝ (targetNormal x) := by
    rw [(WithLp.linearEquiv 2 ℝ (Paid × sourceNormal x)).finrank_eq,Module.finrank_prod,
      (show Module.finrank ℝ Paid=«D».beforePulse+1 from finrank_euclideanSpace_fin)]
    omega
  exact LinearIsometryEquiv.ofSurjective A
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f := A.toLinearMap)).mp A.injective)

theorem inventoryNormalSplit_read (x : M) (v : Paid) (w : sourceNormal x) :
    ((inventoryNormalSplit «D» f height s hf hh inj x (WithLp.toLp 2 (v,w)) : targetNormal x) : Graph) =
      graphVerticalReader (slope x) v + graphHorizontalReader («D».beforePulse+1) (polar x) w := rfl

private theorem normal_at_iff {a : ℕ} (P : M → CriticalEmbedding.E a) (x : M) (w : CriticalEmbedding.E a) :
    w∈normalSpace (I := IM) P x ↔ ∀ v : TangentSpace IM x,inner ℝ (mvfderiv IM P x v) w=0 := by
  change w∈(LinearMap.range (mvfderiv IM P x).toLinearMap)ᗮ ↔ _
  constructor
  · exact fun hw v => hw _ ⟨v,rfl⟩
  · rintro h _ ⟨v,rfl⟩
    exact h v

/-- Reindexing transports the full perpendicular subspace at the same
point of the actual graph, taking its differential to the differential
in critical coordinates. -/
private def change_normal_coordinates {a b : ℕ} (A : CriticalEmbedding.E a ≃ₗᵢ[ℝ] CriticalEmbedding.E b)
    (P : M → CriticalEmbedding.E a) (x : M) (smooth : MDifferentiableAt IM 𝓘(ℝ,CriticalEmbedding.E a) P x) :
    normalSpace (I := IM) P x ≃ₗᵢ[ℝ] normalSpace (I := IM) (A ∘ P) x := by
  let L := A.toContinuousLinearEquiv.toContinuousLinearMap
  have read (v : TangentSpace IM x) : mvfderiv IM (A ∘ P) x v=A (mvfderiv IM P x v) :=
    congrArg (fun T : TangentSpace IM x →L[ℝ] CriticalEmbedding.E b => T v) (mvfderiv_linear_postcomp L smooth)
  have orth (w : CriticalEmbedding.E a) : A w ∈ normalSpace (I := IM) (A ∘ P) x ↔
      w ∈ normalSpace (I := IM) P x := by
    rw [normal_at_iff,normal_at_iff]
    simp only [read,A.inner_map_map]
  let incl := (normalSpace (I := IM) P x).subtype
  let B := (A.toLinearEquiv.toLinearMap.comp incl).codRestrict (normalSpace (I := IM) (A ∘ P) x)
    (fun w => (orth w.val).2 w.property)
  let J := B.isometryOfInner (fun v w => A.inner_map_map v.val w.val)
  refine LinearIsometryEquiv.ofSurjective J ?_
  intro w
  have mem : A.symm w.val∈normalSpace (I := IM) P x := (orth _).1 (by
    rw [A.apply_symm_apply]
    exact w.property)
  exact ⟨⟨A.symm w.val,mem⟩,Subtype.ext (A.apply_symm_apply w.val)⟩

/-- The two summands land in the original dimension-reindexed target.
Both blocks of this isometry are the physical columns of the graph. -/
def criticalNormalSplit (h₇ : 7≤n) (x : M) :
    WithLp 2 (CriticalEmbedding.E («D».beforePulse+1) × normalSpace (I := IM) f x) ≃ₗᵢ[ℝ]
      normalSpace (I := IM) (criticalGraphCoordinates n h₇ ∘ referenceGraph f height s) x := by
  let A := inventoryGraphCoordinates «D» h₇
  have same : A ∘ P₀=criticalGraphCoordinates n h₇ ∘ referenceGraph f height s :=
    funext (inventoryGraphCoordinates_graph «D» h₇ f height s)
  have sm := contMDiff_referenceGraph hf (inventoryHeight_smooth «D» hh) s
  exact same ▸ (inventoryNormalSplit «D» f height s hf hh inj x).trans
    (change_normal_coordinates A P₀ x (sm.mdifferentiableAt (by simp)))

theorem criticalNormalSplit_read (h₇ : 7≤n) (x : M) (v : Paid) (w : sourceNormal x) :
    ((criticalNormalSplit «D» f height s hf hh inj h₇ x (WithLp.toLp 2 (v,w)) :
      normalSpace (I := IM) (criticalGraphCoordinates n h₇ ∘ referenceGraph f height s) x) :
      CriticalEmbedding.E (criticalDim n)) = inventoryGraphCoordinates «D» h₇
        (graphVerticalReader (slope x) v+graphHorizontalReader («D».beforePulse+1) (polar x) w) := by
  have cast_read {F F' : M → CriticalEmbedding.E (criticalDim n)} (eq : F=F')
      (L : WithLp 2 (Paid × sourceNormal x) ≃ₗᵢ[ℝ] normalSpace (I := IM) F x)
      (u : WithLp 2 (Paid × sourceNormal x)) :
      ((eq ▸ L : WithLp 2 (Paid × sourceNormal x) ≃ₗᵢ[ℝ] normalSpace (I := IM) F' x) u :
        CriticalEmbedding.E (criticalDim n)) = (L u).val := by
    subst F'
    rfl
  unfold criticalNormalSplit
  rw [cast_read]
  rfl

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype

-- The inner recipe below is unfolded at the original packet: only its
-- ordinary amplitude changes, leaving the four other fields untouched.
/-- The original pulse recipe uses the same elected raw, integer, two
banks and selector. Every measured axis and the spare are the vertical
part of the full normal equivalence, and its four weak inputs are the
horizontal part on their exact supports. -/
theorem inventory_pulse_columns {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : DenseRewrittenFunding.MasterChoices n)
    (ρ : Incidence.FundedGraph.OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (ds σ : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε strength : ℝ)
    (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb) (fields : ReferencePulseFields (f := f) weight weak) :
    let data : Recipe M «D».beforePulse 4 := { (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
      amplitude := fun i => physicalDonorWeight σ (upperSiteLabel (p := «D».beforePulse+1)
        (d := siteColorBound (oldDegree n))) strength i.castSucc }
    let member : ∀ i x,Recipe.weight data i x≠0 → weak i x∈sourceNormal x := fun i x _ => fields.2.2.2.1 i x
    let cols : InitialColumns M ((2*n-1)+(«D».beforePulse+1)) «D».beforePulse 4 := actualGraphColumns data f f height₀ s inj (same_horizontal_door (n := n) f) weak member
    cols.Valid (n := n) data P₀ ∧
      (∀ i x, Fin.lastCases cols.spare cols.measured i x =
        ((inventoryNormalSplit «D» f height s hf hh inj x
          (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin («D».beforePulse+1)) ℝ) i,0)) : targetNormal x) : Graph)) ∧
      ∀ j x,cols.weak j x=((inventoryNormalSplit «D» f height s hf hh inj x
        (WithLp.toLp 2 (0,activeWeak data f weak member j x)) : targetNormal x) : Graph) := by
  intro data member cols
  refine ⟨actualGraphColumns_valid data f f height₀ s hf (inventoryHeight_smooth «D» hh) inj
    (same_horizontal_door (n := n) f) weak member (fun i x => (fields.2.1 i x).2) fields.2.2.2.2.1,?_,?_⟩
  · intro i x
    rw [inventoryNormalSplit_read,map_zero,add_zero,graphVerticalReader_basis]
    induction i using Fin.lastCases <;> simp [cols, actualGraphColumns]
  · intro j x
    rw [inventoryNormalSplit_read,map_zero,zero_add]
    rfl

/-- Buying the donor selector in the interior of the original sites
keeps its finite incidence pattern when it supplies the strength of the
ordinary rows. The pulse and vertical coordinates remain in the full
normal equivalence of the given graph. -/
theorem exists_inventory_inner_program (raw : «D».Inputs → M → ℝ)
    (base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ)
    (K O : RetainedSite n («D».beforePulse+1) → Set M) (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ)
    (η : ℝ) (sites : InstalledRewrittenSites (I := IM) pos «D».name raw base ρ sf θ sw K O d ds η)
    (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → Amb) (fields : ReferencePulseFields (f := f) weight weak) :
    ∃ σ : RetainedSite n («D».beforePulse+1) → M → ℝ,
      (∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (σ j) ∧ range (σ j)⊆Icc 0 1) ∧
      (∀ j,tsupport (d j)⊆interior {x | σ j x=1} ∧ tsupport (σ j)⊆interior {x | ds j x=1}) ∧
      (∀ J : Finset (RetainedSite n («D».beforePulse+1)),
        (⋂ j∈J,tsupport (σ j))=∅ ↔ (⋂ j∈J,tsupport (d j))=∅) ∧
      ∀ (Nmin : Fin 2 → ℕ) (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ε strength : ℝ),
        let data : Recipe M «D».beforePulse 4 := { (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight) with
          amplitude := fun i => physicalDonorWeight σ (upperSiteLabel (p := «D».beforePulse+1)
            (d := siteColorBound (oldDegree n))) strength i.castSucc }
        let member : ∀ i x,Recipe.weight data i x≠0 → weak i x∈sourceNormal x := fun i x _ => fields.2.2.2.1 i x
        let cols : InitialColumns M ((2*n-1)+(«D».beforePulse+1)) «D».beforePulse 4 := actualGraphColumns data f f height₀ s inj (same_horizontal_door (n := n) f) weak member
        cols.Valid (n := n) data P₀ ∧
        (∀ i x,Fin.lastCases cols.spare cols.measured i x=
          ((inventoryNormalSplit «D» f height s hf hh inj x
            (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin («D».beforePulse+1)) ℝ) i,0)) : targetNormal x) : Graph)) ∧
        ∀ j x,cols.weak j x=((inventoryNormalSplit «D» f height s hf hh inj x
          (WithLp.toLp 2 (0,activeWeak data f weak member j x)) : targetNormal x) : Graph) := by
  obtain ⟨menu,_,reg,pick⟩ := existsPreselectedIncidenceSiteCutoffs
    («D» := RetainedSite n («D».beforePulse+1)) (M := M) IM
  obtain ⟨V,σ,hm,openV,_,plate,inc⟩ := pick (fun j => tsupport (d j))
    (fun j => interior {x | ds j x = 1})
    (fun j => ⟨(isClosed_tsupport _).isCompact,isOpen_interior,sites.layout.selector_plateau j⟩)
  refine ⟨σ,fun j => ⟨(reg σ hm j).1,(reg σ hm j).2.1⟩,?_,inc,fun _ z m ε strength =>
    inventory_pulse_columns «D» f height s hf hh inj raw z m ρ θ ds σ ε strength weight weak fields⟩
  intro j
  exact ⟨(plate j).1,(plate j).2.1.trans (subset_closure.trans (openV j).2.2.1)⟩

#print axioms inventory_graph_tensor
#print axioms inventoryNormalSplit
#print axioms criticalNormalSplit_read
#print axioms exists_inventory_inner_program
#print axioms inventory_pulse_columns
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
