import CriticalEmbedding.Coefficients.NativeCriticalGraphColumns
import CriticalEmbedding.Endpoint.RealizedShapeHistory
import GlobalEmbedding.Paper.ImmersionNormalRank

/-! # Full registered graph frames on the actual polar patches

The horizontal axes of the ordinary seed are smooth on the reference
normal chart. The named and pulse entries agree with the actual graph
columns, so the paid ordinary start already controls their regularity.
A late absolute width then bounds the entire seed on each compact buffer.
-/


noncomputable section

namespace CriticalEmbedding.Coefficients.NativeStress

open Bundle Manifold Set Function Matrix Module Filter MeasureTheory GlobalEmbedding.Paper
open FlagStarRows Continuation Incidence Incidence.OldRows Incidence.FundedInventory Incidence.FundedGraph
  Incidence.PhysicalRegister Incidence.SharpBaseline Incidence.MasterGroup Incidence.DetectorElection
  Incidence.FundedBaseline Incidence.ActualCopies DenseFundedCharacters DenseRewrittenFunding Stress
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle AtlasParameterInstances

open Endpoint Installation.PolarGap Installation.NativeAccelerationJets
section SeedCoordinates
open GlobalEmbedding.NormalPolar

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
variable {n p m q r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M]
local notation "IM" => 𝓘(ℝ,Eu n)

private theorem funded_local_polar_frame (f : M → Eu p)
    (hf : ContMDiff IM 𝓘(ℝ,Eu p) ∞ f)
    (hi : ∀ x, Function.Injective (mfderiv IM 𝓘(ℝ,Eu p) f x)) (x₀ : M) :
    let S := fun x => normalSpace (I:=IM) f x
    let U := {x | ‖(S x).starProjection - (S x₀).starProjection‖ < 1}
    IsOpen U ∧ x₀ ∈ U ∧
      ∃ frame : ∀ x, Eu (p-n) ≃ₗᵢ[ℝ] S x,
      ∃ A : M → Eu (p-n) →L[ℝ] Eu p,
        ContMDiffOn IM 𝓘(ℝ,Eu (p-n) →L[ℝ] Eu p) ∞ A U ∧
        ∀ x ∈ U, A x = (S x).subtypeL.comp (frame x).toContinuousLinearEquiv.toContinuousLinearMap := by
  classical
  intro S U
  have size (x) : finrank ℝ (S x) = p-n := by
    simpa only [finrank_euclideanSpace_fin] using immersion_normal_rank (I:=IM) f x (hi x)
  let b := fun x => (stdOrthonormalBasis ℝ (S x)).reindex (finCongr (size x))
  let E := (b x₀).repr.symm
  let B := (S x₀).subtypeL.comp E.toContinuousLinearEquiv.toContinuousLinearMap
  let frame : ∀ x, Eu (p-n) ≃ₗᵢ[ℝ] S x := fun x =>
    if h : ‖(S x).starProjection - (S x₀).starProjection‖ < 1 then
      E.trans (actualNormalPolarEquiv (S x) (S x₀) h)
    else (b x).repr.symm
  let P := fun x => (S x).starProjection
  let T := fun x => actualPolarOperator (P x) (P x₀)
  have smooth : ContMDiff IM 𝓘(ℝ,Eu p →L[ℝ] Eu p) ∞ P :=
    smooth_immersion_normal_projection (I:=IM) f hf hi
  have op : IsOpen U := isOpen_lt ((smooth.continuous.sub continuous_const).norm) continuous_const
  have at₀ : x₀ ∈ U := by simp [U]
  have polar : ContMDiffOn IM 𝓘(ℝ,Eu p →L[ℝ] Eu p) ∞ T U :=
    contMDiffOn_actualPolarOperator IM P (fun _ => P x₀) U smooth.contMDiffOn contMDiffOn_const
      (fun _ hx => hx)
  refine ⟨op,at₀,frame,fun x => (T x).comp B,polar.clm_comp contMDiffOn_const,?_⟩
  intro x hx
  have hx' : ‖(S x).starProjection - (S x₀).starProjection‖ < 1 := hx
  apply ContinuousLinearMap.ext
  intro v
  simp only [frame,dif_pos hx',ContinuousLinearMap.comp_apply]
  change actualPolarOperator (P x) (P x₀) (E v).val = (actualNormalPolarEquiv (S x) (S x₀) hx' (E v)).val
  change actualPolarOperator (S x).starProjection (S x₀).starProjection (E v).val = _
  rw [← actualNormalPolarEquiv_operator (S x) (S x₀) hx']
  simp [ContinuousLinearMap.comp_apply]


private theorem funded_coordinate_isometry {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : Fin q → V) (hg : Orthonormal ℝ g) :
    ∃ L : Eu q →ₗᵢ[ℝ] V, ∀ i, L (EuclideanSpace.basisFun (Fin q) ℝ i) = g i := by
  let b := (EuclideanSpace.basisFun (Fin q) ℝ).toBasis
  let A := b.constr ℝ g
  have eq : A ∘ b = g := funext (fun i => b.constr_basis ℝ _ i)
  exact ⟨A.isometryOfOrthonormal (v:=b) (EuclideanSpace.basisFun (Fin q) ℝ).orthonormal
    (by rw [eq]; exact hg),fun i => b.constr_basis ℝ _ i⟩

/-- Combine all vertical labels and all reference-normal labels in the
specified output order. The spare is the last vertical label. -/
private theorem funded_ordered_coordinates {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (B : Eu r ≃ₗᵢ[ℝ] W) :
    ∃ L : Eu q →ₗᵢ[ℝ] WithLp 2 (Eu (m+1) × W),
      (∀ i, L (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inl i))) =
        WithLp.toLp 2 (EuclideanSpace.basisFun (Fin (m+1)) ℝ i.castSucc,0)) ∧
      L (EuclideanSpace.basisFun (Fin q) ℝ (recipePulseIndex names)) =
        WithLp.toLp 2 (EuclideanSpace.basisFun (Fin (m+1)) ℝ (Fin.last m),0) ∧
      ∀ i, L (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr i)))) =
        WithLp.toLp 2 ((0 : Eu (m+1)),B (EuclideanSpace.basisFun (Fin r) ℝ i)) := by
  classical
  let v := fun i : Fin (m+1) => WithLp.toLp 2 (EuclideanSpace.basisFun (Fin (m+1)) ℝ i,(0:W))
  let z := fun i : Fin r => WithLp.toLp 2 ((0 : Eu (m+1)),B (EuclideanSpace.basisFun (Fin r) ℝ i))
  let ord : Fin m ⊕ Unit ≃ Fin (m+1) :=
    (Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv
  let e := names.trans ((Equiv.sumAssoc (Fin m) Unit (Fin r)).symm.trans
    (Equiv.sumCongr ord (Equiv.refl (Fin r))))
  let g := (Sum.elim v z) ∘ e
  have ortho : Orthonormal ℝ g := by
    refine Orthonormal.comp (v:=Sum.elim v z) ?_ e e.injective
    apply orthonormal_iff_ite.mpr
    rintro (i | i) (j | j)
    · simpa [v,WithLp.prod_inner_apply] using orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin (m+1)) ℝ).orthonormal i j
    · simp [v,z,WithLp.prod_inner_apply]
    · simp [v,z,WithLp.prod_inner_apply]
    · simpa [z,WithLp.prod_inner_apply,B.inner_map_map] using orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin r) ℝ).orthonormal i j
  obtain ⟨L,h⟩ := funded_coordinate_isometry g ortho
  refine ⟨L,?_,?_,?_⟩
  · intro i
    rw [h]
    unfold g e
    rw [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  · rw [h]
    unfold g e recipePulseIndex
    rw [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  · intro i
    rw [h]
    unfold g e
    rw [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl

/-- Read all three types of columns in the actual normal of the graph. -/
private theorem funded_graph_seed_columns {d k : ℕ}
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Fin r)) (data : Recipe M m k)
    (P u : M → Eu d) (height : M → Eu (m+1)) (s : ℝ)
    (hu : ContMDiff IM 𝓘(ℝ,Eu d) ∞ u) (hh : ContMDiff IM 𝓘(ℝ,Eu (m+1)) ∞ height)
    (hi : ∀ x, Injective (mfderiv IM 𝓘(ℝ,Eu d) u x)) (door : ProjectionDoor (n:=n) P u)
    (weak : Fin k → M → Eu d) (hw : ∀ i x,data.weight i x ≠ 0 → weak i x ∈ normalSpace (I:=IM) P x)
    (B : ∀ x, Eu r ≃ₗᵢ[ℝ] normalSpace (I:=IM) P x) :
    let F := Reference.referenceGraph u height s
    let cols := actualGraphColumns data P u height s hi door weak hw
    ∃ S : ∀ x,Eu q →ₗᵢ[ℝ] normalSpace (I:=IM) F x,
      recipeInitialColumns names F S cols.weak = cols ∧
      ∀ x i, (S x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr i))))).val =
        graphSplitReader (actualGraphSlope u height s hi x) (horizontalPolarReader P u door x)
          (WithLp.toLp 2 ((0 : Eu (m+1)),B x (EuclideanSpace.basisFun (Fin r) ℝ i))) := by
  intro F cols
  let N := fun x => normalSpace (I:=IM) F x
  let T := actualGraphSlope u height s hi
  let J := horizontalPolarReader P u door
  let L := fun x => graphSplitReader (T x) (J x)
  choose coords hD using fun x => funded_ordered_coordinates names (B x)
  have mem (x) (v : Eu q) : L x (coords x v) ∈ N x := by
    change L x (coords x v) ∈ normalSpace (I:=IM) (Reference.referenceGraph u height s) x
    rw [actualGraphNormal_eq u height s hu hh hi x]
    exact graphSplitReader_mem (T x) (J x) (coords x v)
  let S : ∀ x,Eu q →ₗᵢ[ℝ] N x := fun x =>
    ⟨((L x).comp (coords x)).toLinearMap.codRestrict (N x) (mem x),
      fun v => ((L x).comp (coords x)).norm_map v⟩
  refine ⟨S,?_,?_⟩
  · have meas : (recipeInitialColumns names F S cols.weak).measured = cols.measured := by
      funext i x
      change L x (coords x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inl i)))) = _
      rw [(hD x).1]
      unfold L
      rw [graphSplitReader_parts,map_zero,add_zero,graphVerticalReader_basis] <;> rfl
    have sp : (recipeInitialColumns names F S cols.weak).spare = cols.spare := by
      funext x
      change L x (coords x (EuclideanSpace.basisFun (Fin q) ℝ (recipePulseIndex names))) = _
      rw [(hD x).2.1]
      unfold L
      rw [graphSplitReader_parts,map_zero,add_zero,graphVerticalReader_basis] <;> rfl
    exact congrArg₂ (fun v p => (⟨v,p,cols.weak⟩ : InitialColumns M _ _ _)) meas sp
  · intro x i
    exact congrArg (fun z => L x z) ((hD x).2.2 i)

end SeedCoordinates


variable {n : ℕ} {pos : 0<n} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {f : M → ReferenceAmbient n}

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Nrm" => normalSpace (I := IM) f

variable («D» : NativeInventory (𝓘(ℝ,CriticalEmbedding.E n)) M n pos) {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)


open GlobalEmbedding.NormalPolar Reference Endpoint
open Installation.PolarGap Installation.NativeAccelerationJets Installation.DonorGramJets
open Installation.FirstJetClass Installation.FiniteStageMetricBudget
open Convergence Convergence.Smoothing
attribute [local instance] FlagStarRows.rewrittenPlaneFintype FlagStarRows.rewrittenFlagFintype
section Complete

local notation "Rows" => Fin («D».beforePulse+1)
local notation "Rest" => Fin ((2*n-1)-n)
local notation "Target" => CriticalEmbedding.E ((2*n-1)+(«D».beforePulse+1))

variable (σ : RetainedSite n («D».beforePulse+1) → M → ℝ)
  (strength : ℝ) (weight : Fin 4 → M → ℝ)
  (u : M → ReferenceAmbient n) (height : M → CriticalEmbedding.E («D».beforePulse+1)) (h₀ : ℝ)
  (hu : ContMDiff (𝓘(ℝ,CriticalEmbedding.E n)) 𝓘(ℝ,ReferenceAmbient n) ∞ u)
  (hh : ContMDiff (𝓘(ℝ,CriticalEmbedding.E n)) 𝓘(ℝ,CriticalEmbedding.E («D».beforePulse+1)) ∞ height)
  (hi : ∀ x, Injective (mfderiv (𝓘(ℝ,CriticalEmbedding.E n)) 𝓘(ℝ,ReferenceAmbient n) u x))
  (door : ProjectionDoor (n := n) f u) (weak : Fin 4 → M → ReferenceAmbient n)
  (hw : ∀ i x, weight i x ≠ 0 → weak i x ∈ (normalSpace (I := (𝓘(ℝ,CriticalEmbedding.E n))) f) x) (hw₁ : ∀ i x, |weight i x| ≤ 1)
  (hunit : ∀ i x, weight i x ≠ 0 → inner ℝ (weak i x) (weak i x) = 1)

local notation "data₁" => strengthRecipe
  (originalPulseRecipe «D» raw z m ρ θ ds ε strength weight)
  (fun i => donorFraction σ (upperSiteLabel (p:=«D».beforePulse+1) (d:=siteColorBound (oldDegree n))) (Fin.castSucc i))
  strength
local notation "graph₀" => Reference.referenceGraph u height h₀
local notation "graphCols" => actualGraphColumns data₁ f u height h₀ hi door weak hw
local notation "graphValid" => actualGraphColumns_valid data₁ f u height h₀ hu hh hi door weak hw hw₁ hunit

variable {q : ℕ} (names : Fin q ≃ Fin «D».beforePulse ⊕ (Unit ⊕ (Fin ((2*n-1)-n))))

include hu hh hw₁ hunit in
/-- The complete seed and the original horizontal basis can be retained
together with smooth ambient readings of every complementary column. -/
theorem elected_smooth_graph_seed (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) (x₀ : M) :
    let U := {x : M | ‖(Nrm x).starProjection-(Nrm x₀).starProjection‖<1}
    IsOpen U ∧ x₀∈U ∧ ∃ B : ∀ x,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
      ∃ S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) graph₀ x,
        recipeInitialColumns names graph₀ S (graphCols).weak=graphCols ∧
        (∀ x (j : Rest),(S x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr j))))).val=
          graphSplitReader (actualGraphSlope u height h₀ hi x) (horizontalPolarReader f u door x)
            (WithLp.toLp 2 ((0 : CriticalEmbedding.E («D».beforePulse+1)),B x (EuclideanSpace.basisFun Rest ℝ j)))) ∧
        ∀ i : Fin q,ContMDiffOn IM 𝓘(ℝ,Target) ∞
          (fun x => (S x (EuclideanSpace.basisFun (Fin q) ℝ i)).val) U := by
  intro U
  obtain ⟨op,hx,B,basis,bsm,beq⟩ := funded_local_polar_frame f hf hiRef x₀
  obtain ⟨S,first,last⟩ := funded_graph_seed_columns names data₁ f u height h₀ hu hh hi door weak hw B
  refine ⟨op,hx,B,S,first,last,?_⟩
  let old := fun x => normalSpace (I:=IM) f x
  let newN := fun x => normalSpace (I:=IM) u x
  have pol : ContMDiffOn IM 𝓘(ℝ,ReferenceAmbient n →L[ℝ] ReferenceAmbient n) ∞
      (fun x => actualPolarOperator (newN x).starProjection (old x).starProjection) U :=
    contMDiffOn_actualPolarOperator IM _ _ U
      (smooth_immersion_normal_projection (I:=IM) u hu hi).contMDiffOn
      (smooth_immersion_normal_projection (I:=IM) f hf hiRef).contMDiffOn (fun x _ => door x)
  have weakSmooth (j : Rest) : ContMDiffOn IM 𝓘(ℝ,Target) ∞
      (fun x => (S x ((EuclideanSpace.basisFun (Fin q) ℝ) (names.symm (.inr (.inr j))))).val) U := by
    let ej := EuclideanSpace.basisFun Rest ℝ j
    let left := (graphLeft (2*n-1) («D».beforePulse+1)).toContinuousLinearMap
    have smooth : ContMDiffOn IM 𝓘(ℝ,Target) ∞
        (fun x => left (actualPolarOperator (newN x).starProjection (old x).starProjection (basis x ej))) U :=
      left.contMDiff.comp_contMDiffOn (pol.clm_apply (bsm.clm_apply contMDiffOn_const))
    apply smooth.congr
    intro x hx
    rw [last,graphSplitReader_parts,map_zero,zero_add,beq x hx]
    change left ((actualNormalPolarEquiv (newN x) (old x) (door x) (B x ej)).val) =
      left (actualPolarOperator (newN x).starProjection (old x).starProjection (B x ej).val)
    rw [← actualNormalPolarEquiv_operator (newN x) (old x) (door x)] <;>
      simp only [ContinuousLinearMap.comp_apply,
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] <;> rfl
  have vert := actualHeightColumns_vertical_contMDiff (N:=(2*n-1)+(«D».beforePulse+1)) rfl
    data₁ f u height h₀ hu hh hi door weak hw
  intro i
  obtain ⟨k,rfl⟩ := names.symm.surjective i
  rcases k with a | (a | a)
  · change ContMDiffOn IM 𝓘(ℝ,Target) ∞ ((recipeInitialColumns names graph₀ S (graphCols).weak).measured a) U
    rw [first]
    exact (vert.1 a).contMDiffOn
  · cases a
    change ContMDiffOn IM 𝓘(ℝ,Target) ∞ (recipeInitialColumns names graph₀ S (graphCols).weak).spare U
    rw [first]
    exact vert.2.contMDiffOn
  · exact weakSmooth a

include hu hh hw₁ hunit in
/-- The same graph has a finite family of complete frames on buffered
reference-normal patches. The covering sets have half the polar gap of
the domains on which every axis is smooth. -/
theorem finite_elected_graph_seed_cover (hf : ContMDiff IM 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x, Injective (mfderiv IM 𝓘(ℝ,ReferenceAmbient n) f x)) :
    let gap := fun a x : M => ‖(Nrm x).starProjection-(Nrm a).starProjection‖
    ∃ J : Finset M, (∀ x,∃ a∈J,gap a x < (1/2:ℝ)) ∧
      ∀ a∈J, IsCompact {x : M | gap a x≤1/2} ∧
        {x : M | gap a x≤1/2}⊆{x | gap a x<1} ∧
        ∃ B : ∀ x,CriticalEmbedding.E ((2*n-1)-n) ≃ₗᵢ[ℝ] Nrm x,
          ∃ S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) graph₀ x,
            recipeInitialColumns names graph₀ S (graphCols).weak=graphCols ∧
            (∀ x (h : Rest),(S x (EuclideanSpace.basisFun (Fin q) ℝ (names.symm (.inr (.inr h))))).val=
              graphSplitReader (actualGraphSlope u height h₀ hi x) (horizontalPolarReader f u door x)
                (WithLp.toLp 2 ((0 : CriticalEmbedding.E («D».beforePulse+1)),B x (EuclideanSpace.basisFun Rest ℝ h)))) ∧
            ∀ i : Fin q,ContMDiffOn IM 𝓘(ℝ,Target) ∞
              (fun x => (S x (EuclideanSpace.basisFun (Fin q) ℝ i)).val) {x | gap a x<1} := by
  classical
  intro gap
  have cont (a : M) : Continuous (gap a) :=
    ((smooth_immersion_normal_projection (I:=IM) f hf hiRef).continuous.sub continuous_const).norm
  let U := fun a : M => {x : M | gap a x<(1/2:ℝ)}
  have cover : (univ : Set M)⊆⋃ a,U a := by
    intro x _
    apply mem_iUnion.mpr
    refine ⟨x,?_⟩
    simp [U,gap]
  obtain ⟨J,all⟩ := isCompact_univ.elim_finite_subcover U (fun a => isOpen_lt (cont a) continuous_const) cover
  refine ⟨J,?_,?_⟩
  · intro x
    obtain ⟨a,ha⟩ := mem_iUnion.mp (all (mem_univ x))
    obtain ⟨mem,hit⟩ := mem_iUnion.mp ha
    exact ⟨a,mem,hit⟩
  · intro a _
    exact ⟨(isClosed_le (cont a) continuous_const).isCompact,fun _ h => lt_of_le_of_lt h (by norm_num : (1/2:ℝ)<1),
      (elected_smooth_graph_seed («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (θ:=θ)
        (ds:=ds) (σ:=σ) (ε:=ε) (strength:=strength) (weight:=weight) (u:=u) (height:=height)
        (h₀:=h₀) (hu:=hu) (hh:=hh) (hi:=hi) (door:=door) (weak:=weak) (hw:=hw) (hw₁:=hw₁)
        (hunit:=hunit) names hf hiRef a).2.2⟩

end Complete

section CompactStart

variable {n m k p q : ℕ} {R : Type*} {X : Type*} [TopologicalSpace X]
  [ChartedSpace (CriticalEmbedding.E n) X] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ X]
local notation "V" => CriticalEmbedding.E n
local notation "W" => CriticalEmbedding.E p
local notation "IX" => 𝓘(ℝ,V)
variable (data : Recipe X m k) (bank : InitialColumns X p m k) (F : X → CriticalEmbedding.E p)
  (S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=𝓘(ℝ,CriticalEmbedding.E n)) F x)
  (e : OpenPartialHomeomorph X (CriticalEmbedding.E n))
  (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,CriticalEmbedding.E n) ∞ X)
local notation "ch" => data.inChart e
local notation "bc" => bank.inChart e
local notation "inv" => (e.symm : V→X)
local notation "axis" => fun (i : Fin q) (y : V) => Subtype.val (S (inv y) ((EuclideanSpace.basisFun (Fin q) ℝ) i))

include he in
/-- One material width on the compact buffer buys the entire seed at
all orders up to the ordinary initial grade, for every subsequent start
of the same physical graph. -/
theorem complete_seed_start_window {J : ℕ} (K Ω : Set V) (compact : IsCompact K) (opened : IsOpen Ω)
    (inside : K⊆Ω) (domain : Ω⊆e.target) (U : Set X) (lies : MapsTo inv Ω U)
    (allSmooth : ∀ i : Fin q,ContMDiffOn IX 𝓘(ℝ,W) ∞
      (fun x => (S x ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val) U)
    (originalSmooth : ContMDiff IX 𝓘(ℝ,W) ∞ F) {Z : Type*} :
    ∃ limit>0,limit≤1 ∧ ∀ r : FiniteInstallationFamily.Scale,(r:ℝ)≤limit → ∀ O : Set V, IsOpen O → O⊆K →
      ∀ (extra : Z → V → W) (cost B' a' slope ε : ℝ),2≤cost →
      OrdinaryStart J ch bc extra (F ∘ inv) O r slope B' a' cost ε →
      OrdinaryStart J ch bc (Sum.elim extra axis) (F ∘ inv) O r slope B' a' cost ε ∧
        ∀ i, ContDiffOn ℝ ∞ (axis i) O ∧ WeightedJetBound (ordinaryGrade J m 0) r O (axis i) cost ∧
          ∀ x∈O,axis i x∈firstJetNormal (fderiv ℝ (F ∘ inv) x) := by
  have smooth (i : Fin q) : ContDiffOn ℝ ∞ (axis i) Ω :=
    ((allSmooth i).comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono domain) lies).contDiffOn
  have unit (i : Fin q) (x : V) : ‖axis i x‖ = 1 := by
    change ‖S (inv x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)‖ = 1
    rw [LinearIsometry.norm_map, (EuclideanSpace.basisFun (Fin q) ℝ).norm_eq_one]
  obtain ⟨limit,positive,one,buy⟩ := exists_initial_material_width (ordinaryGrade J m 0)
    1 1 zero_le_one zero_lt_one (fun _ : Fin q => K) (fun _ => Ω) (fun _ => compact)
    (fun _ => opened) (fun _ => inside) axis smooth (fun i x _ => (unit i x).le)
  refine ⟨limit,positive,one,?_⟩
  intro r hr O op sub extra cost B' a' slope ε hcost old
  have reserve (i : Fin q) : ContDiffOn ℝ ∞ (axis i) O ∧ WeightedJetBound (ordinaryGrade J m 0) r O (axis i) cost ∧
      ∀ x∈O,axis i x∈firstJetNormal (fderiv ℝ (F ∘ inv) x) := by
    have fixed := (buy r hr i).1.2
    refine ⟨(smooth i).mono (sub.trans inside),⟨(by linarith),fun j hj x hx => (fixed.2 j hj x (sub hx)).trans (by linarith only [hcost])⟩,?_⟩
    intro x hx
    rw [chart_firstJetNormal_eq F e he x (domain (inside (sub hx))) ((originalSmooth (inv x)).mdifferentiableAt (by simp))]
    exact (S (inv x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).property
  refine ⟨⟨old.smooth, old.first, old.raw, ?_, old.units, old.pair, old.spare,
    old.amplitude, old.phase, old.shape⟩, reserve⟩
  intro slot
  rcases slot with i | (u | (j | i))
  · exact old.material (.inl i)
  · exact old.material (.inr (.inl u))
  · exact old.material (.inr (.inr j))
  · exact reserve i

end CompactStart
#print axioms finite_elected_graph_seed_cover
#print axioms complete_seed_start_window
end CriticalEmbedding.Coefficients.NativeStress
