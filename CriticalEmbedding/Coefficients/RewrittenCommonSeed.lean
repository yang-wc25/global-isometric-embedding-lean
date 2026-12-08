import CriticalEmbedding.Coefficients.RewrittenFundingSeed
import CriticalEmbedding.Coefficients.RewrittenComplementElection

/-! The full rewritten square table and both disabled complementary tables
on one material parameter, with the same old cutoffs and bank supplies. -/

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

private theorem finiteFamily_rank_iff {J Y : Type*} [Fintype J] [AddCommGroup Y] [Module ℝ Y]
    (row : J → Y) (r : ℕ)
    (dimension : r+Module.finrank ℝ (Fintype.linearCombination ℝ row).ker=Fintype.card J) :
    LinearIndependent ℝ row ↔ r=Fintype.card J := by
  let L : (J → ℝ) →ₗ[ℝ] Y := Fintype.linearCombination ℝ row
  have hk : L.ker=⊥ ↔ Function.Injective L := LinearMap.ker_eq_bot
  have hzero : Module.finrank ℝ L.ker=0 ↔ L.ker=⊥ := Submodule.finrank_eq_zero
  have hinj : LinearIndependent ℝ row ↔ Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination
  change r+Module.finrank ℝ L.ker=Fintype.card J at dimension
  constructor
  · intro h
    have hz := hzero.mpr (hk.mpr (hinj.mp h))
    omega
  · intro h
    exact hinj.mpr (hk.mp (hzero.mp (by omega)))

/-- Independence of a finite family of actual square tensors is open
in the material point, since the fixed atlas table has the same kernel. -/
theorem isOpen_intrinsicSquareIndependent {J : Type*} [Fintype J] (atlas : FiniteJetAtlas I M)
    (b : Module.Basis (Fin n) ℝ E) (F : J → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (F j)) :
    IsOpen {x : M | LinearIndependent ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)} := by
  let A := scalarAtlasTable atlas b F
  have hA : Continuous (fun x => (A x).transpose) := continuous_pi fun i => continuous_pi fun st =>
    (atlasScalarFirst_contMDiff atlas b _ (hf i) st.1).continuous.mul
      (atlasScalarFirst_contMDiff atlas b _ (hf i) st.2).continuous
  have he (x : M) : (A x).rank + Module.finrank ℝ
      (Fintype.linearCombination ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)).ker = Fintype.card J := by
    have h := (A x).mulVecLin.finrank_range_add_finrank_ker
    change (A x).rank + Module.finrank ℝ (scalarAtlasTable atlas b F x).mulVecLin.ker = _ at h
    rw [scalarAtlasTable_kernel atlas b F hf] at h
    simpa [Module.finrank_pi] using h
  have eq : {x : M | LinearIndependent ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x)} =
      {x : M | ((A x).transpose).rank = Fintype.card J} := by
    ext x
    change LinearIndependent ℝ (fun i => intrinsicScalarSquare (I := I) (F i) x) ↔
      ((A x).transpose).rank=Fintype.card J
    rw [Matrix.rank_transpose]
    exact finiteFamily_rank_iff (fun i => intrinsicScalarSquare (I := I) (F i) x) (A x).rank (he x)
  rw [eq]
  exact isOpen_fullRowRank _ hA

/-- Nested cutoffs for both banks, preserving the full row corank on the
whole manifold and the original complementary squares throughout each
closed outer tube. All scalars belong to a single affine raw tuple. -/
theorem ae_rewritten_rows_good (pos : 0 < n) (hn : 12 ≤ n) (hq : f+1 = (n-1).choose 2)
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
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
        let raw := affineGlobalField atlas f₀ (coords t)
        let G := characterPhysicalFields (num u) (fun i => raw (.inl i))
        let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
        let K := intrinsicBankLoss (I := I) pos raw
        ∃ ρ ∈ old, ∃ sf ∈ old, MaterialFlagProgram (I := I) (pointShift c) (originalFields G) ρ sf ∧
        ∃ θ ∈ bank, ∃ sw ∈ bank, NestedBankTubes K (fun _ => univ) θ sw ∧
          let F := scalar layout c G ρ (fun j => raw (.inr (.inl j))) θ (fun a j => raw (.inr (.inr (a,j))))
          rewrittenRowsGood (I := I) (fun i => F (name i)) name (fun a => tsupport (sw a)) := by
  obtain ⟨old,ho,bank,hb,lib,main⟩ := ae_full_rewritten_corank pos hn hq hwidth hnL hnS hsize e idx
    u₀ v₀ atlas coords num f₀ hf b l r hl hr c hc name
  refine ⟨old,ho,bank,hb,lib,?_⟩
  let oldSmooth := {ρ : OldLine n → M → ℝ | ρ ∈ old ∧ ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)}
  letI : Countable oldSmooth := (ho.mono (fun _ h => h.1)).to_subtype
  have hbill : Fintype.card V + 2*(extendedDegree (oldDegree n)+1) ≤ n+1 := by omega
  filter_upwards [main] with u hmain
  intro hw
  have comp (j : oldSmooth) := ae_funded_complements_on_bankLoss pos (by omega) hbill l r hl hr c hc name
    (num u) hw j.val j.property.2 0 (fun _ => contMDiff_const) (fun _ _ => le_rfl) atlas coords f₀ hf b
  filter_upwards [hmain hw,ae_all_iff.mpr comp] with t hrow hcomp
  intro raw G layout K
  obtain ⟨ρ,hρ,sf,hsf,prog,hK,hd,hshort,hlong,hnest⟩ := hrow
  let supply (j : Edge (oldIncidence pos)) := raw (.inr (.inl j))
  let paid (a : Fin 2) (j : PaidName (Quints n) (Triples n)) := raw (.inr (.inr (a,j)))
  let F₀ := scalar layout c G ρ supply 0 paid
  let O (a : Fin 2) := {x : M | LinearIndependent ℝ (fun j : {i : Fin (f+1) // i ∉ fundedPositions name a} =>
    intrinsicScalarSquare (I := I) (F₀ (name j.val)) x)}
  have hsraw i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff atlas (coords t) i)
  have hG i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (G i) := linearMaterialPotential_smooth _ _ (fun _ => hsraw _)
  have hs₀ (j) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F₀ j) :=
    (rewrittenScalar_atlasFirstFamily atlas b layout (fun _ : ℝ => c) (fun _ => continuous_const)
      (fun i _ => G i) (fun i => AtlasFirstFamily.fixed atlas b _ (hG i)) ρ supply 0 paid
      prog.smooth (fun _ => hsraw _) (fun _ => contMDiff_const) (fun _ _ => hsraw _) j).1 0
  have hO a : IsOpen (O a) := isOpen_intrinsicSquareIndependent atlas b _ (fun j => hs₀ (name j.val))
  have hKO a : K a ⊆ O a := by
    intro x hx
    obtain ⟨z,hxz,_⟩ := atlas.covers x
    exact hcomp ⟨ρ,hρ,prog.smooth⟩ sf prog z x hxz a hx (hshort z x hxz) (hlong x)
  obtain ⟨θ,hθ,sw,hsw,tubes,hfull⟩ := hnest O hO hKO
  refine ⟨ρ,hρ,sf,hsf,prog,θ,hθ,sw,hsw,⟨tubes.core,tubes.inner,fun _ => subset_univ _,tubes.disjoint⟩,hfull,?_⟩
  intro a x hx
  have he := tubes.outer a hx
  change LinearIndependent ℝ _ at he
  have eq (j : {i : Fin (f+1) // i ∉ fundedPositions name a}) :=
    complement_on_tube pos layout c name G hG ρ supply paid (fun _ _ => hsraw _)
      θ sw (fun d => (lib.1 _ hθ d).1) (fun d y => ((lib.1 _ hθ d).2 ⟨y,rfl⟩).1) tubes a x hx j.val j.property
  let J := {i : Fin (f+1) // i ∉ fundedPositions name a}
  let actual (i : J) := intrinsicScalarSquare (I := I) (scalar layout c G ρ supply θ paid (name i.val)) x
  let disabled (i : J) := intrinsicScalarSquare (I := I) (F₀ (name i.val)) x
  have same : actual=disabled := funext fun i => eq i
  change LinearIndependent ℝ disabled at he
  change LinearIndependent ℝ actual
  exact same.symm ▸ he

#print axioms ae_rewritten_rows_good

end CriticalEmbedding.Coefficients.FlagStarRows
