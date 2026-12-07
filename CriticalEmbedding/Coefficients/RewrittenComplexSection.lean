import CriticalEmbedding.Coefficients.RewrittenFundedSections
import CriticalEmbedding.Coefficients.IntegralSparseWindow

/-!
# Complex sparse tests for the actual rewritten firsts

The old-line and bank interventions change material firsts by terms
containing the values and derivatives of the fixed cutoffs. These tests
use that full rewritten jet map. A countable cutoff library is fixed
before either numerical or raw parameters are elected. The conclusion
holds at every material point for its actual active pattern and for
every complex plane of codimension at most two.
-/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.LargeSupport Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

section Rewritten

variable {D S O U A L B R J E H M T : Type*} [Fintype D] [Fintype S] [Fintype O] [Fintype U]
  [Fintype A] [Fintype L] [Fintype B] [Fintype R] [Fintype J] [Countable T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n p q d v h a : ℕ}

/-- The bounded complex stratum is charged on the original real raw
slice after fixing the numerical point. The rewritten first map is
surjective in those same raw parameters. -/
theorem rewritten_bounded_complex_null (C : ℕ) (hn : (nineGraph_realBudget C).choose ≤ n)
    (ha : n-2 ≤ a) (han : a ≤ n) (idx : RegisteredInputs L R U J × Fin n ≃ Fin d)
    (ord : Fin v ≃ RegisteredNames O A B J) (w : JointNumberSpace O U A L B R)
    (star : Fin v → Finset (Fin v)) (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (hdegree : ∀ j, (star j).card ≤ Δ+1) (hw : smallNumericalRegisters (J := J) (10000*(Δ+1)) w)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ S))
    (f₀ : D ⊕ S → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (center : M) (act : S → Prop)
    (base : ScalarJets D E → S → E →L[ℝ] ℝ) (hb : ∀ i, ContDiff ℝ ∞ (fun j => base j i))
    (ρ : S → M → ℝ) (hρ : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i))
    (b : Module.Basis (Fin n) ℝ E) (names : RegisteredInputs L R U J ↪ D ⊕ S) :
    let V := rewriteOpen (I := I) center act ρ
    let F := fixedFirsts atlas coords f₀ center act base ρ b names
    let P := fun z => actualSparseColumns ord w (F z)
    volume (Prod.fst '' {z ∈ univ ×ˢ V |
      ∃ H₀ : Matrix (Fin a) (Fin n) ℂ, H₀.rank = a ∧ ∃ Z : Matrix (Fin v) (Fin v) ℂ,
        Z.IsSymm ∧ Z ≠ 0 ∧ (∀ i j, j ∉ star i → Z i j = 0) ∧ 17 ≤ Z.rank ∧ Z.rank ≤ 10000 ∧
          (H₀*P z)*Z*(H₀*P z).transpose = 0}) = 0 := by
  intro V F P
  obtain ⟨hV,hs,hl⟩ := fixedFirsts_regular atlas coords f₀ hf center act base hb ρ hρ b names
  let L₀ := flattenRealMaterialColumns idx
  let raw := fun z : (Fin p → ℝ) × E => L₀ (F z)
  have hraw : ContDiffOn ℝ ∞ raw (univ ×ˢ V) := L₀.contDiff.comp_contDiffOn hs
  have hsub (z : (Fin p → ℝ) × E) (hz : z ∈ univ ×ˢ V) :
      Surjective (fderiv ℝ (fun t => raw (t,z.2)) z.1) := by
    have hd := (hs.contDiffAt ((isOpen_univ.prod hV).mem_nhds hz)).differentiableAt (by simp)
    have hslice : DifferentiableAt ℝ (fun t => F (t,z.2)) z.1 :=
      DifferentiableAt.comp (f := fun t : Fin p → ℝ => (t,z.2)) (g := F) z.1 hd
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2).differentiableAt
    change Surjective (fderiv ℝ (fun t => L₀ (F (t,z.2))) z.1)
    have derivative : fderiv ℝ (fun t => L₀ (F (t,z.2))) z.1 =
        L₀.comp (fderiv ℝ (fun t => F (t,z.2)) z.1) := by
      simpa only [Function.comp_def] using
        (L₀.hasFDerivAt.comp z.1 hslice.hasFDerivAt).fderiv
    rw [derivative]
    exact (flattenRealMaterialColumns_surjective idx).comp (hl z.1 z.2 hz.2)
  have hE : Module.finrank ℝ E = n := by simpa using Module.finrank_eq_card_basis b
  have result := allComplexPlanes_boundedSparse_projection_null C hn han ha Δ hΔ star hdegree idx ord
    (fun o l => w (.inl (o,l))) (fun o r => w (.inr (.inl (o,r))))
    (fun o u => w (.inr (.inr (.inl (o,u))))) (fun a l => w (.inr (.inr (.inr (.inl (a,l))))))
    (fun a r => w (.inr (.inr (.inr (.inr (a,r)))))) hw (univ ×ˢ V)
    (isOpen_univ.prod hV) raw hraw hsub (by rw [hE]; omega)
  dsimp only at result ⊢
  simpa only [raw,L₀,P,fixedRegistered_eq_actualSparseColumns] using result

/-- The real rank-two and complex rank-sixteen exclusions hold together
on a common numerical section and one common original raw section, for
every member of the predetermined countable intervention library. -/
theorem ae_rewritten_realTwoComplexSixteen
    (C : ℕ) (hn : max (sparseCommonTail C) (absoluteBoundedSparseGramFee C).choose ≤ n)
    (Δ : ℕ) (hΔ : Δ ≤ C*(Nat.sqrt n+1))
    (joint : FullJointCells O U A L B R J n ≃ Fin q)
    (idx : RegisteredInputs L R U J × Fin n ≃ Fin d) (ord : Fin v ≃ RegisteredNames O A B J)
    (o : Fin (selectedRegisterWidth n) ↪ U) (l : Fin (selectedRegisterWidth n) ↪ L)
    (s : Fin (selectedRegisterWidth n) ↪ R)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (D ⊕ S))
    (num : (Fin h → ℝ) ≃L[ℝ] JointNumberSpace O U A L B R) (f₀ : D ⊕ S → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E)
    (names : RegisteredInputs L R U J ↪ D ⊕ S)
    (act : T → S → Prop) (base : T → JointNumberSpace O U A L B R → ScalarJets D E → S → E →L[ℝ] ℝ)
    (hb : ∀ j i, ContDiff ℝ ∞ (fun z : JointNumberSpace O U A L B R × ScalarJets D E => base j z.1 z.2 i))
    (ρ : T → S → M → ℝ) (hρ : ∀ j i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ j i)) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)), smallNumericalRegisters (J := J) (10000*(Δ+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ j : T, ∀ c : atlas.centers,
      ∀ x ∈ rewriteOpen (I := I) (c : M) (act j) (ρ j),
        let first := fixedFirsts atlas coords f₀ (c : M) (act j) (base j (num u)) (ρ j) b names (t,x)
        ∀ g : SparseStarMenu n v C Δ, realTwoComplexSixteen g.val (realSparseMaterialColumns ord (num u) first) := by
  let a := n-2
  let C₀ := (sparseJointSplit h p).trans (num.prodCongr coords)
  let Test := (T × atlas.centers) × SparseStarMenu n v C Δ
  let V (j : T) (c : atlas.centers) := rewriteOpen (I := I) (c : M) (act j) (ρ j)
  let readJoint (j : T) (c : atlas.centers) := affineRewriteRaw atlas C₀ f₀ (c : M) (act j) (base j) (ρ j)
  let out := (assemblePhysicalJet joint).comp (orderedFirstRead b names)
  let PJ (j : T) (c : atlas.centers) (z : (Fin (h+p) → ℝ) × E) :=
    jointFullMaterial joint ord (realCoefficientSlice q (out (readJoint j c z)))
  let big (i : Test) := Prod.fst '' {z ∈ univ ×ˢ V i.1.1 i.1.2 |
    ∃ G : Matrix (Fin a) (Fin n) ℂ, G.rank = a ∧ ∃ Z : Matrix (Fin v) (Fin v) ℂ,
      Z.IsSymm ∧ 10000 < Z.rank ∧ (∀ s t, t ∉ i.2.val s → Z s t = 0) ∧
        (G*PJ i.1.1 i.1.2 z)*Z*(G*PJ i.1.1 i.1.2 z).transpose = 0}
  have htail := (le_max_left _ _).trans hn
  have hnN : (nineGraph_realBudget C).choose ≤ n := by dsimp [sparseCommonTail] at htail; omega
  have hnL : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n := by
    dsimp [sparseCommonTail] at htail
    omega
  have hbig (i : Test) : volume (big i) = 0 :=
    rewritten_large_sparse_null C hnL (a := a) le_rfl (Nat.sub_le _ _) joint ord o l s i.2.val Δ hΔ
      i.2.property.1 i.2.property.2 atlas C₀ f₀ hf (i.1.2 : M) (act i.1.1) (base i.1.1)
      (hb i.1.1) (ρ i.1.1) (hρ i.1.1) b names
  have large := (measurePreserving_jointParameterCoordinates h p).quasiMeasurePreserving.ae
    (measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hbig))
  have sectionGood := Measure.ae_ae_of_ae_prod
    (p := fun z => jointParameterCoordinates h p z ∉ ⋃ i, big i) large
  filter_upwards [sectionGood] with u hlarge
  intro hw
  have hbase (j : T) (i : S) : ContDiff ℝ ∞ (fun z => base j (num u) z i) :=
    (hb j i).comp (contDiff_const.prodMk contDiff_id)
  let read (j : T) (c : atlas.centers) := fixedFirsts atlas coords f₀ (c : M) (act j) (base j (num u)) (ρ j) b names
  let P (j : T) (c : atlas.centers) (z : (Fin p → ℝ) × E) := realSparseMaterialColumns ord (num u) (read j c z)
  let PC (j : T) (c : atlas.centers) (z : (Fin p → ℝ) × E) := actualSparseColumns ord (num u) (read j c z)
  let small (i : Test) := Prod.fst '' {z ∈ univ ×ˢ V i.1.1 i.1.2 |
    ∃ G : Matrix (Fin a) (Fin n) ℂ, G.rank = a ∧ ∃ Z : Matrix (Fin v) (Fin v) ℂ,
      Z.IsSymm ∧ Z ≠ 0 ∧ (∀ j k, k ∉ i.2.val j → Z j k = 0) ∧ 17 ≤ Z.rank ∧ Z.rank ≤ 10000 ∧
        (G*PC i.1.1 i.1.2 z)*Z*(G*PC i.1.1 i.1.2 z).transpose = 0}
  let realBad (i : Test) := Prod.fst '' {z ∈ univ ×ˢ V i.1.1 i.1.2 | ∃ Z : Matrix (Fin v) (Fin v) ℝ,
    Z.IsSymm ∧ Z ≠ 0 ∧ (∀ j k, k ∉ i.2.val j → Z j k = 0) ∧ 3 ≤ Z.rank ∧ Z.rank ≤ 10000 ∧
      P i.1.1 i.1.2 z*Z*(P i.1.1 i.1.2 z).transpose = 0}
  have hsmall (i : Test) : volume (small i) = 0 :=
    rewritten_bounded_complex_null C hnN (a := a) le_rfl (Nat.sub_le _ _) idx ord (num u) i.2.val
      Δ hΔ i.2.property.1 hw atlas coords f₀ hf (i.1.2 : M) (act i.1.1) (base i.1.1 (num u))
      (hbase i.1.1) (ρ i.1.1) (hρ i.1.1) b names
  have hreal (i : Test) : volume (realBad i) = 0 :=
    rewritten_bounded_sparse_null C ((le_max_right _ _).trans hn) ord (num u) i.2.val Δ hΔ i.2.property.1
      hw atlas coords f₀ hf (i.1.2 : M) (act i.1.1) (base i.1.1 (num u)) (hbase i.1.1)
      (ρ i.1.1) (hρ i.1.1) b names
  filter_upwards [hlarge,measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hsmall),
    measure_eq_zero_iff_ae_notMem.mp (measure_iUnion_null hreal)] with t hL hS hR
  intro j c x hx
  dsimp only
  intro g
  let z := jointParameterCoordinates h p (u,t)
  let φ := algebraMap ℝ ℂ
  have hc : C₀ z = (num u,coords t) := congrArg (num.prodCongr coords) (sparseJointSplit_pair u t)
  have hout : orderedFirstRead b names (readJoint j c (z,x)) = (num u,read j c (t,x)) := by
    change orderedFirstRead b names (rewriteRead (act j) (base j) _ _
      ((C₀ z).1,affineGlobalChartJets atlas f₀ (extChartAt I (c : M)).symm ((C₀ z).2,x))) = _
    rw [hc]
    rfl
  have hP : PJ j c (z,x) = PC j c (t,x) := by
    change jointFullMaterial joint ord (realCoefficientSlice q (assemblePhysicalJet joint
      (orderedFirstRead b names (readJoint j c (z,x))))) = _
    rw [hout]
    exact jointFullMaterial_eq_actualSparseColumns joint ord _ _
  have hmap : (P j c (t,x)).map φ = PC j c (t,x) := realSparseMaterialColumns_map _ _ _
  have complexBound (a' : ℕ) (ha' : n-2 ≤ a') (G : Matrix (Fin a') (Fin n) ℂ) (hG : G.rank = a')
      (Z : Matrix (Fin v) (Fin v) ℂ) (hZ : Z.IsSymm) (hstar : ∀ s k, k ∉ g.val s → Z s k = 0)
      (hz : (G*(P j c (t,x)).map φ)*Z*(G*(P j c (t,x)).map φ).transpose = 0) : Z.rank ≤ 16 := by
    apply allLargerPlanes_sparseRank (a := a) ((P j c (t,x)).map φ) Z ha' _ G hG hz
    intro H₀ hH hzero
    rw [hmap] at hzero
    have hmax : Z.rank ≤ 10000 := by
      by_contra! hbigRank
      apply hL (mem_iUnion.mpr ⟨((j,c),g),(z,x),
        ⟨⟨mem_univ _,hx⟩,H₀,hH,Z,hZ,hbigRank,hstar,?_⟩,rfl⟩)
      rw [hP]
      exact hzero
    by_contra! hseventeen
    have hnz : Z ≠ 0 := by intro he; simp [he] at hseventeen
    exact hS (mem_iUnion.mpr ⟨((j,c),g),(t,x),
      ⟨⟨mem_univ _,hx⟩,H₀,hH,Z,hZ,hnz,hstar,by omega,hmax,hzero⟩,rfl⟩)
  refine ⟨?_,complexBound⟩
  intro Z hZ hstar hz
  have hsym : (Z.map φ).IsSymm := by ext i k; exact congrArg φ (hZ.apply i k)
  have hsupp (i k : Fin v) (hk : k ∉ g.val i) : Z.map φ i k = 0 := by
    simp [Matrix.map_apply,hstar i k hk]
  have hz' : (P j c (t,x)).map φ * Z.map φ * ((P j c (t,x)).map φ).transpose = 0 := by
    have hzP : P j c (t,x)*Z*(P j c (t,x)).transpose = 0 := hz
    have hh := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A.map φ) hzP
    have htranspose (A : Matrix (Fin n) (Fin v) ℝ) :
        A.transpose.map φ = (A.map φ).transpose := rfl
    simpa only [Matrix.map_mul,Matrix.map_zero _ (map_zero _),htranspose] using hh
  have hcomplex := complexBound n (Nat.sub_le _ _) 1 (by simp) (Z.map φ) hsym hsupp (by simpa using hz')
  have hbound := (realMatrixRank_le_complexRank Z).trans hcomplex
  by_contra! hthree
  have hnz : Z ≠ 0 := by intro he; simp [he] at hthree
  exact hR (mem_iUnion.mpr ⟨((j,c),g),(t,x),
    ⟨⟨mem_univ _,hx⟩,Z,hZ,hnz,hstar,by omega,by omega,hz⟩,rfl⟩)

end Rewritten

section Physical

open Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedInventory Incidence.FundedGraph Incidence.PhysicalRegister

variable {I₀ V U M E H : Type*} [Fintype I₀] [Fintype V] [Fintype U] {q n v p h k d : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (hn : 0 < n) :
    Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n hn)) := Fintype.ofFinite _

/-- These are the complete effective firsts, including the moved old
edge slots and the funded bank slots. The matrix depends on the actual
cutoffs, raw values and raw firsts. -/
def programSparseTests (pos : 0 < n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ) (w : CharacterNumbers n U V (Bank n))
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (raw : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (x : M)
    (β : Module.Basis (Fin n) ℝ (TangentSpace I x)) : Prop :=
  let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  let names := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let act := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n)
    (activeLine ρ x) (fun a => θ a x ≠ 0)
  let atoms := effectiveAtoms layout c (physicalWeights w) ρ θ act raw
  let fields := characterPhysicalFields w (fun j => atoms (names j))
  let P := (basisFirstMatrix β (fun j => intrinsicScalarFirst (I := I) (fields j) x)).submatrix id e
  ∀ g : SparseStarMenu n v 6000000000 (extendedDegree (oldDegree n)), realTwoComplexSixteen g.val P

/-- No new raw tuple is drawn after the old flag or the bank cores are
known. Every smooth member of the preselected old library and every
member of the preselected bank library is covered by the same conull
set. The active pattern may vary with the material point. -/
theorem ae_program_sparse_tests (pos : 0 < n)
    (hn : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n)
    (e : Fin v ≃ PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))
    (joint : FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ Edge (oldIncidence pos))) n ≃ Fin k)
    (idx : RegisteredInputs V V U (Free n (I₀ ⊕ Edge (oldIncidence pos))) × Fin n ≃ Fin d)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (atlas : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters atlas (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (l r : Fin 2 → Triples n → ℝ) (hl : ∀ a j, l a j ≠ 0) (hr : ∀ a j, r a j ≠ 0)
    (c : Edge (oldIncidence pos) → ℝ)
    (old : Set (OldLine n → M → ℝ)) (hold : old.Countable)
    (bank : Set (Fin 2 → M → ℝ)) (hbank : bank.Countable)
    (banklib : BankCutoffLibrary (I := I) bank) :
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos)))
        (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
        ∀ ρ ∈ old, (∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)) → ∀ θ ∈ bank,
        ∀ center : atlas.centers, ∀ x (hx : x ∈ (extChartAt I (center : M)).source),
          programSparseTests (I := I) pos e l r hl hr c (num u) ρ θ
            (affineGlobalField atlas f₀ (coords t)) x (materialChartBasis b hx) := by
  let F := {ρ : OldLine n → M → ℝ | ρ ∈ old ∧ ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ i)}
  letI : Countable F := (hold.mono (fun _ h => h.1)).to_subtype
  letI : Countable bank := hbank.to_subtype
  let T := (F × bank) × (Option (OldLine n) × (Fin 2 → Bool))
  let act (j : T) := activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n)
    j.2.1 (fun a => j.2.2 a = true)
  let cut (j : T) := slotCutoff (inc := oldIncidence pos) (Q := Quints n) (T := Triples n) j.1.1.val j.1.2.val
  let allNames := materialInputOrder (inc := oldIncidence pos) (I₀ := I₀) (V := V) (U := U) (Q := Quints n) (T := Triples n)
  let layout := fun a => namedLayout (count n) (colors n) (l a) (r a) (hl a) (hr a)
  let Δ := extendedDegree (oldDegree n)
  let weights (w : CharacterNumbers n U V (Bank n)) := physicalWeights (I₀ := I₀) w
  let ord := e.trans channel
  have hΔ : Δ ≤ 6000000000*(Nat.sqrt n+1) :=
    (retained_extendedDegree pos).trans (Nat.mul_le_mul_right _ (by norm_num))
  have tests := ae_rewritten_realTwoComplexSixteen 6000000000 hn Δ hΔ joint idx ord u₀ v₀ v₀
    atlas coords num f₀ hf b allNames act (fun _ => slotBase layout c weights)
    (fun _ i => slotBase_smooth layout c weights physicalWeights_smooth i) cut (by
      intro j i
      rcases i with e | z
      · exact j.1.1.property.2 _
      · exact (banklib.1 _ j.1.2.property _).1)
  filter_upwards [tests] with u hu
  intro hw
  filter_upwards [hu hw] with t ht
  intro ρ hρ hρsmooth θ hθ center x hx
  let j : T := ((⟨ρ,hρ,hρsmooth⟩,⟨θ,hθ⟩),(activeLine ρ x,fun a => decide (θ a x ≠ 0)))
  have ha : act j = activeSupply (inc := oldIncidence pos) (Q := Quints n) (T := Triples n)
      (activeLine ρ x) (fun a => θ a x ≠ 0) := by
    funext i
    rcases i with e | z
    · rfl
    · simp [act,j,activeSupply]
  have hθsmooth a := (banklib.1 θ hθ a).1
  have hy : extChartAt I (center : M) x ∈ rewriteOpen (I := I) (center : M) (act j) (cut j) := by
    rw [ha]
    exact activeSupply_at ρ θ (fun a z => ((banklib.1 θ hθ a).2 ⟨z,rfl⟩).1) (center : M) x hx
  have result := ht j center _ hy
  let raw := affineGlobalField atlas f₀ (coords t)
  let atoms := effectiveAtoms layout c (physicalWeights (num u)) ρ θ (act j) raw
  let fields := characterPhysicalFields (num u) (fun i => atoms (allNames i))
  let P := basisFirstMatrix (materialChartBasis b hx) (fun i => intrinsicScalarFirst (I := I) (fields i) x)
  have hid := physical_effective_table pos atlas coords f₀ hf layout c (num u) ρ θ hρsmooth hθsmooth
    (act j) (center : M) t x hx b e
  change realSparseMaterialColumns ord (num u)
    (fixedFirsts atlas coords f₀ (center : M) (act j) (slotBase layout c weights (num u)) (cut j)
      b allNames (t,extChartAt I (center : M) x)) = P.submatrix id e at hid
  dsimp only at result
  rw [hid] at result
  simpa only [programSparseTests,P,fields,atoms,raw,ha] using result

end Physical

#print axioms ae_rewritten_realTwoComplexSixteen
#print axioms ae_program_sparse_tests

end CriticalEmbedding.Coefficients.FlagStarRows
