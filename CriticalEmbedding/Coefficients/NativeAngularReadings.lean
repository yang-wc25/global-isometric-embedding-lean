import CriticalEmbedding.Coefficients.NativeFourierElection
import CriticalEmbedding.Coefficients.Continuation.StrongPhysicalDetection
import CriticalEmbedding.Stress.CharacterHarmonicVariation
import CriticalEmbedding.Stress.SharedLineJointRank

/-! Actual distinguishing and varying labels of the elected old characters.
The second angular reading acts on its own held kernel. Both rows of the
coefficient variation act on the same four-harmonic sphere tangents. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Manifold Filter Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding Continuation Stress
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ R U Flag E H M : Type*} [Fintype I₀] [Fintype R] [Fintype U] [Fintype Flag]
  {n q : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

theorem masterSlowMap_smooth {pos : 0<n} (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j)) :
    ContMDiff I 𝓘(ℝ,Fin (n/20) → ℝ) ∞ (masterSlowMap axis raw) := by
  apply contMDiff_pi_module_iff.mpr
  intro j
  rcases h : axis.symm j with v | (v | u) <;> simpa only [masterSlowMap,h] using hf _

theorem oldScalar_eq_integer_read {pos : 0<n} (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (l : OldLine n) (x : M) :
    characterPhysicalFields (z.integerRead axis) (fun j => raw (.inl j)) (.inl (.inl l)) x =
      dotProduct (fun j => (z.oldRows l j : ℝ)) (masterSlowMap axis raw x) := by
  unfold dotProduct
  rw [← axis.sum_comp (fun j => (z.oldRows l j : ℝ)*masterSlowMap axis raw x j)]
  simp [characterPhysicalFields,numericalScalar,linearMaterialPotential,characterReadingMatrix,
    registerCoefficientMatrix,channel,SparseIntegerCharacters.integerRead,packCharacterNumbers,
    masterSlowMap,Fintype.sum_sum_type]

theorem oldAngle_on_material {pos : 0<n} (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin)
    (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ) (l : OldLine n) (s : ℝ) (x : M) :
    markedIntegerAngle (z.oldRows l) (physicalTorusPhase (masterSlowMap axis raw) s x) =
      ((characterPhysicalFields (z.integerRead axis) (fun j => raw (.inl j)) (.inl (.inl l)) x/s : ℝ) : Real.Angle) := by
  rw [oldScalar_eq_integer_read]
  exact physicalIntegerCharacter (z.oldRows l) (masterSlowMap axis raw) s x

theorem elected_material_varying {pos : 0<n} (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin) (raw : Original n I₀ R U ⊕ Supplies pos → M → ℝ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j)) (s : ℝ) (hs : 0<s) (x : M) (u : TangentSpace I x)
    (hn : mvfderiv I (masterSlowMap axis raw) x u ≠ 0) :
    let opt (l : OldLine n) := characterPhysicalFields (z.integerRead axis) (fun j => raw (.inl j)) (.inl (.inl l))
    let varying := Finset.univ.filter fun l => mvfderiv I (fun y => opt l y/s) x u ≠ 0
    4*n-n/20+1 ≤ varying.card ∧ ∃ S ⊆ varying, S.card=(31*n+9)/10 := by
  intro opt varying
  have he (l : OldLine n) : opt l = fun y => dotProduct (fun j => (z.oldRows l j:ℝ)) (masterSlowMap axis raw y) :=
    funext (oldScalar_eq_integer_read axis z raw l)
  simpa only [varying,he] using twoBatchPhysicalVaryingLabels z.oldRows z.primeTests.fullMinor (masterSlowMap axis raw)
    s hs x u ((masterSlowMap_smooth axis raw hf).mdifferentiable (by simp) x) hn

abbrev FourEnergy := EuclideanSpace ℝ (Fin 4)

def electedReadings (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (T : OldLine n → FourEnergy ≃ₗ[ℝ] FourEnergy)
    (θ φ : Fin (n/20) → Real.Angle) (l : OldLine n) : Fin 2 → FourEnergy :=
  ![T l (fourHarmonicColumn (markedIntegerAngle (A l) θ)),T l (fourHarmonicColumn (markedIntegerAngle (A l) φ))]

theorem distinguishing_four_columns (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (hA : ElectedOldRowTests n A)
    (T : OldLine n → FourEnergy ≃ₗ[ℝ] FourEnergy) (θ φ : Fin (n/20) → Real.Angle) (hne : θ ≠ φ) :
    ∃ s : Finset (OldLine n), s.card=7*n/5 ∧ ∀ i ∈ s,
      markedIntegerAngle (A i) θ ≠ markedIntegerAngle (A i) φ ∧ LinearIndependent ℝ (electedReadings A T θ φ i) := by
  let live := Finset.univ.filter fun i => markedIntegerAngle (A i) θ ≠ markedIntegerAngle (A i) φ
  have hc : 7*n/5 ≤ live.card := by
    apply (hA.angleCount θ φ hne).trans
    apply Finset.card_le_card
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have detects := (Finset.mem_filter.mp hi).2
    exact fun heq => detects (show integerRowCharacter (A i) θ = integerRowCharacter (A i) φ from heq)
  obtain ⟨s,hs,hcount⟩ := Finset.exists_subset_card_eq hc
  refine ⟨s,hcount,?_⟩
  intro i hi
  have h := (Finset.mem_filter.mp (hs hi)).2
  exact ⟨h,(fourHarmonic_energy_coordinates (T i)).2.2.2 _ _ h⟩

def varyingTorusRows (A : Matrix (OldLine n) (Fin (n/20)) ℤ) («ω» : Fin (n/20) → ℝ) : Finset (OldLine n) :=
  Finset.univ.filter fun i => markedIntegerRate (A i) «ω» ≠ 0

theorem varying_torus_count (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (hA : ElectedOldRowTests n A)
    («ω» : Fin (n/20) → ℝ) (hω : «ω» ≠ 0) : (31*n+9)/10 ≤ (varyingTorusRows A «ω»).card := by
  let dead (i : OldLine n) : Prop := dotProduct (fun j => (A i j : ℝ)) «ω» = 0
  have lost : (Finset.univ.filter dead).card < n / 20 := by
    apply lt_of_le_of_lt _ (hA.tangentCounts «ω» hω).1
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have kept : (Finset.univ.filter (fun i => ¬ dead i)).card ≤ (varyingTorusRows A «ω»).card := by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (OldLine n))) dead
  have card : (Finset.univ : Finset (OldLine n)).card = 4*n := by
    simp only [Finset.card_univ, OldLine, RetainedOldLineName, Fintype.card_sum, Fintype.card_fin]
    omega
  rw [card] at total
  omega

section Joint

variable {W₀ W₁ F : Type*} [NormedAddCommGroup W₀] [NormedSpace ℝ W₀] [FiniteDimensional ℝ W₀]
  [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
private theorem actual_joint_rank_core (hn : 100 ≤ n) (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (hA : ElectedOldRowTests n A) (row₀ : OldLine n → Module.Dual ℝ W₀) (row₁ : OldLine n → Module.Dual ℝ W₁)
    (κ : ℝ) (hκ : 0<κ)
    (hf₀ : ∀ s : Finset (OldLine n), s.card=(31*n+9)/10 → ∀ w, κ*‖w‖^2 ≤ ∑ i ∈ s,(row₀ i w)^2)
    (hf₁ : ∀ s : Finset (OldLine n), s.card=(31*n+9)/10 → ∀ w, κ*‖w‖^2 ≤ ∑ i ∈ s,(row₁ i w)^2)
    (hsecond : 2*n-1 ≤ Module.finrank ℝ W₁)
    (T : OldLine n → FourEnergy ≃ₗ[ℝ] FourEnergy) (θ φ : Fin (n/20) → Real.Angle) (hne : θ ≠ φ)
    (C : OldLine n → FourEnergy →ₗ[ℝ] F) (hc : ∀ i, 3 ≤ Module.finrank ℝ (C i).range) (l : F) (hl : l ≠ 0) :
    let r := electedReadings A T θ φ
    Module.finrank ℝ W₀ + 2*(n/20)+8 < Module.finrank ℝ
      (((scalarIncidenceVariation row₀ l (fun i => r i 0)).domRestrict (sphereCoefficientTangents C)).prod
       ((scalarIncidenceVariation row₁ l (fun i => r i 1)).domRestrict (sphereCoefficientTangents C))).range := by
  intro r
  obtain ⟨s,hs,good⟩ := distinguishing_four_columns A hA T θ φ hne
  have hcount : (31*n+9)/10 ≤ Fintype.card (OldLine n) := by
    simp only [OldLine,RetainedOldLineName,Fintype.card_sum,Fintype.card_fin]; omega
  have h := shared_left_joint_rank_of_named_gram row₀ row₁ C l hl r s
    (fun i => (fourHarmonic_energy_coordinates (T i)).1 _) (fun i hi => (good i hi).2) hc
    ((31*n+9)/10) (by omega) hcount κ κ hκ hκ hf₀ hf₁
  have bill := distinguishingScoreDimension hn
  omega

/-- Joint incidence rank on the actual two held fibers. The first
coefficient variation is held fixed when paying the second-mark excess. -/
theorem actual_two_mark_joint_rank (hn : 100 ≤ n) (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (hA : ElectedOldRowTests n A) (row₀ : OldLine n → Module.Dual ℝ W₀) (row₁ : OldLine n → Module.Dual ℝ W₁)
    (κ : ℝ) (hκ : 0<κ)
    (hf₀ : ∀ s : Finset (OldLine n), s.card=(31*n+9)/10 → ∀ w, κ*‖w‖^2 ≤ ∑ i ∈ s,(row₀ i w)^2)
    (hf₁ : ∀ s : Finset (OldLine n), s.card=(31*n+9)/10 → ∀ w, κ*‖w‖^2 ≤ ∑ i ∈ s,(row₁ i w)^2)
    (hsecond : 2*n-1 ≤ Module.finrank ℝ W₁)
    (T : OldLine n → FourEnergy ≃ₗ[ℝ] FourEnergy) (θ φ : Fin (n/20) → Real.Angle) (hne : θ ≠ φ)
    (C : OldLine n → FourEnergy →ₗ[ℝ] F) (hc : ∀ i, 3 ≤ Module.finrank ℝ (C i).range) (l : F) (hl : l ≠ 0) :
    let r := electedReadings A T θ φ
    Module.finrank ℝ W₀ + 2*(n/20)+8 < Module.finrank ℝ
      (((scalarIncidenceVariation row₀ l (fun i => r i 0)).domRestrict (sphereCoefficientTangents C)).prod
       ((scalarIncidenceVariation row₁ l (fun i => r i 1)).domRestrict (sphereCoefficientTangents C))).range := by
  exact actual_joint_rank_core hn A hA row₀ row₁ κ hκ hf₀ hf₁ hsecond T θ φ hne C hc l hl

/-- One coefficient tangent per actual varying label can prescribe every
angular velocity while preserving every first reading. -/
theorem varying_four_harmonic_variations (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (T : OldLine n → FourEnergy ≃ₗ[ℝ] FourEnergy) (θ : Fin (n/20) → Real.Angle)
    («ω» : Fin (n/20) → ℝ) (C : OldLine n → FourEnergy →ₗ[ℝ] F)
    (hc : ∀ i, 3 ≤ Module.finrank ℝ (C i).range) (v : OldLine n → F) :
    ∃ H : OldLine n → FourEnergy →ₗ[ℝ] F, H ∈ sphereCoefficientTangents C ∧
      (∀ i, H i (T i (fourHarmonicColumn (markedIntegerAngle (A i) θ))) = 0) ∧
      ∀ i ∈ varyingTorusRows A «ω», HasDerivAt (fun t : ℝ => H i (T i (fourHarmonicColumn
        (markedIntegerAngle (A i) (fun j => θ j + ((t*«ω» j : ℝ) : Real.Angle)))))) (v i) 0 := by
  classical
  let live := varyingTorusRows A «ω»
  choose G hrad hzero hder using fun i : live => exists_character_tangent_fixed_first (T i.val)
    (A i.val) θ «ω» (Finset.mem_filter.mp i.property).2 (C i.val) (hc i.val) (v i.val)
  let H (i : OldLine n) : FourEnergy →ₗ[ℝ] F := if h : i ∈ live then G ⟨i,h⟩ else 0
  refine ⟨H,?_,?_,?_⟩
  · intro i _
    by_cases h : i ∈ live
    · change coefficientRadial (EuclideanSpace.basisFun (Fin 4) ℝ) (C i) (H i) = 0
      rw [show H i = G ⟨i,h⟩ from dif_pos h]
      exact hrad ⟨i,h⟩
    · simp [H,h,coefficientRadial]
  · intro i
    by_cases h : i ∈ live
    · simpa only [H,dif_pos h] using hzero ⟨i,h⟩
    · simp [H,h]
  · intro i hi
    have h : i ∈ live := hi
    rw [show H i = G ⟨i,h⟩ from dif_pos h]
    exact hder ⟨i,h⟩

end Joint

private local instance nativeAngularReadingsCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

section Fibers

variable {Site Color F : Type*} [Fintype Site] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {lo hi : ℝ} {V : ℝ × PaidMark n M lo hi → Type*}
  [∀ z, NormedAddCommGroup (V z)] [∀ z, InnerProductSpace ℝ (V z)]
  [TopologicalSpace (TotalSpace (StressCoordinateModel n) V)] [FiberBundle (StressCoordinateModel n) V]
  [VectorBundle ℝ (StressCoordinateModel n) V] [IsContinuousRiemannianBundle (StressCoordinateModel n) V]

/-- Both incidences are evaluated on the two marked fibers of the same
physical held map, with a common material point and pulse. -/
def AngularFiberTests (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (B : (z : ℝ × PaidMark n M lo hi) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × PaidMark n M lo hi) → OldLine n → V z →L[ℝ] ℝ)
    (mask : ℝ × PaidMark n M lo hi → OldLine n → ℝ) (ε : ℝ) : Prop :=
  letI : ∀ z, FiniteDimensional ℝ (V z) := fun z =>
    VectorBundle.finiteDimensional ℝ (StressCoordinateModel n) V z
  ∀ (x : M) (p : Icc lo hi) (θ : Fin (n/20) → Real.Angle),
  let z₀ : ℝ × PaidMark n M lo hi := (ε,x,θ,p)
  let R₀ := maskedRestriction (B z₀) (row z₀) (mask z₀)
  (∀ «ω» : Fin (n/20) → ℝ, «ω» ≠ 0 → let s := varyingTorusRows A «ω»
    Submodule.span ℝ (range fun i : s => R₀ i.val) = ⊤) ∧
  ∀ (φ : Fin (n/20) → Real.Angle), θ ≠ φ →
    ∀ (T : OldLine n → FourEnergy ≃ₗ[ℝ] FourEnergy) (C : OldLine n → FourEnergy →ₗ[ℝ] F),
    (∀ i, 3 ≤ Module.finrank ℝ (C i).range) → ∀ l : F, l ≠ 0 →
    let z₁ : ℝ × PaidMark n M lo hi := (ε,x,φ,p)
    let R₁ := maskedRestriction (B z₁) (row z₁) (mask z₁)
    let r := electedReadings A T θ φ
    Module.finrank ℝ (B z₀).toLinearMap.ker + 2*(n/20)+8 < Module.finrank ℝ
      (((scalarIncidenceVariation R₀ l (fun i => r i 0)).domRestrict (sphereCoefficientTangents C)).prod
       ((scalarIncidenceVariation R₁ l (fun i => r i 1)).domRestrict (sphereCoefficientTangents C))).range

theorem actual_angular_fibers (hn : 100 ≤ n) (hq : q=(n-1).choose 2)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (hA : ElectedOldRowTests n A)
    (paid : ℝ → Prop) (layout : MeasuringLayout Site Color (Fin q)) (sw : Site → M → ℝ)
    (base : M → Fin q → ℝ) (B : (z : ℝ × PaidMark n M lo hi) → V z →L[ℝ] (Fin q → ℝ))
    (row : (z : ℝ × PaidMark n M lo hi) → OldLine n → V z →L[ℝ] ℝ)
    (mask : ℝ × PaidMark n M lo hi → OldLine n → ℝ)
    (win : PaidPhysicalWindow (I := I) paid layout sw base B row mask) :
    ∃ a : ℝ, 0<a ∧ (∀ ε ∈ Ioc 0 a, paid ε) ∧
      ∀ ε, |ε| ≤ a → AngularFiberTests F A B row mask ε := by
  letI : ∀ z, FiniteDimensional ℝ (V z) := fun z =>
    VectorBundle.finiteDimensional ℝ (StressCoordinateModel n) V z
  obtain ⟨_,_,a,κ,ha,hκ,_,_,_,_,main,returns⟩ := win
  refine ⟨a,ha,returns,?_⟩
  intro ε hε
  dsimp only [AngularFiberTests]
  intro x p θ
  let data (φ : Fin (n/20) → Real.Angle) := (main ε hε).2.2 (x,φ,p)
  have floor (φ : Fin (n/20) → Real.Angle) (s : Finset (OldLine n)) (hs : s.card=(31*n+9)/10) :
      let z : ℝ × PaidMark n M lo hi := (ε,x,φ,p)
      ∀ w : (B z).toLinearMap.ker, κ*‖w‖^2 ≤ ∑ i ∈ s,(maskedRestriction (B z) (row z) (mask z) i w)^2 :=
    fun w => (data φ).1 s hs w.val w.property
  constructor
  · intro «ω» hω
    exact (data θ).2.1 _ (varying_torus_count A hA «ω» hω)
  · intro φ hne T C hc l hl
    let z : ℝ × PaidMark n M lo hi := (ε,x,φ,p)
    have hd : Module.finrank ℝ (V z) = (n+1).choose 2 := by
      let e := (trivializationAt (StressCoordinateModel n) V z).continuousLinearEquivAt ℝ z
        (mem_baseSet_trivializationAt (StressCoordinateModel n) V z)
      simpa [StressCoordinateModel] using e.toLinearEquiv.finrank_eq
    have hrows : Module.finrank ℝ (B z).toLinearMap.range ≤ q := by
      simpa only [Module.finrank_fin_fun] using Submodule.finrank_le (B z).toLinearMap.range
    have hker := (B z).toLinearMap.finrank_range_add_finrank_ker
    have hcount := stressHeldCount (by omega : 0<n)
    have hsecond : 2*n-1 ≤ Module.finrank ℝ (B z).toLinearMap.ker := by omega
    exact actual_joint_rank_core hn A hA _ _ κ hκ (floor θ) (floor φ) hsecond
      T θ φ hne C hc l hl

end Fibers

section Native

variable {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' M' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] [CompactSpace M'] [IsManifold I' ∞ M']

def NativeAngularWindow (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] {pos : 0<n} (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin) (m : MasterChoices n)
    (raw : Original n I₀ R U ⊕ Supplies pos → M' → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ sf : OldLine n → M' → ℝ) (θ : Fin 2 → M' → ℝ) (d ds : RetainedSite n q → M' → ℝ)
    (b : Module.Basis (Fin n) ℝ E') (g : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _))
    (pulse : Fin q) (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (detector : Fin q → Fin (colors n) → ℝ) : Prop :=
  let foot : PaidMark n M' lo hi → M' := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I') b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I') b foot continuous_fst
  let G := characterPhysicalFields (Iso := I₀) (z.integerRead axis) (fun j => raw (.inl j))
  let A := CoupledQuint.measuring pos name (upperSiteLabel (p := q) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
  let base (x : M') (i : Fin q) := restoredScalarList pos axis z m name ρ θ raw i x
  let ren := name.trans expandName
  let tag (s : RetainedSite n q) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  let angles (a l i) (mark : PaidMark n M' lo hi) := publicAngle axis z.elementary a l i mark.2.1
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  ∃ a : ℝ, 0<a ∧ (∀ ε ∈ Ioc 0 a, CoupledQuint.Returns (I := I') pos name (layout m) G θ upperSiteLabel (paidSiteColor (n := n)) d ε
      (solvedScalarFamily A ds base ε)) ∧ ∀ ε, |ε| ≤ a →
    AngularFiberTests F z.oldRows
    (coupledPhysicalHeld (n := n) foot σ A ds d base (fundedReceiver name) (paidPulse pulse) δ C detector harm)
    (physicalOptionalReading (n := n) foot σ (fun l => G (.inl (.inl l))))
    (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2)) ε

theorem NativePaidWindow.angular (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {pos : 0<n} (hn : 100 ≤ n) (hq : q=(n-1).choose 2) (axis : R ⊕ (R ⊕ U) ≃ Fin (n/20))
    {T : Fin 2 → Matrix Flag (Bank n) ℚ} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R Flag T Nmin) (m : MasterChoices n)
    (raw : Original n I₀ R U ⊕ Supplies pos → M' → ℝ) (name : Fin q ≃ FullPositions n pos I₀)
    (ρ sf : OldLine n → M' → ℝ) (θ : Fin 2 → M' → ℝ) (d ds : RetainedSite n q → M' → ℝ)
    (b : Module.Basis (Fin n) ℝ E') (g : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _))
    (pulse : Fin q) (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (detector : Fin q → Fin (colors n) → ℝ)
    (hw : NativePaidWindow axis z m raw name ρ sf θ d ds b g pulse lo hi δ C detector) :
    NativeAngularWindow F axis z m raw name ρ sf θ d ds b g pulse lo hi δ C detector := by
  let foot : PaidMark n M' lo hi → M' := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I') b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric g b foot continuous_fst).toRiemannianMetric⟩
  exact actual_angular_fibers (I := I') (F := F) hn hq z.oldRows z.primeTests _ _ _ _ _ _ _ hw

theorem NativeFourierCandidate.angular (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {pos : 0<n} (D : NativeInventory I' M' n pos) (Cdrop : ℕ) {Nmin : Fin 2 → ℕ} (f₀ : D.Inputs → M' → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E')
    (g : ContMDiffRiemannianMetric I' ∞ E' (TangentSpace I' : M' → Type _))
    (ρ sf : OldLine n → M' → ℝ) (θ sw : Fin 2 → M' → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M' → ℝ)
    (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (cand : NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m) (δ : ℝ) :
    NativeAngularWindow F (fundedTorusAxis n) z m (affineGlobalField D.atlas f₀ (D.jetCoordinates t))
      D.name ρ sf θ d ds b g (Fin.last D.beforePulse) lo hi δ C
      (restoredMasterCode z D.name (fundedReceiver D.name) (rowCode code)) := by
  obtain ⟨hn,_⟩ := cand.2.2.2.2.2
  exact NativePaidWindow.angular F hn D.heldCount _ z m _ _ _ _ _ _ _ b g _ _ _ _ _ _ (cand.2.2.2.2.1 δ)

end Native

#print axioms NativeFourierCandidate.angular
#print axioms varying_four_harmonic_variations
#print axioms oldAngle_on_material

end CriticalEmbedding.Coefficients.FlagStarRows
