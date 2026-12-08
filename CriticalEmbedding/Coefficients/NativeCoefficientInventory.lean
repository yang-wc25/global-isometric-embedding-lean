import CriticalEmbedding.Coefficients.NativeCoefficientElection
import CriticalEmbedding.Installation.MasterSeparationWindow
import CriticalEmbedding.Incidence.CodeDistance

/-! The public master coordinates occupy two consecutive disjoint parts
of the original register. The last physical held position is an actual
reserved unrelated potential. A single absolute lower threshold funds
the remaining inventory and the finite chart spray. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

abbrev MasterRegister (n : ℕ) := Fin (selectedRegisterWidth n)
abbrev RemainingRegister (n : ℕ) := Fin (n/20-2*selectedRegisterWidth n)

def fundedTorusAxis (n : ℕ) :
    MasterRegister n ⊕ (MasterRegister n ⊕ RemainingRegister n) ≃ Fin (n/20) :=
  ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
    (finCongr (by dsimp [selectedRegisterWidth]; omega))

theorem fundedTorusAxis_public (n : ℕ) (a : Fin 2) (j : MasterRegister n) :
    fundedTorusAxis n (if a=0 then .inl j else .inr (.inl j)) =
      Installation.MasterSeparationWindow.register a j := by
  apply Fin.ext
  fin_cases a <;> simp [fundedTorusAxis,Installation.MasterSeparationWindow.register,finSumFinEquiv]

def remainingRegisterEmbedding (n : ℕ) : Fin (selectedRegisterWidth n) ↪ RemainingRegister n :=
  Fin.castLEEmb (by dsimp [selectedRegisterWidth]; omega)

abbrev PrimaryLabel (n : ℕ) := Fin (count n) × Fin 3

/-- The rational frequency template on the genuine elementary slots.
All elementary coordinates, including private slots, are already integer
entries. Only the third public frequency is a dependent row. -/
def primaryTemplate (n : ℕ) (_ : Fin 2) : Matrix (PrimaryLabel n) (Bank n) ℚ :=
  fun label =>
    let e (i : Fin 2) (s : Bank n) : ℚ := if s = .inr (label.1,i) then 1 else 0
    ![e 0,e 1,e 0+e 1] label.2

theorem integer_named_primary {n : ℕ} {pos : 0<n} {R : Type*} {Nmin : Fin 2 → ℕ}
    (z : SparseIntegerCharacters n pos (Bank n) R (PrimaryLabel n) (primaryTemplate n) Nmin)
    (a : Fin 2) (l : Fin (count n)) (i : Fin 3) (j : R) :
    z.named a (l,i) j =
      ![z.elementary a (.inr (l,0),j),z.elementary a (.inr (l,1),j),
        z.elementary a (.inr (l,0),j)+z.elementary a (.inr (l,1),j)] i := by
  let N : ℚ := z.masterScale a
  have hn : N ≠ 0 := by
    change (z.masterScale a : ℚ) ≠ 0
    exact_mod_cast (z.masterPositive a).1.ne'
  let e (i : Fin 2) (s : Bank n) : ℚ := if s = .inr (l,i) then 1 else 0
  let x (s : Bank n) : ℚ := (z.elementary a (s,j) : ℚ)/N
  have read (k : Fin 2) : ∑ s, e k s*x s = x (.inr (l,k)) := by simp [e,ite_mul]
  have h := z.templateExact a (l,i) j
  change (z.named a (l,i) j : ℚ)/N = ∑ s, (![e 0,e 1,e 0+e 1] i) s*x s at h
  fin_cases i
  · change (z.named a (l,0) j : ℚ)/N = ∑ s, e 0 s*x s at h
    rw [read] at h
    exact_mod_cast (div_left_inj' hn).mp h
  · change (z.named a (l,1) j : ℚ)/N = ∑ s, e 1 s*x s at h
    rw [read] at h
    exact_mod_cast (div_left_inj' hn).mp h
  · change (z.named a (l,2) j : ℚ)/N = ∑ s, (e 0 s+e 1 s)*x s at h
    simp only [add_mul,Finset.sum_add_distrib,read,x,← add_div] at h
    exact_mod_cast (div_left_inj' hn).mp h

section Inventory

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

def initialMasterChoices (n : ℕ) : MasterChoices n :=
  ⟨(fun _ _ => 1,fun _ _ => 1),fun _ _ => ⟨one_ne_zero,one_ne_zero⟩⟩

abbrev nativeCoefficientThreshold (Cdrop : ℕ) :=
  max (6400*(12000000+1)) (max (max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose)
    (max (absoluteComplexStallRealFee 0).choose (max (max 36 (4*Cdrop+4))
      (max exists_released_layout.choose FundedPrefixInventory.exists_full_reserve.{0}.choose))))

/-- The material and chart inventory, with the last held label fixed
at a real unrelated slot before the code and detector elections. -/
structure NativeInventory (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (n : ℕ) (pos : 0<n) where
  ordinaryCount : ℕ
  beforePulse : ℕ
  heldCount : beforePulse+1=(n-1).choose 2
  name : Fin (beforePulse+1) ≃ FullPositions n pos (Fin ordinaryCount)
  reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ Fin ordinaryCount
  pulse_is_ordinary : name (Fin.last beforePulse) = ordinaryName (reserve ⟨0,by positivity⟩)
  atlas : FiniteJetAtlas I M

theorem exists_native_inventory (pos : 0<n) (Cdrop : ℕ) (hn : nativeCoefficientThreshold Cdrop ≤ n)
    (U : M → Set M) (hU : ∀ c, U c ∈ 𝓝 c) :
    ∃ D : NativeInventory I M n pos, ∀ c, tsupport (D.atlas.bump c : M → ℝ) ⊆ U c := by
  have ht : max exists_released_layout.choose FundedPrefixInventory.exists_full_reserve.{0}.choose ≤ n := by
    dsimp [nativeCoefficientThreshold] at hn; omega
  obtain ⟨s,o,_⟩ := exists_released_layout.choose_spec n (by omega) pos
  obtain ⟨reserve⟩ := FundedPrefixInventory.exists_full_reserve.{0}.choose_spec n (by omega) pos rfl o
  obtain ⟨A,hA⟩ := exists_subordinate_finiteJetAtlas (I := I) U hU
  let f := (n-1).choose 2-1
  have hdim : 2 ≤ n-1 := by dsimp [nativeCoefficientThreshold] at hn; omega
  have hq : f+1 = (n-1).choose 2 := by
    have : 0 < (n-1).choose 2 := Nat.choose_pos hdim
    dsimp [f]; omega
  let o' : Fin (f+1) ≃ FullPositions n pos (Fin s) := (finCongr hq).trans o
  let pulse : FullPositions n pos (Fin s) := ordinaryName (reserve ⟨0,by positivity⟩)
  let name : Fin (f+1) ≃ FullPositions n pos (Fin s) :=
    (Equiv.swap (Fin.last f) (o'.symm pulse)).trans o'
  have he : name (Fin.last f) = pulse := by simp [name]
  exact ⟨⟨s,f,hq,name,reserve,he,A⟩, hA⟩

namespace NativeInventory

variable {pos : 0<n} (D : NativeInventory I M n pos)

abbrev Inputs := Original n (Fin D.ordinaryCount) (MasterRegister n) (RemainingRegister n) ⊕ Supplies pos

def enumeratedVertices := (Fintype.equivFin (PhysicalVertices n (Fin D.ordinaryCount))).symm

def jetCoordinates := globalAtlasCoordinates (N := D.Inputs) D.atlas

def dimensions (n : ℕ) : (Fin (Module.finrank ℝ (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) → ℝ) ≃L[ℝ]
    CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n) :=
  (Module.finBasis ℝ _).equivFun.toContinuousLinearEquiv.symm

/-- For the actual split register, paid inventory and finite scalar
spray one can start in any nonempty open numerical region. Each elected
material parameter then supports every positive-volume detector region. -/
theorem elect (Cdrop : ℕ) (hn : nativeCoefficientThreshold Cdrop ≤ n)
    (b : Module.Basis (Fin n) ℝ E) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (Nmin : Fin 2 → ℕ) (lo hi : ℝ) (hl : 0<lo)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
    ∃ w ∈ W, ∀ᵐ t ∂(volume : Measure (Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ)),
      ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
        NativeCoefficientFiber pos Cdrop (fundedTorusAxis n) (primaryTemplate n) Nmin D.enumeratedVertices
          D.reserve D.atlas D.jetCoordinates f₀ b D.name old bank g (Fin.last D.beforePulse) lo hi region
          ((w,fun _ => 1),initialMasterChoices n) t := by
  have hg : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n := by
    dsimp [nativeCoefficientThreshold] at hn; omega
  exact elect_native_coefficient_geometry pos (by dsimp [nativeCoefficientThreshold] at hn; omega) D.heldCount hg
    Cdrop (by dsimp [nativeCoefficientThreshold] at hn; omega) (by dsimp [nativeCoefficientThreshold] at hn; omega)
    (fundedTorusAxis n) (primaryTemplate n) Nmin (remainingRegisterEmbedding n) (Equiv.refl _).toEmbedding
    D.enumeratedVertices D.reserve D.atlas D.jetCoordinates (dimensions n) f₀ hf b (fun _ => 1)
    (fun _ => one_ne_zero) (initialMasterChoices n) D.name g (Fin.last D.beforePulse) lo hi hl W hW hne

end NativeInventory

/-- This last choice uses a prescribed raw neighborhood as well as the
initial numerical neighborhood. Both retained libraries and all later
detector regions refer to this one material parameter. -/
theorem NativeInventory.elect_in_material_region {pos : 0<n} (D : NativeInventory I M n pos)
    (Cdrop : ℕ) (hn : nativeCoefficientThreshold Cdrop ≤ n)
    (hd : Module.finrank ℝ E = n) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (Nmin : Fin 2 → ℕ)
    (lo hi : ℝ) (hl : 0<lo)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W) (hne : W.Nonempty)
    (P : Set (Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ)) (hP : 0<volume P) :
    let b := (Module.finBasis ℝ E).reindex (finCongr hd)
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
    ∃ w ∈ W, ∃ t ∈ P, ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
        NativeCoefficientFiber pos Cdrop (fundedTorusAxis n) (primaryTemplate n) Nmin D.enumeratedVertices
          D.reserve D.atlas D.jetCoordinates f₀ b D.name old bank g (Fin.last D.beforePulse) lo hi region
          ((w,fun _ => 1),initialMasterChoices n) t := by
  intro b
  obtain ⟨old,ho,bank,hb,lib,w,hw,full⟩ := D.elect Cdrop hn b g f₀ hf Nmin lo hi hl W hW hne
  obtain ⟨t,ht,hfull⟩ := ((frequently_ae_mem_iff.mpr hP.ne').and_eventually full).exists
  exact ⟨old,ho,bank,hb,lib,w,hw,t,ht,hfull⟩

end Inventory

#print axioms integer_named_primary
#print axioms exists_native_inventory
#print axioms NativeInventory.elect_in_material_region

end CriticalEmbedding.Coefficients.FlagStarRows
