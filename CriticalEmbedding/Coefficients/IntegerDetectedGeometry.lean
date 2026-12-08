import CriticalEmbedding.Coefficients.IntegerDetectorWindow

/-! Integrate the pulse-uniform detector with the single integer
candidate which supplies the prescribed metric, erasures, actual bank
complements and donor plateaus. The detector is elected on a real
seed in any requested positive-volume code region. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding Continuation
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {I₀ V U M E H Mark : Type*} [Fintype I₀] [Fintype V] [Fintype U] [Fintype Mark] {n p q v h f : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [CompactSpace M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- A real seed carries an actual fitted program, plateau family,
and one detector. Every smaller open numerical region contains a
candidate whose restored detector works on the same pulse interval
and whose remaining arithmetic and geometric conditions hold jointly. -/
def DetectedIntegerFiber (pos : 0<n) (Cdrop : ℕ) (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20))
    (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ) (orig : Fin v ≃ PhysicalVertices n I₀)
    (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀) (A : FiniteJetAtlas I M)
    (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (name : Fin q ≃ FullPositions n pos I₀) (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (pulse : Fin q) (lo hi : ℝ)
    (region : Set (Fin (q*colors n) → ℝ)) (base : AllCoordinates n pos U V) (t : Fin p → ℝ) : Prop :=
  let raw := affineGlobalField A f₀ (coords t)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := I) (pointShift base.1.2) (originalFields (characterPhysicalFields base.1.1 (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := I) (rewrittenList pos name raw ρ θ base) name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := I) pos name raw base ρ sf θ sw K O d ds η ∧
    ∃ code ∈ region,
      let amp := siteAmplitude upperSiteLabel d
      let recv := fundedReceiver name
      DetectsScalarRows I (rewrittenList pos name raw ρ θ base) recv pulse amp (rowCode code) ∧
      ∀ J : Set (AllCoordinates n pos U V), IsOpen J → base ∈ J →
        ∃ (z : SparseIntegerCharacters n pos (Bank n) V Mark T Nmin) (shift : MasterChoices n),
          ((z.normalized axis,z.normalizedShift),shift) ∈ J ∧ InstalledIntegerTable pos Cdrop axis orig reserve A coords f₀ b t name ρ θ sw d g z shift ∧
          DetectsOnPulse I (restoredScalarList pos axis z shift name ρ θ raw) recv pulse amp (restoredDetector z name (rowCode code)) lo hi

/-- A single intersection of conull raw/detector sections realizes all
listed tests on the same underlying nominating scalars. -/
theorem ae_detected_integer_geometry (pos : 0<n) (htail : 6400*(2048+1) ≤ n) (hq : f+1 = (n-1).choose 2)
    (hg : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n)
    (Cdrop : ℕ) (hpref : (absoluteComplexStallRealFee 0).choose ≤ n) (hreserve : max 36 (4*Cdrop+4) ≤ n)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (orig : Fin v ≃ PhysicalVertices n I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (c : PhysicalShift n pos) (hc : ∀ j, c j ≠ 0)
    (m₀ : MasterChoices n) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (pulse : Fin (f+1)) (lo hi : ℝ) (hl : 0<lo) :
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
    ∀ᵐ u ∂(volume : Measure (Fin h → ℝ)),
      smallNumericalRegisters (J := Free n I₀) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      smallNumericalRegisters (J := Free n (I₀ ⊕ Edge (oldIncidence pos))) (10000*(extendedDegree (oldDegree n)+1)) (num u) →
      ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)), ∀ region : Set (Fin ((f+1)*colors n) → ℝ), 0 < volume region →
        DetectedIntegerFiber pos Cdrop axis T Nmin orig reserve A coords f₀ b name old bank g pulse lo hi region ((num u,c),m₀) t := by
  let C : ℕ := 6000000000
  let Δ := extendedDegree (oldDegree n)
  have hcommon : sparseCommonTail C ≤ n := (le_max_left _ _).trans hg
  have hs : (absoluteBoundedSparseGramFee C).choose ≤ n := (le_max_right _ _).trans hg
  have hnL : max 600 (max (inertiaSquareRootReserve C).choose (largeProjectedSparseRealBill C).choose) ≤ n := by
    dsimp [sparseCommonTail] at hcommon; omega
  have hcap : (absoluteSmallPivotRegisterCapacity C).choose ≤ n := by dsimp [sparseCommonTail] at hcommon; omega
  have hΔ : Δ ≤ C*(Nat.sqrt n+1) := (retained_extendedDegree pos).trans (Nat.mul_le_mul_right _ (by norm_num [C]))
  have hK : 10000*(Δ+1) ≤ selectedRegisterWidth n := ((absoluteSmallPivotRegisterCapacity C).choose_spec n hcap Δ hΔ).trans (min_le_left _ _)
  have hsize : 2*(4*(Δ+1)) ≤ n := by dsimp [selectedRegisterWidth] at hK; omega
  let e := (Fintype.equivFin (PhysicalVertices n (I₀ ⊕ Edge (oldIncidence pos)))).symm
  let idx := Fintype.equivFin (FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ Edge (oldIncidence pos))) n)
  obtain ⟨old,ho,bank,hb,lib,elect⟩ := ae_installed_integer_geometry pos htail hq hg Cdrop hpref hreserve axis T Nmin
    u₀ v₀ orig reserve A coords num f₀ hf b c hc m₀ name g
  have det := ae_installed_detector pos (by omega) hq hnL hs hsize e idx u₀ v₀ A coords num f₀ hf b c hc m₀ name old ho bank hb lib pulse
  refine ⟨old,ho,bank,hb,lib,?_⟩
  filter_upwards [elect,det] with u hu hd
  intro hs₀ hs₁
  filter_upwards [hu hs₀ hs₁,hd hs₁] with t hseed hdet
  intro region hregion
  unfold DetectedIntegerFiber
  intro raw
  let base : AllCoordinates n pos U V := ((num u,c),m₀)
  have hraw (i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff A (coords t) i)
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,choose⟩ := hseed
  obtain ⟨code,hr,hcode⟩ := ((frequently_ae_mem_iff.mpr hregion.ne').and_eventually hdet).exists
  have detected := hcode ρ hρ sf prog θ hθ sw tubes good K O d ds η sites
  have hθs (a) := (lib.1 θ hθ a).1
  let amp := siteAmplitude upperSiteLabel d
  have hamp (i : Fin (f+1)) : Continuous (amp i) := (siteAmplitude_contMDiff (I := I) upperSiteLabel d sites.layout.donor_smooth i).continuous
  obtain ⟨V₀,hV,hbase,keep⟩ := integer_detector_window pos axis T Nmin A b name ρ θ prog.smooth hθs raw hraw base
    (fundedReceiver name) pulse amp hamp (rowCode code) lo hi hl detected
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,code,hr,detected,?_⟩
  intro J hJ hj
  obtain ⟨z,shift,hz,table⟩ := choose (J ∩ V₀) (hJ.inter hV) ⟨hj,hbase⟩
  exact ⟨z,shift,hz.1,table,keep z shift hz.2⟩

/-- Every nonempty open numerical region contains a real seed with a full-measure
raw slice and the unrestricted indicated code election. -/
theorem elect_detected_integer_geometry (pos : 0 < n) (htail : 6400*(2048+1) ≤ n) (hq : f+1 = (n-1).choose 2)
    (hg : max (sparseCommonTail 6000000000) (absoluteBoundedSparseGramFee 6000000000).choose ≤ n)
    (Cdrop : ℕ) (hpref : (absoluteComplexStallRealFee 0).choose ≤ n) (hreserve : max 36 (4*Cdrop+4) ≤ n)
    (axis : V ⊕ (V ⊕ U) ≃ Fin (n/20)) (T : Fin 2 → Matrix Mark (Bank n) ℚ) (Nmin : Fin 2 → ℕ)
    (u₀ : Fin (selectedRegisterWidth n) ↪ U) (v₀ : Fin (selectedRegisterWidth n) ↪ V)
    (orig : Fin v ≃ PhysicalVertices n I₀) (reserve : Fin (2*n*(Nat.sqrt n+1)) ↪ I₀)
    (A : FiniteJetAtlas I M) (coords : (Fin p → ℝ) ≃L[ℝ] FiniteJetParameters A (Original n I₀ V U ⊕ Supplies pos))
    (num : (Fin h → ℝ) ≃L[ℝ] CharacterNumbers n U V (Bank n))
    (f₀ : Original n I₀ V U ⊕ Supplies pos → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (b : Module.Basis (Fin n) ℝ E) (c : PhysicalShift n pos) (hc : ∀ j, c j ≠ 0)
    (m₀ : MasterChoices n) (name : Fin (f+1) ≃ FullPositions n pos I₀)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (pulse : Fin (f+1)) (lo hi : ℝ) (hlo : 0<lo)
    (W : Set (CharacterNumbers n U V (Bank n))) (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ lib : Set (Fin 2 → M → ℝ), lib.Countable ∧ BankCutoffLibrary (I := I) lib ∧
    ∃ w ∈ W, ∀ᵐ t ∂(volume : Measure (Fin p → ℝ)),
      ∀ region : Set (Fin ((f+1)*colors n) → ℝ), 0 < volume region →
        DetectedIntegerFiber pos Cdrop axis T Nmin orig reserve A coords f₀ b name old lib g pulse lo hi region ((w,c),m₀) t := by
  obtain ⟨old,ho,lib,hl,hlib,main⟩ := ae_detected_integer_geometry pos htail hq hg Cdrop hpref hreserve
    axis T Nmin u₀ v₀ orig reserve A coords num f₀ hf b c hc m₀ name g pulse lo hi hlo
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

#print axioms ae_detected_integer_geometry
#print axioms elect_detected_integer_geometry

end CriticalEmbedding.Coefficients.FlagStarRows
