import CriticalEmbedding.Coefficients.NativeFourierTransfer

/-! One elected integer table has the full-rank measurement rows, the
paid positive-coupling stress window and the terminal Fourier tests.
The numerical and material regions are imposed before choosing its raw
parameter. After the detector election every additional open numerical
restriction is met with the very same installed cutoffs and row code. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {pos : 0<n} (D : NativeInventory I M n pos)

/-- The actual intrinsic tensor at one mark on the original torus,
using the restored integer public characters of that same torus. -/
def nativeGammaRows {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((D.beforePulse+1)*colors n) → ℝ) {lo hi : ℝ} (mark : PaidMark n M lo hi) :=
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let amp := siteAmplitude upperSiteLabel d
  let F := restoredScalarList pos axis z m D.name ρ θ raw
  let angles (j : Fin 2) (a : Fin 2) (g : Fin (count n)) := (publicAngle axis z.elementary a g j mark.2.1).toReal
  intrinsicMasterRows (I := I) F (publicScalar axis z raw) recv (pulseDiagonal (Fin.last D.beforePulse) mark.2.2.val)
    (fun i => amp i mark.1) δ C (restoredMasterCode z D.name recv (rowCode code)) (angles 0) (angles 1) mark.1

/-- All data except the positive wave size and final neighborhood have
already been fixed before this integer choice. A single integer tuple
then supports both the terminal Fourier conclusions and every material
mark of the full-rank compact torus table. -/
def NativeFullRankFiber (Cdrop : ℕ) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := I) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := I) (rewrittenList pos D.name raw ρ θ base) D.name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := I) pos D.name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms D.name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows I (rewrittenList pos D.name raw ρ θ base) (fundedReceiver D.name) (Fin.last D.beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m ∧
          ∀ mark : PaidMark n M lo hi, LinearIndependent ℝ (nativeGammaRows D raw z m ρ θ d δ C code mark)

/-- Simultaneously elect the original material parameter in the
prescribed positive-volume region, and a numerical table in the
prescribed nonempty open set. The thirteen-group code is fixed before
both choices. Their true full-rank table persists after restoring the
integer frequencies and after specializing to the original paid torus. -/
theorem NativeInventory.elect_full_rank (Cdrop : ℕ) (hn : nativeCoefficientThreshold Cdrop ≤ n)
    (hd : Module.finrank ℝ E = n) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (Nmin : Fin 2 → ℕ)
    (lo hi : ℝ) (hl : 0<lo)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W) (hw : W.Nonempty)
    (P : Set (Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ)) (hP : 0<volume P) :
    let b := (Module.finBasis ℝ E).reindex (finCongr hd)
    ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
    ∃ w ∈ W, ∃ t ∈ P, ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
      NativeFullRankFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  intro b
  let C₀ : ℕ := 6000000000
  let Δ := extendedDegree (oldDegree n)
  let K := 10000*(Δ+1)
  let U := RemainingRegister n
  let V := MasterRegister n
  let I₀ := Fin D.ordinaryCount
  let num := NativeInventory.dimensions n
  let u₀ := remainingRegisterEmbedding n
  let v₀ := (Equiv.refl (MasterRegister n)).toEmbedding
  let axis := fundedTorusAxis n
  let m₀ := initialMasterChoices n
  let c : PhysicalShift n pos := fun _ => 1
  let E₀ := Edge (oldIncidence pos)
  let e := (Fintype.equivFin (PhysicalVertices n (I₀ ⊕ E₀))).symm
  let idx := Fintype.equivFin (FullJointCells (OldLine n) U (Bank n) V (Bank n) V (Free n (I₀ ⊕ E₀)) n)
  have hg : max (sparseCommonTail C₀) (absoluteBoundedSparseGramFee C₀).choose ≤ n := by
    dsimp only [nativeCoefficientThreshold] at hn
    dsimp only [C₀]
    omega
  have htail : 6400*(12000000+1) ≤ n := by dsimp [nativeCoefficientThreshold] at hn; omega
  have hpref : (absoluteComplexStallRealFee 0).choose ≤ n := by dsimp [nativeCoefficientThreshold] at hn; omega
  have hres : max 36 (4*Cdrop+4) ≤ n := by dsimp [nativeCoefficientThreshold] at hn; omega
  have hcommon := (le_max_left _ _).trans hg
  have hcap : (absoluteSmallPivotRegisterCapacity C₀).choose ≤ n := by dsimp [sparseCommonTail] at hcommon; omega
  have hnL : max 600 (max (inertiaSquareRootReserve C₀).choose (largeProjectedSparseRealBill C₀).choose) ≤ n := by
    dsimp [sparseCommonTail] at hcommon; omega
  have hnS := (le_max_right _ _).trans hg
  have hΔ : Δ ≤ C₀*(Nat.sqrt n+1) := (retained_extendedDegree pos).trans (Nat.mul_le_mul_right _ (by norm_num [C₀]))
  have hK : K ≤ selectedRegisterWidth n := ((absoluteSmallPivotRegisterCapacity C₀).choose_spec n hcap Δ hΔ).trans (min_le_left _ _)
  have hsize : 2*(4*(Δ+1)) ≤ n := by dsimp [K,selectedRegisterWidth] at hK; omega
  obtain ⟨C,hC,dist⟩ := exists_thirteen_nonzero_code (colors n)
  have hdist : CodeHasDistance C := by
    intro v hv
    change colors n + 12 - colors n + 1 ≤ _
    have e : colors n + 12 - colors n + 1 = 13 := by omega
    rw [e]
    exact dist v hv
  obtain ⟨old,ho,bank,hb,lib,main⟩ := ae_native_coefficient_geometry pos htail D.heldCount hg
    Cdrop hpref hres axis (primaryTemplate n) Nmin u₀ v₀ D.enumeratedVertices D.reserve D.atlas D.jetCoordinates num
    f₀ hf b c (fun _ => one_ne_zero) m₀ D.name g (Fin.last D.beforePulse) lo hi hl
  let X := {ρ : OldLine n → M → ℝ | ρ ∈ old ∧ ∀ a, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ a)}
  letI : Countable X := (ho.mono (fun _ hx => hx.1)).to_subtype
  letI : Countable bank := hb.to_subtype
  let Layouts := X × bank
  have rows := ae_program_master_independent (J := Layouts) pos (by omega) D.heldCount hnL hnS hsize e idx u₀ v₀
    D.atlas D.jetCoordinates num f₀ hf b m₀.val.1 m₀.val.2 (fun a j => (m₀.property a j).1)
    (fun a j => (m₀.property a j).2) c (fun _ => one_ne_zero) D.name
    (fun j => j.1.val) (fun j => j.2.val) (fun j => j.1.property.2) (fun j a => (lib.1 _ j.2.property a).1)
    (fun j a x => ((lib.1 _ j.2.property a).2 (mem_range_self x)).1)
  have hu : K ≤ Fintype.card U :=
    calc
      K ≤ selectedRegisterWidth n := hK
      _ = Fintype.card (Fin (selectedRegisterWidth n)) := (Fintype.card_fin _).symm
      _ ≤ Fintype.card U := Fintype.card_le_of_injective u₀ u₀.injective
  have hv : K ≤ Fintype.card V :=
    calc
      K ≤ selectedRegisterWidth n := hK
      _ = Fintype.card (Fin (selectedRegisterWidth n)) := (Fintype.card_fin _).symm
      _ ≤ Fintype.card V := Fintype.card_le_of_injective v₀ v₀.injective
  have h100 : 100 ≤ n := by omega
  let W₀ : Set (CharacterNumbers n U V (Bank n)) := W ∩ separatedPublicNumbers h100
  let W₁ : Set (CharacterNumbers n U V (Bank n)) :=
    W₀ ∩ {w | smallNumericalRegisters (J := Free n I₀) K w}
  let W₂ : Set (CharacterNumbers n U V (Bank n)) :=
    W₁ ∩ {w | smallNumericalRegisters (J := Free n (I₀ ⊕ E₀)) K w}
  have h₀ : IsOpen W₀ := hW.inter (separatedPublicNumbers_open h100)
  have h₁ : IsOpen W₁ := h₀.inter (smallNumericalRegisters_open (J := Free n I₀) K)
  have h₂ : IsOpen W₂ := h₁.inter (smallNumericalRegisters_open (J := Free n (I₀ ⊕ E₀)) K)
  have m₀open : W₀.Nonempty := separatedPublicNumbers_meets h100 W hW hw
  have m₁ : W₁.Nonempty := smallNumericalRegisters_in_open
    (O := OldLine n) (U := U) (A := Bank n) (L := V) (B := Bank n) (R := V)
    (J := Free n I₀) K hu hv hv W₀ h₀ m₀open
  have m₂ : W₂.Nonempty := smallNumericalRegisters_in_open
    (O := OldLine n) (U := U) (A := Bank n) (L := V) (B := Bank n) (R := V)
    (J := Free n (I₀ ⊕ E₀)) K hu hv hv W₁ h₁ m₁
  obtain ⟨w,hw⟩ := m₂
  have freq := frequently_ae_mem_iff.mpr (((h₂.preimage num.continuous).measure_pos volume
    (show (num ⁻¹' W₂).Nonempty from ⟨num.symm w,by simpa using hw⟩)).ne')
  obtain ⟨u,hu,helm,hrows⟩ := (freq.and_eventually (main.and rows)).exists
  obtain ⟨t,ht,hcandidate,hmat⟩ := ((frequently_ae_mem_iff.mpr hP.ne').and_eventually
    ((helm hu.1.2 hu.2).and (hrows hu.2))).exists
  refine ⟨C,hC,dist,old,ho,bank,hb,lib,num u,hu.1.1.1,t,ht,?_⟩
  intro region hregion
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let base : AllCoordinates n pos U V := ((num u,c),m₀)
  have hraw i : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i)
  have fourier := NativeCoefficientFiber.toNativeFourierFiber D Cdrop h100 (by omega) f₀ hf t b g lo hi hl C dist
    old bank lib (num u) hu.1.1.2 region (hcandidate region hregion)
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := fourier
  let j : Layouts := (⟨ρ,hρ,prog.smooth⟩,⟨θ,hθ⟩)
  let recv := fundedReceiver D.name
  let amp := siteAmplitude upperSiteLabel d
  let pulse := Fin.last D.beforePulse
  have hzero := installed_amplitude_off pos D.name raw base ρ sf θ sw K O d ds η sites tubes
  have rank := hmat j sf prog recv amp pulse C (rowCode code) hdist hdet hzero
  unfold NativeFullRankFiber
  intro raw' base'
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,good,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro δ hδ J hJ mem
  obtain ⟨N,hN,inN,stable⟩ := integer_master_window pos axis (primaryTemplate n) Nmin D.atlas b D.name
    ρ θ prog.smooth (fun a => (lib.1 θ hθ a).1) raw hraw base recv pulse amp
    (fun i => (siteAmplitude_contMDiff upperSiteLabel d sites.layout.donor_smooth i).continuous) C (rowCode code) δ lo hi
    (fun x s hs τ φ => rank x s (hl.trans_le hs.1) δ hδ.ne' (phaseValue τ) (phaseValue φ))
  obtain ⟨z,m,hm,terminal⟩ := choose (J ∩ N) (hJ.inter hN) ⟨mem,inN⟩
  refine ⟨z,m,hm.1,terminal,?_⟩
  intro mark
  exact stable z m hm.2 mark.1 mark.2.2.val mark.2.2.property
    (fun a g => publicAngle axis z.elementary a g 0 mark.2.1) (fun a g => publicAngle axis z.elementary a g 1 mark.2.1)

#print axioms NativeInventory.elect_full_rank

end CriticalEmbedding.Coefficients.FlagStarRows
