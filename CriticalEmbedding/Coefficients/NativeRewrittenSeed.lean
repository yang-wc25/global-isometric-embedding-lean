import CriticalEmbedding.Coefficients.NativeGammaKernel
import CriticalEmbedding.Coefficients.RewrittenComplexSection
import CriticalEmbedding.Coefficients.RewrittenPrefixElection

/-!
# The actual C04 tests on the same native coefficient seed

The extra sparse tests are imposed before choosing the original raw
parameter. The actual restored-prefix tests cover the preselected
integer candidates on that same tuple. The inertia open region, full
master rank, Fourier separation, exact stress kernel and C05 paid
window keep their existing order of choices.
-/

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

/-- All actual rewritten graph tests at the real seed, and all true
chronological tests for later integer candidates, on one raw parameter.
Both cutoff libraries were chosen before this parameter. -/
def NativeRewrittenSeed (Cdrop : ℕ) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ E) (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n)) : Prop :=
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let m₀ := initialMasterChoices n
  let c : PhysicalShift n pos := fun _ => 1
  let e := (Fintype.equivFin (PhysicalVertices n (Fin D.ordinaryCount ⊕ Edge (oldIncidence pos)))).symm
  ∀ ρ ∈ old, (∀ l, ContMDiff I 𝓘(ℝ,ℝ) ∞ (ρ l)) → ∀ θ ∈ bank,
    (∀ center : D.atlas.centers, ∀ x (hx : x ∈ (extChartAt I (center : M)).source),
      programSparseTests (I := I) pos e m₀.val.1 m₀.val.2
        (fun a j => (m₀.property a j).1) (fun a j => (m₀.property a j).2) c w ρ θ raw x (materialChartBasis b hx)) ∧
    ∀ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
      IsCandidatePair pos (fundedTorusAxis n) (primaryTemplate n) Nmin z m →
        RewrittenPrefix.RestoredPrefixPass Cdrop pos D.name D.reserve D.atlas b
          (restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw)

/-- The native full-rank choice with the additional C04 tests imposed
inside the same Fubini selection. The raw region can be the original
nonempty open inertia region; no subsequent material parameter is chosen. -/
theorem NativeInventory.elect_full_rank_rewritten (Cdrop : ℕ) (hn : nativeCoefficientThreshold Cdrop ≤ n)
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
    ∃ w ∈ W, ∃ t ∈ P, NativeRewrittenSeed D Cdrop Nmin f₀ t b old bank w ∧
      ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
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
  let rawidx := Fintype.equivFin (RegisteredInputs V V U (Free n (I₀ ⊕ E₀)) × Fin n)
  have graphTests := ae_program_sparse_tests pos hg e idx rawidx u₀ v₀ D.atlas D.jetCoordinates num
    f₀ hf b m₀.val.1 m₀.val.2 (fun a j => (m₀.property a j).1) (fun a j => (m₀.property a j).2)
    c old ho bank hb lib
  have prefixTests := RewrittenPrefix.ae_candidate_rewritten_prefix Cdrop hpref hres pos axis
    (primaryTemplate n) Nmin D.name D.reserve old ho bank hb D.atlas D.jetCoordinates f₀ hf b
  have cap {A : Type} [Fintype A] (i : Fin (selectedRegisterWidth n) ↪ A) : K ≤ Fintype.card A :=
    hK.trans (by simpa using Fintype.card_le_of_injective i i.injective)
  have h100 : 100 ≤ n := by omega
  let S (j : Type) [Fintype j] := {w : CharacterNumbers n U V (Bank n) | smallNumericalRegisters (J := j) K w}
  let W₀ := W ∩ separatedPublicNumbers h100
  let W₁ := W₀ ∩ S (Free n I₀)
  let W₂ := W₁ ∩ S (Free n (I₀ ⊕ E₀))
  have h₀ : IsOpen W₀ := hW.inter (separatedPublicNumbers_open h100)
  have h₁ : IsOpen W₁ := h₀.inter (smallNumericalRegisters_open _)
  have h₂ : IsOpen W₂ := h₁.inter (smallNumericalRegisters_open _)
  have m₀open := separatedPublicNumbers_meets h100 W hW hw
  have m₁ := smallNumericalRegisters_in_open (J := Free n I₀) K (cap u₀) (cap v₀) (cap v₀) W₀ h₀ m₀open
  obtain ⟨w,hw⟩ := smallNumericalRegisters_in_open (J := Free n (I₀ ⊕ E₀)) K (cap u₀) (cap v₀) (cap v₀) W₁ h₁ m₁
  have freq := frequently_ae_mem_iff.mpr (((h₂.preimage num.continuous).measure_pos volume
    (show (num ⁻¹' W₂).Nonempty from ⟨num.symm w,by
      change num (num.symm w) ∈ W₂
      rw [num.apply_symm_apply]
      change w ∈ W₁ ∧ smallNumericalRegisters (J := Free n (I₀ ⊕ E₀)) K w
      exact hw⟩)).ne')
  obtain ⟨u,hu,helm,hrows,hgraph⟩ := (freq.and_eventually (main.and (rows.and graphTests))).exists
  obtain ⟨t,ht,hcandidate,hmat,hgraphAt,hprefix⟩ := ((frequently_ae_mem_iff.mpr hP.ne').and_eventually
    ((helm hu.1.2 hu.2).and ((hrows hu.2).and ((hgraph hu.2).and prefixTests)))).exists
  have seed : NativeRewrittenSeed D Cdrop Nmin f₀ t b old bank (num u) := by
    dsimp only [NativeRewrittenSeed]
    intro ρ hρ hr θ hθ
    refine ⟨?_,?_⟩
    · intro center x hx
      exact hgraphAt ρ hρ hr θ hθ center x hx
    · intro z m hcand
      exact hprefix ρ hρ hr θ hθ (fun a => (lib.1 θ hθ a).1) z m hcand
  refine ⟨C,hC,dist,old,ho,bank,hb,lib,num u,hu.1.1.1,t,ht,seed,?_⟩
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

/-- One final seed has the original two inertia bounds, all true C04
seed and integer-prefix tests, and the paid exact held kernel. The
absolute threshold precedes the manifold and the prescribed metric. -/
theorem NativeInventory.elect_exact_rewritten_seed (Cdrop : ℕ)
    (hn : max (nativeCoefficientThreshold Cdrop) (FundedInertia.fundedInertiaThreshold 35) ≤ n)
    (hd : Module.finrank ℝ E = n) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (Nmin : Fin 2 → ℕ)
    (lo hi : ℝ) (hl : 0<lo)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W)
    (hw : W.Nonempty) :
    let b := (Module.finBasis ℝ E).reindex (finCongr hd)
    ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
    ∃ w ∈ W, ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
      NativeRewrittenSeed D Cdrop Nmin f₀ t b old bank w ∧
      ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
        NativeExactHeldFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  intro b
  let ord : Fin D.ordinaryCount ↪ D.Inputs := ordinaryRawInput.trans Function.Embedding.inl
  obtain ⟨O,hO,⟨v,hv⟩,hin⟩ := FundedInertia.funded_affine_inertia_open pos ((le_max_right _ _).trans hn)
    D.heldCount D.name ord D.atlas b hd f₀ hf
  let P := D.jetCoordinates ⁻¹' O
  have hP : 0 < volume P :=
    (hO.preimage D.jetCoordinates.continuous).measure_pos volume ⟨D.jetCoordinates.symm v,by simpa using hv⟩
  obtain ⟨C,hC,h13,old,ho,bank,hb,lib,w,hw',t,ht,seed,full⟩ :=
    D.elect_full_rank_rewritten Cdrop ((le_max_left _ _).trans hn) hd g f₀ hf Nmin lo hi hl W hW hw P hP
  refine ⟨C,hC,h13,old,ho,bank,hb,lib,w,hw',t,seed,?_⟩
  intro region hr
  have inertia := NativeFullRankFiber.addInertia D Cdrop Nmin f₀ t b g old bank w region lo hi hl C
    (hin (D.jetCoordinates t) ht) (full region hr)
  have coupled := NativeFullInertiaFiber.coupled D Cdrop Nmin f₀ hf t b g old bank lib w region lo hi C inertia
  exact NativeCoupledKernelFiber.exact_held D Cdrop Nmin f₀ hf t b g old bank w region lo hi C coupled

#print axioms NativeInventory.elect_full_rank_rewritten
#print axioms NativeInventory.elect_exact_rewritten_seed

end CriticalEmbedding.Coefficients.FlagStarRows
