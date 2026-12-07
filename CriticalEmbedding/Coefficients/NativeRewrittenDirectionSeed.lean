import CriticalEmbedding.Coefficients.NativeRewrittenSeed
import CriticalEmbedding.Coefficients.RewrittenInitialKernelWindow

/-! # The same integer candidate for the rewritten initial table and the actual prefix

The compact initial relation window can depend on the selected cutoffs
and the original material parameter. The chronological conclusions
already hold for the whole countable candidate menu on that parameter.
Both estimates are attached to the final candidate carrying the actual
paid kernel and the master Fourier data. -/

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

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

variable {pos : 0<n} (D : NativeInventory I M n pos)

/-- The selected program, row code, exact held window and both actual
restricted scalar estimates on the same restored integer pair. -/
def NativeRewrittenDirectionFiber (Cdrop : ℕ) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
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
          NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos D.name D.reserve D.atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass Cdrop pos D.name D.reserve D.atlas b held

/-- Specialize the seed tests after the actual flag, bank, sites and row
code have been selected. The late numerical neighborhood is intersected
once with the compact all-plane window of these very same rows. -/
theorem NativeExactHeldFiber.with_rewritten_direction (Cdrop : ℕ) (hn : 9 ≤ n) (Nmin : Fin 2 → ℕ)
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (lib : BankCutoffLibrary (I := I) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (seed : NativeRewrittenSeed D Cdrop Nmin f₀ t b old bank w)
    (full : NativeExactHeldFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C) :
    NativeRewrittenDirectionFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := full
  unfold NativeRewrittenDirectionFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  let axis := fundedTorusAxis n
  let e := (Fintype.equivFin (PhysicalVertices n (Fin D.ordinaryCount ⊕ Edge (oldIncidence pos)))).symm
  have hs := seed ρ hρ prog.smooth θ hθ
  have hraw (j : D.Inputs) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j) :=
    (hf j).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) j)
  obtain ⟨U,hU,hu,hwindow⟩ := RewrittenPrefix.integer_initial_window hn pos e axis (primaryTemplate n) Nmin
    D.atlas b D.name D.reserve ρ θ prog.smooth (fun l x => (prog.range l ⟨x,rfl⟩).1) prog.disjoint
    (fun a => (lib.1 θ hθ a).1) (fun a x => ((lib.1 θ hθ a).2 ⟨x,rfl⟩).1) raw hraw base (fun _ => one_ne_zero) hs.1
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hzm,cand,paid⟩ := choose δ hδ (J ∩ U) (hJ.inter hU) ⟨hbase,hu⟩
  exact ⟨z,m,hzm.1,cand,paid,hwindow z m hzm.2,hs.2 z m cand.1.member⟩

/-- Elect the two actual restricted-table properties and the original
exact positive-coupling kernel in one fiber over each prescribed
positive-measure code region. -/
theorem NativeInventory.elect_rewritten_direction_seed (Cdrop : ℕ)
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
        NativeRewrittenDirectionFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  intro b
  obtain ⟨C,hC,dist,old,ho,bank,hb,lib,w,hw',t,seed,full⟩ :=
    D.elect_exact_rewritten_seed Cdrop hn hd g f₀ hf Nmin lo hi hl W hW hw
  have h9 : 9 ≤ n := by
    have h := (le_max_left _ _).trans hn
    dsimp only [nativeCoefficientThreshold] at h
    omega
  exact ⟨C,hC,dist,old,ho,bank,hb,lib,w,hw',t,seed,fun region hreg =>
    NativeExactHeldFiber.with_rewritten_direction D Cdrop h9 Nmin f₀ hf t b g old bank lib w region lo hi C
      seed (full region hreg)⟩

#print axioms NativeExactHeldFiber.with_rewritten_direction
#print axioms NativeInventory.elect_rewritten_direction_seed

end CriticalEmbedding.Coefficients.FlagStarRows
