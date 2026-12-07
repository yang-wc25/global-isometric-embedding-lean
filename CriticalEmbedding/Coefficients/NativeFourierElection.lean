import CriticalEmbedding.Coefficients.InstalledFourierSeparation
import CriticalEmbedding.Coefficients.IntegerMasterRows

/-! The same distance-thirteen matrix and restored detector are used in
the stress window and in the terminal Fourier data. Restoring an integer
master divides its receiver's detector by that master's squared scale. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Manifold Filter MeasureTheory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n q : ℕ} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

theorem DetectsOnPulse.thirteen {m k : ℕ} (F : Fin q → M → ℝ) (recv : Fin q → Fin 2) (pulse : Fin q)
    (amp : Fin q → M → ℝ) (code : Fin q → Fin m → ℝ) (lo hi : ℝ) (det : DetectsOnPulse I F recv pulse amp code lo hi)
    (C : Matrix (Fin k) (Fin m) ℝ) (hC : ∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) :
    ∀ x s, s ∈ Icc lo hi → ∀ w : Fin q → ℝ, w ≠ 0 → (∑ i, w i • intrinsicScalarSquare (I := I) (F i) x) = 0 →
      ∃ a, 13 ≤ supportCard (C.mulVec (aggregate recv (pulseDiagonal pulse s) (fun i => amp i x) code w a)) := by
  intro x s hs w hw hz
  obtain ⟨a,ha⟩ := det x s hs w hw hz
  exact ⟨a,hC _ ha⟩

abbrev NativeInteger (n : ℕ) (pos : 0<n) (Nmin : Fin 2 → ℕ) :=
  SparseIntegerCharacters n pos (Bank n) (MasterRegister n) (PrimaryLabel n) (primaryTemplate n) Nmin

section Candidate

variable {pos : 0<n} (D : NativeInventory I M n pos)

def NativeFourierCandidate (Cdrop : ℕ) {Nmin : Fin 2 → ℕ} (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n) : Prop :=
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let held := restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw
  let recv := fundedReceiver D.name
  let pulse := Fin.last D.beforePulse
  let amp := siteAmplitude upperSiteLabel d
  let detector := restoredMasterCode z D.name recv (rowCode code)
  InstalledIntegerTable pos Cdrop (fundedTorusAxis n) D.enumeratedVertices D.reserve D.atlas D.jetCoordinates
      f₀ b t D.name ρ θ sw d g z m ∧
  MaterialDeletedSquares (I := I) (fun x j => held j x)
    (fun l => characterPhysicalFields (z.integerRead (fundedTorusAxis n)) (fun j => raw (.inl j)) (.inl (.inl l)))
    (siteColorBound (oldDegree n)) ((123*n+39)/40) ∧
  DetectsOnPulse I held recv pulse amp detector lo hi ∧
  (∀ x s, s ∈ Icc lo hi → ∀ w : Fin (D.beforePulse+1) → ℝ, w ≠ 0 →
    (∑ i, w i • intrinsicScalarSquare (I := I) (held i) x) = 0 →
    ∃ a, 13 ≤ supportCard (C.mulVec (aggregate recv (pulseDiagonal pulse s) (fun i => amp i x) detector w a))) ∧
  (∀ δ : ℝ, NativePaidWindow (fundedTorusAxis n) z m raw D.name ρ sf θ d ds b g pulse lo hi δ C detector) ∧
  ∃ hn : 100 ≤ n, z.normalized (fundedTorusAxis n) ∈ separatedPublicNumbers hn

theorem NativeFourierCandidate.rowSeparation (Cdrop : ℕ) {Nmin : Fin 2 → ℕ} (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (ρ sf : OldLine n → M → ℝ)
    (θ sw : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (cand : NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m)
    {O : Type*} {F : M → Type*} (terminal : TerminalFourierData (Register n) (OldLabel n) (PublicMode n) M F)
    (debit : SlowDebit.FourPartData O (OldLabel n) (Fin (D.beforePulse+1)) (PublicMode n) (RetainedSite n (D.beforePulse+1)) M) :
    (withElectedRows terminal Sigma.fst (@firstPublic n) (@secondPublic n) register z.oldRows z.elementary).RowSeparation
      (SiteCodeMenu.fromCode debit upperSiteLabel d (fundedReceiver D.name) C
        (restoredMasterCode z D.name (fundedReceiver D.name) (rowCode code))) := by
  obtain ⟨hn,sep⟩ := cand.2.2.2.2.2
  exact elected_integer_row_separation hn z sep terminal debit upperSiteLabel d (fundedReceiver D.name) C _

/-- The flags, both pairs of switches, protected-copy partition supports
and detector precede every further open numerical restriction. The final
integer tuple meets that restriction and pays the Fourier and C05 tests. -/
def NativeFourierFiber (Cdrop : ℕ) (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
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
    ClosedCopyPrograms D.name K d ds ∧
    ∃ code ∈ region,
      DetectsScalarRows I (rewrittenList pos D.name raw ρ θ base) (fundedReceiver D.name) (Fin.last D.beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code z m

theorem NativeInventory.elect_fourier (Cdrop : ℕ) (hn : nativeCoefficientThreshold Cdrop ≤ n)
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
      NativeFourierFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  intro b
  have hsize : 6400*(2048+1) ≤ n := by dsimp [nativeCoefficientThreshold] at hn; omega
  have h100 : 100 ≤ n := by omega
  obtain ⟨C,hC,distance⟩ := exists_thirteen_nonzero_code (colors n)
  have hopen := separatedPublicNumbers_open h100
  obtain ⟨old,ho,bank,hb,lib,w,hw',t,ht,full⟩ := D.elect_in_material_region Cdrop hn hd g f₀ hf Nmin lo hi hl
    (W ∩ separatedPublicNumbers h100) (hW.inter hopen) (separatedPublicNumbers_meets h100 W hW hw) P hP
  refine ⟨C,hC,distance,old,ho,bank,hb,lib,w,hw'.1,t,ht,?_⟩
  intro region hreg
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,hgood,K,O,d,ds,η,sites,copies,code,hcode,hdet,ints⟩ := full region hreg
  unfold NativeFourierFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,hgood,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro J hJ hj
  let π (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) := v.1.1
  have hπ : Continuous π := continuous_fst.comp continuous_fst
  obtain ⟨z,m,hmem,table,det,deleted,_⟩ := ints (J ∩ π ⁻¹' separatedPublicNumbers h100)
    (hJ.inter (hopen.preimage hπ)) ⟨hj,hw'.2⟩
  let det' := restoredMasterCode z D.name (fundedReceiver D.name) (rowCode code)
  have detect := restoredMasterCode_detects z D.name _ _ (Fin.last D.beforePulse) _ (rowCode code) lo hi det
  have hraw (i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i)
  refine ⟨z,m,hmem.1,table,deleted,detect,DetectsOnPulse.thirteen _ _ _ _ det' lo hi detect C distance,?_,?_⟩
  · exact fun δ => installed_native_paid_window pos hsize D.heldCount (fundedTorusAxis n) z m raw hraw D.name base
      ρ sf θ sw K O d ds η sites tubes (lib.1 θ hθ) b g (Fin.last D.beforePulse) lo hi hl deleted δ C det'
  · exact ⟨h100,hmem.2⟩

end Candidate

#print axioms NativeFourierCandidate.rowSeparation
#print axioms NativeInventory.elect_fourier

end CriticalEmbedding.Coefficients.FlagStarRows
