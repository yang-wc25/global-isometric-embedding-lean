import CriticalEmbedding.Coefficients.NativeFourierElection

/-! Deterministic transfer to the Fourier fiber on an already selected raw
parameter. Further conull material tests can be intersected before this
transfer. -/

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

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

theorem NativeCoefficientFiber.toNativeFourierFiber {pos : 0<n} (D : NativeInventory I M n pos)
    (Cdrop : ℕ) {Nmin : Fin 2 → ℕ} (h100 : 100 ≤ n) (hsize : 6400*(2048+1) ≤ n)
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (lo hi : ℝ) (hl : 0<lo) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (distance : ∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ)) (lib : BankCutoffLibrary (I := I) bank)
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (sep : w ∈ separatedPublicNumbers h100) (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ))
    (source : NativeCoefficientFiber pos Cdrop (fundedTorusAxis n) (primaryTemplate n) Nmin D.enumeratedVertices
      D.reserve D.atlas D.jetCoordinates f₀ b D.name old bank g (Fin.last D.beforePulse) lo hi region
      ((w,fun _ => 1),initialMasterChoices n) t) :
    NativeFourierFiber D Cdrop Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,hgood,K,O,d,ds,η,sites,copies,code,hcode,hdet,ints⟩ := source
  unfold NativeFourierFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,hgood,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  intro J hJ hj
  have hopen := separatedPublicNumbers_open h100
  let numbers (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n)) := v.1.1
  have hπ : Continuous numbers := continuous_fst.comp continuous_fst
  obtain ⟨z,m,hmem,table,det,deleted,_⟩ := ints (J ∩ numbers ⁻¹' separatedPublicNumbers h100)
    (hJ.inter (hopen.preimage hπ)) ⟨hj,sep⟩
  let det' := restoredMasterCode z D.name (fundedReceiver D.name) (rowCode code)
  have detect := restoredMasterCode_detects z D.name _ _ (Fin.last D.beforePulse) _ (rowCode code) lo hi det
  have hraw (i) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i) := (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i)
  refine ⟨z,m,hmem.1,table,deleted,detect,DetectsOnPulse.thirteen _ _ _ _ det' lo hi detect C distance,?_,?_⟩
  · exact fun δ => installed_native_paid_window pos hsize D.heldCount (fundedTorusAxis n) z m raw hraw D.name base
      ρ sf θ sw K O d ds η sites tubes (lib.1 θ hθ) b g (Fin.last D.beforePulse) lo hi hl deleted δ C det'
  · exact ⟨h100,hmem.2⟩

#print axioms NativeCoefficientFiber.toNativeFourierFiber

end CriticalEmbedding.Coefficients.FlagStarRows
