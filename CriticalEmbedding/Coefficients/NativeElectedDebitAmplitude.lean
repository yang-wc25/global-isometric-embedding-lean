import CriticalEmbedding.Coefficients.NativeElectedSliceRegularity
import CriticalEmbedding.Coefficients.InstalledPhaseBudgets

/-! The slow four-part tensor is chosen in the material variables before
any normal spray. Prescribing a material energy for each optional label
makes its tensor price independent of the preceding pulse slice. -/

noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SliceCoordinates Stress NativeStress Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open Installation.TerminalShapeBudget Installation.TerminalMetricBudget
open scoped AtlasParameterInstances

attribute [local instance] rewrittenPlaneFintype rewrittenFlagFintype
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "Label" => Fin (4*n)

local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)


namespace SliceCoordinates

variable (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
variable (spray : HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)

local notation "ℓ" => sprayLabel n
local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)
local notation "cols" => electedSliceColumnOfEnergy «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray
local notation "table" => electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray

theorem electedSliceColumn_energyOfEnergy (q : Raw) (pulse : M → Pulse) (i : OldLine n) (x : M) :
    (1/2 : ℝ)*∑ k : Fin 2,(‖pairCos (cols q pulse i x) k‖^2+‖pairSin (cols q pulse i x) k‖^2)/
      (TerminalFourierData.harmonicOrder k : ℝ)^2=radius i (Time ord (x,pulse x))^2 := by
  rw [true_pair_energy]
  change seedColumnEnergy ((Ωat B radius ord) q (x,pulse x) ((sprayLabel n).symm i))=_
  have h := spray.choose_spec.2.2 q (x,pulse x) ((sprayLabel n).symm i)
  simpa only [Equiv.apply_symm_apply] using h

variable (ordinaryRatio : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio strength : ℝ)
  (pulseAmp pulseEnergy : M → ℝ)

local notation "debit" => electedSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ord radius
  ordinaryRatio pulseRatio terminalRatio strength pulseAmp pulseEnergy

theorem electedSlowDebit_closedOfEnergy (q : Raw) (pulse : M → Pulse) :
    (table q pulse).install (debit pulse)=debit pulse := by
  let T := table q pulse
  let H := debit pulse
  have u : (fun i => T.read (T.primaryU i))=H.primaryU :=
    funext fun i => funext fun x => nativeFourierTable_public_phase «D» raw z seed id i 0 x
  have v : (fun i => T.read (T.primaryV i))=H.primaryV :=
    funext fun i => funext fun x => nativeFourierTable_public_phase «D» raw z seed id i 1 x
  have phase : (fun i => T.read (T.residualRow i))=H.residualPhase :=
    funext fun i => funext fun x => nativeFourierTable_old_phase «D» raw z seed id i x
  have pay : (fun i x => (1/2:ℝ)*∑ k : Fin 2,(‖T.cosAccel i x k‖^2+‖T.sinAccel i x k‖^2)/
      (TerminalFourierData.harmonicOrder k:ℝ)^2)=H.residualEnergy :=
    funext fun i => funext fun x => electedSliceColumn_energyOfEnergy «D» raw z m ρ sf θ d ds ε δ C code
      ord radius B spray q pulse i x
  change T.install H=H
  rw [TerminalFourierData.install,u,v,phase,pay]

theorem electedFourierTable_meanOfEnergy (hn : 100≤n) (separated : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (q : Raw) (pulse : M → Pulse) :
    let T := table q pulse
    let H := debit pulse
    T.RowSeparation H ∧ T.install H=H ∧
      ∀ «λ₀» x (u v : TangentSpace IM x),H.family «λ₀» x u v=T.meanValue H «λ₀» x u v := by
  intro T H
  have sep : T.RowSeparation H := elected_integer_row_separation hn z separated T H
    upperSiteLabel d (fundedReceiver «D».name) C (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))
  have installed : T.install H=H := electedSlowDebit_closedOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray
    ordinaryRatio pulseRatio terminalRatio strength pulseAmp pulseEnergy q pulse
  refine ⟨sep,installed,?_⟩
  intro «λ₀» x u v
  rw [← T.family_apply_eq_meanValue H sep,installed]

end SliceCoordinates

namespace SliceCoordinates

variable (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
variable (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)

local notation "ℓ" => sprayLabel n
local notation "Time" ord:arg y:arg => ((Prod.fst (y : UnitSlow),Subtype.val (sprayPulse lo hi ord (Prod.snd (y : UnitSlow)))) : M×ℝ)
local notation "Coeffs" B:arg ord:arg => (fun (i : Label) (y : UnitSlow) => energyColumnOperator (B (Time ord y) (ℓ i)))
local notation "Rads" radius:arg ord:arg => (fun (i : Label) (y : UnitSlow) => radius (ℓ i) (Time ord y))
local notation "Ωat" B:arg radius:arg ord:arg => referenceNormalSprayGlobalFamily (I := IM) f (Prod.fst : UnitSlow → M)
  (Rads radius ord) (fun _ _ => (1:ℝ)) (Coeffs B ord)
local notation "cols" => electedSliceColumn «D» raw z m ρ sf θ d ds ε δ C code ord radius B spray
local notation "table" => electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray

theorem electedSliceColumn_energy (q : Raw) (pulse : M → Pulse) (i : OldLine n) (x : M) :
    (1/2 : ℝ)*∑ k : Fin 2,(‖pairCos (cols q pulse i x) k‖^2+‖pairSin (cols q pulse i x) k‖^2)/
      (TerminalFourierData.harmonicOrder k : ℝ)^2=radius i (Time ord (x,pulse x))^2 := by
  rw [true_pair_energy]
  change seedColumnEnergy ((Ωat B radius ord) q (x,pulse x) ((sprayLabel n).symm i))=_
  have h := spray.choose_spec.2.2.1 q (x,pulse x) ((sprayLabel n).symm i)
  simpa only [Equiv.apply_symm_apply] using h

variable (ordinaryRatio : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio strength : ℝ)
  (pulseAmp pulseEnergy : M → ℝ)

local notation "debit" => electedSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ord radius
  ordinaryRatio pulseRatio terminalRatio strength pulseAmp pulseEnergy

theorem electedSlowDebit_closed (q : Raw) (pulse : M → Pulse) :
    (table q pulse).install (debit pulse)=debit pulse := by
  let T := table q pulse
  let H := debit pulse
  have u : (fun i => T.read (T.primaryU i))=H.primaryU :=
    funext fun i => funext fun x => nativeFourierTable_public_phase «D» raw z seed id i 0 x
  have v : (fun i => T.read (T.primaryV i))=H.primaryV :=
    funext fun i => funext fun x => nativeFourierTable_public_phase «D» raw z seed id i 1 x
  have phase : (fun i => T.read (T.residualRow i))=H.residualPhase :=
    funext fun i => funext fun x => nativeFourierTable_old_phase «D» raw z seed id i x
  have pay : (fun i x => (1/2:ℝ)*∑ k : Fin 2,(‖T.cosAccel i x k‖^2+‖T.sinAccel i x k‖^2)/
      (TerminalFourierData.harmonicOrder k:ℝ)^2)=H.residualEnergy :=
    funext fun i => funext fun x => electedSliceColumn_energy «D» raw z m ρ sf θ d ds ε δ C code
      ord radius B spray q pulse i x
  change T.install H=H
  rw [TerminalFourierData.install,u,v,phase,pay]

theorem electedFourierTable_mean (hn : 100≤n) (separated : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (q : Raw) (pulse : M → Pulse) :
    let T := table q pulse
    let H := debit pulse
    T.RowSeparation H ∧ T.install H=H ∧
      ∀ «λ₀» x (u v : TangentSpace IM x),H.family «λ₀» x u v=T.meanValue H «λ₀» x u v := by
  intro T H
  have sep : T.RowSeparation H := elected_integer_row_separation hn z separated T H
    upperSiteLabel d (fundedReceiver «D».name) C (restoredMasterCode z «D».name (fundedReceiver «D».name) (rowCode code))
  have installed : T.install H=H := electedSlowDebit_closed «D» raw z m ρ sf θ d ds ε δ C code seed ord radius B spray
    ordinaryRatio pulseRatio terminalRatio strength pulseAmp pulseEnergy q pulse
  refine ⟨sep,installed,?_⟩
  intro «λ₀» x u v
  rw [← T.family_apply_eq_meanValue H sep,installed]

end SliceCoordinates

variable (energyRadius : OldLine n → M → ℝ)
  (ordinaryRatio : Fin «D».beforePulse → ℝ) (pulseRatio terminalRatio strength : ℝ)
  (pulseAmp pulseEnergy : M → ℝ)

local notation "radii" => (fun (j : OldLine n) (y : M×ℝ) => energyRadius j (Prod.fst y))
local notation "weight" => (fun i : Fin «D».beforePulse => physicalDonorWeight ds upperSiteLabel strength (Fin.castSucc i))

/-- The smooth debit determined by the scalar installation and the
prescribed material energies, before any horizontal immersion is chosen. -/
def materialEnergyDebit :
    SlowDebit.FourPartData (Fin «D».beforePulse) (OldLabel n) (Fin («D».beforePulse+1)) (PublicMode n)
      (RetainedSite n («D».beforePulse+1)) M :=
  {nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ordinaryRatio pulseRatio terminalRatio weight pulseAmp pulseEnergy
    with residualEnergy := fun j x => energyRadius j x ^ 2}

local notation "H" => materialEnergyDebit «D» raw z m ρ sf θ d ds ε δ C code energyRadius
  ordinaryRatio pulseRatio terminalRatio strength pulseAmp pulseEnergy

theorem electedSlowDebit_material (ord : lo≤hi) (pulse : M → Pulse) :
    electedSlowDebit «D» raw z m ρ sf θ d ds ε δ C code ord radii ordinaryRatio pulseRatio
      terminalRatio strength pulseAmp pulseEnergy pulse=H := rfl

/-- All the scalar fields that enter the four summands are measured
on the actual integer material rows. -/
theorem materialEnergyDebit_smooth (positive : 0<strength)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf j))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (rangeSite : ∀ j,range (ds j)⊆Icc 0 1)
    (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hsol : ContMDiff IM 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε))
    (rad : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (energyRadius i))
    (amp : ContMDiff IM 𝓘(ℝ,ℝ) ∞ pulseAmp) (energy : ContMDiff IM 𝓘(ℝ,ℝ) ∞ pulseEnergy) :
    (H).Smooth (n := n) := by
  refine ⟨fun i _ => physicalDonorWeight_smooth ds hsite rangeSite upperSiteLabel positive i.castSucc,
    fun i _ => (contMDiff_pi_module_iff.mp hsol) i.castSucc,amp,energy,
    (contMDiff_pi_module_iff.mp hsol) (Fin.last «D».beforePulse),
    fun j _ => installedOptionalMask_smooth «D» sf ds hflag hsite j,
    fun j _ => (rad j).pow 2,fun j _ => installedOptionalScalar_smooth «D» raw z hf j,
    fun _ _ s _ => hinner s,?_,?_⟩
  · intro l _
    exact carrierPhase_smooth (I := IM) z raw hf (.inr (l,0))
  · intro l _
    exact carrierPhase_smooth (I := IM) z raw hf (.inr (l,1))

/-- A positive price for each amplitude exists on the whole material
manifold before the later choice of the base immersion and of all
terminal scales. The interval for the coupling is paid by the
original solved-family window. -/
theorem materialEnergyDebit_price_window (metric : Reference.Draft.Metric n M)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf j))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (rangeSite : ∀ j,range (ds j)⊆Icc 0 1)
    (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (win : NativeExactHeldWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ limit : ℝ,0<limit ∧ ∀ ε'∈Ioc 0 limit,
      ∀ (r : OldLine n → M → ℝ) (ordRatio : Fin «D».beforePulse → ℝ) (pRatio tRatio cost : ℝ)
        (pAmp pEnergy : M → ℝ),
      0<cost → (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (r i)) →
        ContMDiff IM 𝓘(ℝ,ℝ) ∞ pAmp → ContMDiff IM 𝓘(ℝ,ℝ) ∞ pEnergy →
      let D₀ := materialEnergyDebit «D» raw z m ρ sf θ d ds ε' δ C code r ordRatio pRatio tRatio cost pAmp pEnergy
      D₀.Smooth (n := n) ∧ ∃ L : ℝ,0<L ∧ ∀ A : ℝ,Phase1.IsSmoothSymmetricTensor (D₀.family (n := n) A) ∧
        ∀ x v,|D₀.family A x v v|≤L*A^2*metric.inner x v v := by
  obtain ⟨_,_,limit,_,hp,_,_,_,_,_,works,_⟩ := win
  refine ⟨limit,hp,?_⟩
  intro ε' hε r ordRatio pRatio tRatio cost pAmp pEnergy hc hr ha he D₀
  have sol := (works ε' (by rw [abs_of_pos hε.1]; exact hε.2)).1
  have smooth : D₀.Smooth (n := n) := materialEnergyDebit_smooth «D» raw z m ρ sf θ d ds ε' δ C code r
    ordRatio pRatio tRatio cost pAmp pEnergy hc hf hflag hsite rangeSite hinner sol hr ha he
  exact ⟨smooth,D₀.amplitude_family metric smooth⟩

/-- The price of the original material debit also bounds the mean of
every elected physical table in every preceding pulse slice. -/
theorem materialEnergyDebit_transfer_price (ord : lo≤hi) (B : M×ℝ → Arr)
    (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radii B)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (metric : Reference.Draft.Metric n M) (L : ℝ)
    (price : ∀ A x v,|(H).family (n := n) A x v v|≤L*A^2*metric.inner x v v)
    (q : Raw) (pulse : M → Pulse) :
    let T := electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed ord radii B spray q pulse
    T.install H=H ∧ (∀ A x (u v : TangentSpace IM x),T.meanValue H A x u v=(H).family A x u v) ∧
      ∀ A x v,|T.meanValue H A x v v|≤L*A^2*metric.inner x v v := by
  intro T
  obtain ⟨_,installed,mean⟩ := electedFourierTable_mean «D» raw z m ρ sf θ d ds ε δ C code seed ord radii B spray
    ordinaryRatio pulseRatio terminalRatio strength pulseAmp pulseEnergy hn hz q pulse
  change T.install H=H at installed
  change ∀ A x (u v : TangentSpace IM x),(H).family A x u v=T.meanValue H A x u v at mean
  refine ⟨installed,fun A x u v => (mean A x u v).symm,?_⟩
  intro A x v
  rw [← mean A x v v]
  exact price A x v

theorem materialEnergyDebit_transfer_priceOfEnergy (ord : lo≤hi) (B : M×ℝ → Arr)
    (spray : HistorySprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radii B)
    (hn : 100≤n) (hz : z.normalized (fundedTorusAxis n)∈separatedPublicNumbers hn)
    (metric : Reference.Draft.Metric n M) (L : ℝ)
    (price : ∀ A x v,|(H).family (n := n) A x v v|≤L*A^2*metric.inner x v v)
    (q : Raw) (pulse : M → Pulse) :
    let T := electedFourierTableOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord radii B spray q pulse
    T.install H=H ∧ (∀ A x (u v : TangentSpace IM x),T.meanValue H A x u v=(H).family A x u v) ∧
      ∀ A x v,|T.meanValue H A x v v|≤L*A^2*metric.inner x v v := by
  intro T
  obtain ⟨_,installed,mean⟩ := electedFourierTable_meanOfEnergy «D» raw z m ρ sf θ d ds ε δ C code seed ord radii B spray
    ordinaryRatio pulseRatio terminalRatio strength pulseAmp pulseEnergy hn hz q pulse
  change T.install H=H at installed
  change ∀ A x (u v : TangentSpace IM x),(H).family A x u v=T.meanValue H A x u v at mean
  refine ⟨installed,fun A x u v => (mean A x u v).symm,?_⟩
  intro A x v
  rw [← mean A x v v]
  exact price A x v

#print axioms materialEnergyDebit_transfer_priceOfEnergy
#print axioms materialEnergyDebit_price_window
#print axioms materialEnergyDebit_transfer_price

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
