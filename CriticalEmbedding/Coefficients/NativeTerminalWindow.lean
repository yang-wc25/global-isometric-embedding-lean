import CriticalEmbedding.Coefficients.InstalledReferenceFourier
import CriticalEmbedding.Coefficients.PhysicalDonorStrength

/-! The same measured fields, normal-sphere parameter, donor switches
and corrected integer code occur in the terminal mean and angular tests.
Finite normal parameters and the two scale windows are chosen before
the old pulse is read. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Function Set Bundle Matrix Manifold MeasureTheory GlobalEmbedding.Paper Stress Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped ContDiff Classical BigOperators Topology AtlasParameterInstances

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)

private local instance nativeTerminalWindowCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

def TerminalFieldsAt (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
    (a : NormalCoefficientParameters n) (ε : ℝ) : Prop :=
  ∀ (strength : ℝ), 1≤strength → ∀ (pulse : M → Icc lo hi) (ordinaryRatio : Fin D.beforePulse → ℝ)
      (pulseRatio terminalRatio : ℝ) (pulseAmp pulseEnergy : M → ℝ),
    let weight := fun i : Fin D.beforePulse => physicalDonorWeight ds upperSiteLabel strength i.castSucc
    let T := nativeFourierTable D raw z seed (id : M → M)
    let H : SlowDebit.FourPartData (Fin D.beforePulse) (OldLabel n) (Fin (D.beforePulse+1))
        (PublicMode n) (RetainedSite n (D.beforePulse+1)) M :=
      nativeSlowDebit (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
        D raw z m ρ sf θ d ds ε δ C ordinaryRatio pulseRatio terminalRatio weight pulseAmp pulseEnergy
    let P := terminalSpray seed id pulse a
    let T' := {T with cosAccel := fun j x => pairCos (P j x), sinAccel := fun j x => pairSin (P j x)}
    (∀ i, ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (weight i)) ∧
    (∀ s, ∀ x∈tsupport (d s), physicalDonorWeight ds upperSiteLabel strength (upperSiteLabel s) x=1) ∧
    (∀ i x, |(physicalDonorWeight ds upperSiteLabel strength i x)⁻¹-(1-donorFraction ds upperSiteLabel i x)| ≤ 1/strength) ∧
    (∀ i x, physicalLeftMultiplier ds upperSiteLabel strength i.castSucc x * H.ordinaryWeight i x=1) ∧
    (∀ i x, 3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range ∧
      (1/2:ℝ)*(∑ k : Fin 2, (‖T'.cosAccel i x k‖^2+‖T'.sinAccel i x k‖^2)/(TerminalFourierData.harmonicOrder k : ℝ)^2) = 1) ∧
    T.RowSeparation H ∧ T.install H=H ∧ T'.install H=H ∧
    ∀ (amp : ℝ) (x : M) (v w : TangentSpace Iₘ x), H.family amp x v w=T'.meanValue H amp x v w

theorem terminalFieldsAt_of_same_candidate (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
    (Cdrop : ℕ) (f₀ : D.Inputs → M → ℝ) (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ)
    (sw : Fin 2 → M → ℝ) (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n (D.beforePulse+1) → Set M) (η : ℝ)
    (sites : InstalledRewrittenSites (I := Iₘ) pos D.name (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) v ρ sf θ sw K O d ds η)
    (cand : NativeFourierCandidate (n := n) (M := M) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (pos := pos) (Nmin := Nmin) (code := code) D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C z m)
    (a : NormalCoefficientParameters n) (rank : ∀ i x, 3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (ε : ℝ) : TerminalFieldsAt D (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) z m ρ sf θ d ds lo hi δ C code seed a ε := by
  intro strength hs pulse ordinaryRatio pulseRatio terminalRatio pulseAmp pulseEnergy weight T H P T'
  obtain ⟨ws,wm,winv,mulw⟩ := InstalledRewrittenSites.physical_weights D.name _ v ρ sf θ sw K O d ds η sites
    (C := strength) (by linarith : 0<strength)
  obtain ⟨sep,h₀,all⟩ := NativeFourierCandidate.reference_fourier_mean D z seed Cdrop f₀ t b g ρ sf θ sw d ds lo hi C code m
    cand ε δ ordinaryRatio pulseRatio terminalRatio weight pulseAmp pulseEnergy
  obtain ⟨h₁,he⟩ := all a pulse
  refine ⟨fun i => ws i.castSucc,wm,winv,fun i x => mulw i.castSucc x,?_,sep,h₀,h₁,he⟩
  intro i x
  refine ⟨rank i x,?_⟩
  have energy := nativeFourierTable.preserves_slice_energy D
    (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) z seed (id : M → M) pulse a i x
  exact (congrArg (fun s : ℝ ↦ (1/2 : ℝ)*s) energy).trans
    ((true_pair_energy (seed.normalColumn x)).trans (seed.energy x))

/-- For a fixed elected integer and raw field both neighborhoods are
uniform over the material manifold. The terminal debit uses the actual
harmonic donor weight and every pulse takes values in the elected interval. -/
theorem NativeExactHeldWindow.terminal_fields (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
    (hfRef : ContMDiff Iₘ 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hinj : ∀ x, Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (Cdrop : ℕ) (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ)
    (sw : Fin 2 → M → ℝ) (v : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K O : RetainedSite n (D.beforePulse+1) → Set M) (η : ℝ)
    (hsf : ∀ i, ContMDiff Iₘ 𝓘(ℝ,ℝ) ∞ (sf i))
    (sites : InstalledRewrittenSites (I := Iₘ) pos D.name (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) v ρ sf θ sw K O d ds η)
    (cand : NativeFourierCandidate (n := n) (M := M) (I := 𝓘(ℝ,CriticalEmbedding.E n))
      (pos := pos) (Nmin := Nmin) (code := code) D Cdrop f₀ t b g ρ sf θ sw d ds lo hi C z m)
    (win : NativeExactHeldWindow D (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) z m ρ sf θ d ds b g lo hi δ C code) :
    let G := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
    ∃ r e κ : ℝ, 0<r ∧ 0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
      NativeOptionalFramesOn D G z sf ds b m ρ θ d g lo hi δ C code ε κ ∧
      ∀ a∈Metric.closedBall (0 : NormalCoefficientParameters n) r,
        TerminalFieldsAt D G z m ρ sf θ d ds lo hi δ C code seed a ε := by
  intro G
  obtain ⟨hn,_⟩ := cand.2.2.2.2.2
  obtain ⟨r,hr,rank⟩ := seed.rank_neighborhood hfRef hinj
  obtain ⟨e,κ,he,hκ,frames⟩ := NativeExactHeldWindow.optional_frames D G z sf ds b m ρ θ d g lo hi δ C code hn
    (fun i => (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i)) hsf
    sites.layout.selector_smooth sites.layout.donor_smooth win
  refine ⟨r,e,κ,hr,he,hκ,fun ε hε => ⟨frames ε hε,?_⟩⟩
  intro a ha
  exact terminalFieldsAt_of_same_candidate D z m ρ sf θ d ds b g lo hi δ C code seed Cdrop f₀ t sw v K O η
    sites cand a (rank a ha) ε

#print axioms TerminalFieldsAt
#print axioms terminalFieldsAt_of_same_candidate
#print axioms NativeExactHeldWindow.terminal_fields

end CriticalEmbedding.Coefficients.FlagStarRows
