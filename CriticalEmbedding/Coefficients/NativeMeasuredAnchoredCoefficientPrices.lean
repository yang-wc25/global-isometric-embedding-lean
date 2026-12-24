import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredMomentJets
import CriticalEmbedding.Coefficients.NativeMeasuredAnchoredWindowData

/-! Frozen angular and joint coefficient prices for a template window. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2 * Real.pi))
  infer_instance

open CategoryTheory MeasureTheory NativeStress
open scoped Manifold MeasureTheory
open _root_.CriticalEmbedding.Endpoint _root_.CriticalEmbedding.Endpoint.InvoicePrimitives CriticalEmbedding.Reference Incidence.ActualCopies
  Installation.TerminalMetricBudget Installation.FiniteInstallationFamily
open Convergence Convergence.Smoothing Correction.Phase1 Installation.TerminalMetricBudget.InstalledPacket
  Installation.NativeAccelerationJets Installation.DonorGramJets Installation.FiniteStageMetricBudget GlobalEmbedding.Offline
open SignedPencils.P04 Installation.TerminalShapeBudget
open NewBatch01 NewBatch06 NewBatch09 Installation.PolarGap Correction.IntegerCarriers

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] NewBatch05.realAngleChartedSpace rewrittenPlaneFintype rewrittenFlagFintype
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

section HessianSpaces
variable (d : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

private local instance firstRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance firstRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowGroup : NormedAddCommGroup (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance
private local instance secondRowSpace : NormedSpace ℝ (CriticalEmbedding.E d →L[ℝ] CriticalEmbedding.E d →L[ℝ] V) := inferInstance

end HessianSpaces
attribute [local instance 2400] firstRowGroup firstRowSpace secondRowGroup secondRowSpace

private theorem clm_norm_sub_le_of_dist_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x y : E →L[ℝ] F} {a : ℝ} (hxy : _root_.Dist.dist x y ≤ a) :
    ‖x - y‖ ≤ a := by
  have hd : _root_.Dist.dist x y = ‖x - y‖ := dist_eq_norm x y
  exact hd.symm ▸ hxy

private theorem native_compact_smooth_germs {X Y:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f:X→Y) {Ω K:Set X} (opened:IsOpen Ω) (smooth:ContDiffOn ℝ ∞ f Ω)
    (compact:IsCompact K) (inside:K⊆Ω) :
    ∃ g:X→Y,ContDiff ℝ ∞ g ∧ ∀ x∈K,g=ᶠ[𝓝 x] f := by
  obtain ⟨cut,off,hOn,_⟩:=exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ,X) (n:=(⊤ : ℕ∞)) opened.isClosed_compl compact.isClosed
      (Set.disjoint_left.mpr (fun _ hx hk=>hx (inside hk)))
  let g:=fun x=>cut x • f x
  have sc:ContDiff ℝ ∞ (fun x:X=>cut x):=contMDiff_iff_contDiff.mp cut.contMDiff
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun x=>?_),?_⟩
  · by_cases hx:x∈Ω
    · exact sc.contDiffAt.smul (smooth.contDiffAt (opened.mem_nhds hx))
    · have zero:∀ᶠ z in 𝓝 x,cut z=0:=off.filter_mono (nhds_le_nhdsSet hx)
      apply (contDiffAt_const (c:=(0:Y))).congr_of_eventuallyEq
      filter_upwards [zero] with z hz
      simp [g,hz]
  · intro x hx
    have one:∀ᶠ z in 𝓝 x,cut z=1:=hOn.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [one] with z hz
    simp [g,hz]

private theorem native_linear_pullback_jet_bound {X Y V:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (L:X→L[ℝ]Y) (f:Y→V)
    (reg:ContDiff ℝ ∞ f) (x:X) (order:ℕ) :
    ‖iteratedFDeriv ℝ order (f ∘ L) x‖≤‖iteratedFDeriv ℝ order f (L x)‖*‖L‖^order := by
  rw [L.iteratedFDeriv_comp_right reg x (by simp : (order : ℕ∞ω) ≤ (∞ : ℕ∞ω))]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ order f (L x)).norm_compContinuousLinearMap_le (fun _:Fin order=>L)

private theorem native_shifted_pullback_jet {X Y V:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L:X→L[ℝ]Y) (contract:‖L‖≤1) (b:Y) (f:Y→V) {U:Set Y}
    (opened:IsOpen U) (smooth:ContDiffOn ℝ ∞ f U) (x:X) (member:b+L x∈U) (k:ℕ) :
    ‖iteratedFDeriv ℝ k (fun u=>f (b+L u)) x‖≤‖iteratedFDeriv ℝ k f (b+L x)‖ := by
  obtain ⟨g,reg,germs⟩:=native_compact_smooth_germs f opened smooth
    (isCompact_singleton (x:=b+L x)) (singleton_subset_iff.mpr member)
  have eqn:=germs (b+L x) (mem_singleton _)
  have lift : (fun u => g (b + L u)) =ᶠ[𝓝 x] (fun u => f (b + L u)) :=
    eqn.comp_tendsto (continuous_const.add L.continuous).continuousAt
  rw [←(lift.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds,←(eqn.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds]
  apply (native_linear_pullback_jet_bound L (fun t=>g (b+t))
    (reg.comp (contDiff_const.add contDiff_id)) x k).trans
  rw [iteratedFDeriv_comp_add_left]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (ContinuousLinearMap.opNorm_nonneg L) contract)

private theorem native_prod_zero_pullback_jet {X Y H V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : X ≃ₗᵢ[ℝ] Y) (h : H) (f : Y × H → V) {U : Set (Y × H)}
    (opened : IsOpen U) (smooth : ContDiffOn ℝ ∞ f U) (x : X) (member : (e x, h) ∈ U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun u => f (e u, h)) x‖ ≤ ‖iteratedFDeriv ℝ k f (e x, h)‖ := by
  let op : X →L[ℝ] Y × H := e.toContinuousLinearEquiv.toContinuousLinearMap.prod (0 : X →L[ℝ] H)
  have contract : ‖op‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun t => by
    change max ‖e t‖ ‖(0 : H)‖ ≤ 1 * ‖t‖
    rw [norm_zero, one_mul, LinearIsometryEquiv.norm_map]
    exact max_le le_rfl (norm_nonneg t))
  have eqFun : (fun u => f (e u, h)) = (fun u => f ((0, h) + op u)) := by
    funext u
    simp [op]
  have eqPt : (e x, h) = (0, h) + op x := by simp [op]
  rw [eqFun, eqPt]
  exact native_shifted_pullback_jet op contract (0, h) f opened smooth x (eqPt ▸ member) k

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ, CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0 < n}

private local instance oldNorm (x : M) :
    NormedAddCommGroup (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldSpace (x : M) :
    NormedSpace ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))
private local instance oldFinite (x : M) :
    FiniteDimensional ℝ (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x) :=
  inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare (CriticalEmbedding.E n)))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ, CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse + 1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse + 1) * colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ, CriticalEmbedding.E n) : M → Type _))

variable (g₀ : Reference.Draft.Metric n M) (h₇ : 7 ≤ n)
  (height : M → CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) (s : ℝ) (dist : M → M → ℝ) (cb db : ℝ)
  (lim : M → ReferenceAmbient n) (χ : RetainedSite n («D».beforePulse + 1) → M → ℝ)
  (weight : Fin 4 → M → ℝ) (weak : Fin 4 → M → ReferenceAmbient n)
  (fields : ReferencePulseFields (f := f) weight weak)

variable (hh : ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, CriticalEmbedding.E ((n - 2) * (n - 1) / 2)) ∞ height)
  (ratios : Fin «D».beforePulse → ℝ) (rp rt strength A price η μ : ℝ)
  (B : M × ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f)
    (materialPulseInterval 4).2.1.le (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ)) B)
  (q : Fin (Module.finrank ℝ (Fin (4 * n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (u : M → ReferenceAmbient n)

variable {b «D» raw z m ρ sf θ d ds ε δ C code seed g g₀ h₇ height s dist cb db lim χ weight weak fields}
variable {hh ratios rp rt strength A price η μ B spray q u}
variable (place : OriginalGraphAt g₀ g h₇ height s dist cb db lim f
  ((electedInnerDebit «D» raw z m ρ sf θ d ds ε δ C code χ weight weak fields (fun _ _ => 1) ratios rp rt strength).family (n := n) A)
  A price η u)

variable (width : Fin «D».beforePulse → Installation.FiniteInstallationFamily.Scale)
  (pulseWidth : Installation.FiniteInstallationFamily.Scale)
variable (doors : ∀ j ≤ «D».beforePulse, ProjectionDoor (n := n)
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) j).F
  (realize (n := n) (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight)
    (actualGraphColumns (innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight) f u (inventoryHeight «D» height) s
      place.immersive place.door weak (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x))
    (referenceGraph u (inventoryHeight «D» height) s) width
    (fun i : Fin «D».beforePulse => A * ratios i) pulseWidth (A * rp) (j + 1)).F)

variable (rawSmooth : ∀ i, ContMDiff 𝓘(ℝ, CriticalEmbedding.E n) 𝓘(ℝ, ℝ) ∞ (raw i))
  (core : RetainedSite n («D».beforePulse + 1) → Set M)
  (copies : ClosedCopyPrograms «D».name core d ds)
  (terminalWidth : Installation.FiniteInstallationFamily.Scale)

variable {«ι» : Type*} [Fintype «ι»] (atlas : BufferedScalarAtlas «ι» n M)
variable {atlas}
variable (U : PrefixChartCollars atlas «D».beforePulse)
variable (J : ℕ) (charge fund cap τ : ℝ)

private local instance normalComplete (x : M) : CompleteSpace (normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f x) :=
  FiniteDimensional.complete ℝ _

variable {qFrame : ℕ} (names : Fin qFrame ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin ((2 * n - 1) - n)))
  (rooms : FundedPolarChartCover atlas U (referencePolarPatch f))
  (seeds : OriginalPolarSeeds «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇
    place.smooth hh place.immersive place.door rooms names)
variable {names}
variable {Str : Type*} [NormedAddCommGroup Str] [NormedSpace ℝ Str] [FiniteDimensional ℝ Str]
  (material : Str ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
variable (blocks : PhysicalTransferBlocks atlas)

local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ, Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Nrm" => normalSpace (I := IM) f
local notation "orderₚ" => (materialPulseInterval 4).2.1.le
local notation "radius₁" => (fun (_ : OldLine n) (_ : M × ℝ) => (1 : ℝ))
local notation "Hdebit" e:arg ratios:arg p:arg t:arg cost:arg => electedInnerDebit «D» raw z m ρ sf θ d ds e δ C code
  χ weight weak fields (fun _ _ => 1) ratios p t cost
local notation "innerData" => innerPulseRecipe «D» raw z m ρ θ ds χ ε strength weight
local notation "member₄" => (fun (i : Fin 4) (x : M) _ => fields.2.2.2.1 i x)
local notation "physicalHeight" => inventoryHeight «D» height
local notation "αt" => (A * rt)
local notation "bCount" => «D».beforePulse
local notation "ψ" => originalPaidCopyWeight core copies
local notation "Target" => CriticalEmbedding.E (criticalDim n)
local notation "Local" => Window (Register n)
  (physicalTerminalLabels (Hdebit ε ratios rp rt strength)) (Fin bCount) (Fin 2) n (criticalDim n) (criticalDim n)
local notation "State" => PhysicalIterationState (n := n) (M := M)
local notation "pull" i:arg => ((atlas.chart i).symm : Model → M)
local notation "roomBase" a:arg => Metric.ball (atlas.chart (rooms.chart a) a) (rooms.radius a / 8)
local notation "actualFrame" a:arg i:arg w:arg => measuredPolarFrame «D» raw z m ρ θ ds χ ε strength weight weak fields u height s h₇ place.smooth hh place.immersive place.door rooms names seeds width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors a (pull i) (w).point
local notation "Fout" =>
  terminalInstalledMap
    (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
      (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x)))
    (Hdebit ε ratios rp rt strength)
    (fun x => fundedTerminalWeakReader ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x)))
    (fun i x => fundedTerminalNamedAxis ((inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x)) i)
    (nativeFundedMaterials (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw rawSmooth ε ψ
      (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
                place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      (fun x => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
        (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1
          width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors x))
      (fun i : Fin (bCount + 1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) i)
      (fundedHistoryStrength «D» χ strength (fun x =>
        (incomingPulseMark innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s)
          (realize (n := n) innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
          (realize_carries innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            doors bCount)
          pulseWidth x).val)))
    (historyMap (n := n) innerData
      (criticalHistoryColumns «D» h₇
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄))
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width
      (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) (bCount + 1))
    terminalWidth αt strength
local notation "funded" i:arg y:arg start:arg => jetWithNativeTangentLift
  (receiptCarriedWindow
    (terminalFourierChartData
      (SliceCoordinates.electedFourierTable «D» raw z m ρ sf θ d ds ε δ C code seed orderₚ radius₁ B spray (materialRawDecode q)
        (fun x : M => physicalPulseCoordinate (materialPulseInterval 4).2.1
          (incomingPulseMark innerData
            (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
            (referenceGraph u physicalHeight s)
            (realize (n := n) innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
            (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
              place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
            (realize_carries innerData
              (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
              (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
              (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
                place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
              doors bCount)
            pulseWidth x)))
      (pull i))
    (terminalDebitChartData (Hdebit ε ratios rp rt strength) (pull i))
    (fun y₀ => (inventoryGraphCoordinates «D» h₇).toLinearIsometry.comp
      (HistoryCoordinates.realizedTerminalSplit innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
        place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1
        width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) doors ((pull i) y₀)))
    id id
    (fun j => (fun k : Fin (bCount + 1) => Fin.lastCases (Recipe.pulsePhase innerData) (Recipe.phase innerData) k) j ∘ (pull i))
    (fun j => fundedHistoryStrength «D» χ strength (fun x =>
      (incomingPulseMark innerData
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s)
        (realize (n := n) innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1)
        (realize_carries innerData
          (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y₁ => (fields.2.1 k y₁).2) fields.2.2.2.2.1)
          doors bCount)
        pulseWidth x).val) j ∘ (pull i))
    (historyMap (n := n) innerData
      (criticalHistoryColumns «D» h₇
        (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄))
      (criticalGraphCoordinates n h₇ ∘ referenceGraph u height s) width
      (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) (bCount + 1) ∘ (pull i))
    (withRegisteredNativeInvoice (N := criticalDim n) «D» (Hdebit ε ratios rp rt strength) z m raw ε ψ
      (pull i) (alignNativeWindow ({start with t := τ, eOld := cap} : Local) y terminalWidth αt strength (U.patch i) (tsupport (atlas.cutoff i))) (fun _ => fund) (fun _ => pulseWidth)))


section OriginalFrozenTarget

variable {Fibre : Type*} [NormedAddCommGroup Fibre] [InnerProductSpace ℝ Fibre] [FiniteDimensional ℝ Fibre]
  (tensor : Fibre≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))



section OriginalReferenceSampling

open Module CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04 MeasureTheory.Measure
open scoped Matrix.Norms.Elementwise ENNReal

local notation "ObsOut" => CriticalEmbedding.E qFrame

local notation "angleMark" e:arg x:arg => centeredMaterialAngle (masterSlowMap (fundedTorusAxis n) raw) (e:ℝ) x
local notation "realPhase" x:arg => (pulseWidth:ℝ)⁻¹*(Recipe.pulsePhase innerData) x
local notation "terminalMark" c:arg e:arg x:arg => ((extChartAt IM c) x,angleMark e x,nominalPulseRepresentative (realPhase x))
local notation "actualAngularKernel" e:arg x:arg =>
  materialAmbientKernel «D» raw z m ρ sf θ d ds ε δ C code (f:=f) radius₁ B (materialRawDecode q)
    (x,physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) e x,
      incomingPulseMark innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
        (referenceGraph u physicalHeight s)
        (realize (n:=n) innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp) bCount)
        (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
          place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1)
        (realize_carries innerData (actualGraphColumns innerData f u physicalHeight s place.immersive place.door weak member₄)
          (referenceGraph u physicalHeight s) width (fun k : Fin «D».beforePulse => A * ratios k) pulseWidth (A * rp)
          (actualGraphColumns_valid innerData f u physicalHeight s place.smooth (inventoryHeight_smooth «D» hh)
            place.immersive place.door weak member₄ (fun k y => (fields.2.1 k y).2) fields.2.2.2.2.1) doors bCount) pulseWidth x)




section MeasuredNormalMean

open _root_.CriticalEmbedding.Endpoint


section FundedMeanColumns

open _root_.CriticalEmbedding.Endpoint GaussianPrimary GlobalEmbedding.Offline GlobalEmbedding.Upgrade Correction.Phase1
open scoped NNReal ENNReal

variable {Vg : Type} [NormedAddCommGroup Vg] [InnerProductSpace ℝ Vg] [FiniteDimensional ℝ Vg]
  (j₀ : Vg ≃ₗ[ℝ] SymmetricSquare (CriticalEmbedding.E n))
  (basis₀ : Basis (Fin n) ℝ (CriticalEmbedding.E n)) (met : Vg ≃L[ℝ] StrongDual ℝ Vg) (eb : Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (chart : «ι»→M) (i : «ι»)
variable (law : (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (support : (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q
    (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))
  {Fₙ : M → CriticalEmbedding.E (criticalDim n)} {eₙ : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {scaleₙ : ℝ}
  (N : NormalMeanChart Vg qFrame Fₙ eₙ scaleₙ)

variable (laws : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Measure (NativeMarkSource 96 k))
  (bodies : (i : «ι») → (nominalUnitChartCore (f := f) basis₀ «D» raw z m ρ sf θ d ds ε δ C code weight (fun _ _ => 1) B q (fun h x => (fields.2.1 h x).2) (chart i) j₀ g (originalCutoffBody atlas chart i)) → ∀ k,Set (NativeMarkSource 96 k))




section FirstAnchoredMenu

variable {j₀ basis₀ met eb chart i laws bodies N} {r:ℝ}
  {book:OriginalTerminalTemplates (names:=names) (atlas:=atlas) (g:=g) (spray:=spray)
    (fields:=fields) j₀ basis₀ chart met eb laws bodies r} {δ₁:ℝ} {δpos:0<δ₁} {δsmall:δ₁≤r}
  (anchors:book.Anchors δ₁ δpos δsmall)
  {y:CriticalEmbedding.E n} {x:M} (hx:x∈(extChartAt 𝓘(ℝ, CriticalEmbedding.E n) (chart i)).source)
  (stamp:HeldChartMark (CriticalEmbedding.E n) (n/20)) (kernel:Set (VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ, CriticalEmbedding.E n) M) x))
  (frames:(u:M)→CriticalEmbedding.E ((2*n-1)-n)≃ₗᵢ[ℝ]normalSpace (I := 𝓘(ℝ, CriticalEmbedding.E n)) f u)

local notation "unitOn" v₁:arg => stressMetricForm g x ((originalChartTensorEquiv j₀ hx).symm v₁)
  ((originalChartTensorEquiv j₀ hx).symm v₁)=1
local notation "validLabel" l₁:arg v₁:arg => anchors.Hit l₁ N y x hx stamp kernel frames v₁
local notation "earlyLabel" => anchors.Label i true
local notation "fixedMark" l₁:arg => (anchors.frozen l₁).haarMark (registry:=book) (N:=N)
local notation "fixedSheet" l₁:arg => (anchors.frozen l₁).haarSheet (registry:=book)
local notation "fixedArity" l₁:arg => (anchors.frozen l₁).haarArity (registry:=book)


theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.registered_raw_window
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut)} {upper rawCost margin:ℝ}
    (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost margin)
    (whole:W.domain=P.window) (common:menu.CommonPair anchors hx stamp kernel frames nominal) :
    menu.RegisteredRawWindow anchors hx stamp kernel frames := by
  intro j l frozen
  obtain ⟨observer,member,pair⟩:=common j
  refine ⟨observer,member,?_⟩
  intro live z hz
  have move:_root_.Dist.dist (frozen.mark,frozen.action) (live.mark,live.action)<δ₁:=
    ((anchors.family i true l.1).stem_near l.2 observer member).trans_le
      (by linarith only [δpos])
  have price:=W.row_near z (whole.symm ▸ hz)
  rw [←pair] at price
  exact (max_lt_iff.mpr ⟨move,price⟩).trans_le δsmall


open MeasureTheory Endpoint Convergence GlobalEmbedding.Offline in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.frozen_angular_jets
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut)}
    {upper rawCost margin:ℝ} (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost margin)
    (whole:W.domain=P.window) (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀v:Vg,v≠0→0<met v v) (metric:N.metric=fun _=>met)
    (J:ℕ) (price:ℝ) (paid:book.GaussianJets δ₁ upper J price) :
    P.FrozenAngularJets J price := by
  intro j c hc
  let a:=anchors.frozen (menu.index j).val
  let H:=frozen_mean_host N (a.mark,a.action) c
  let e:=menu.sourceAngle anchors hx stamp kernel frames j
  let key:=fun t:NativeMarkSource 96 (P.arity j)=>(e t,H)
  have atW:c∈W.domain:=whole.symm ▸ hc
  obtain ⟨U,opened,smooth,inside⟩:=menu.gaussian_smooth_window anchors hx stamp kernel frames
    nominal registered positive c (P.inDomain hc) (W.row_near c atW) j
  have actual:(P.original j).gaussianParameters c=(a.gaussianRaw book) ∘ key := by
    funext t
    have eqn:=read_corresponding_angle (menu.arity_eq j) (menu.gaussian_eq j c (congrFun metric c))
      (matchingAngularSpace_heq (menu.arity_eq j) t) (1:ℝ)
    simpa [key, e, H, a, OriginalTerminalTemplates.Anchors.HaarMenu.sourceAngle] using eqn
  have sk:ContDiff ℝ ∞ key:=e.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.prodMk contDiff_const
  refine ⟨key ⁻¹' U,opened.preimage sk.continuous,by rw [actual]; exact smooth.comp sk.contDiffOn (fun _ h=>h),?_⟩
  intro θ a₀ ha
  have fit:a₀∈Icc (0:ℝ) r:=⟨ha.1,ha.2.trans (menu.radius.le.trans menu.scale_le)⟩
  have mem:key (a₀ • θ.val)∈U:=by simpa [key,e] using inside a₀ fit θ.val θ.property
  refine ⟨mem,?_⟩
  intro k hk
  rw [actual]
  apply (native_prod_zero_pullback_jet e H (a.gaussianRaw book) opened smooth (a₀ • θ.val) mem k).trans
  rw [map_smul]
  exact menu.gaussian_jet_at anchors hx stamp kernel frames nominal registered upper J
    price paid c (W.row_near c atW).le (W.frame_bound c atW) j a₀ fit θ.val θ.property k hk

open MeasureTheory Endpoint Convergence GlobalEmbedding.Offline in
theorem OriginalTerminalTemplates.Anchors.HaarMenu.TemplateWindow.frozen_moment_responses
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y}
    {menu:anchors.HaarMenu hx stamp kernel frames P angularScale}
    {nominal:(Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut)}
    {upper rawCost margin:ℝ} (W:menu.TemplateWindow anchors hx stamp kernel frames nominal upper rawCost margin)
    (whole:W.domain=P.window) (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀v:Vg,v≠0→0<met v v) (metric:N.metric=fun _=>met)
    (source:∀ j:Fin P.count,nativeSamplingUnitBall (P.arity j)⊆bodies i (P.sheet j) (P.arity j))
    (degree m:ℕ) (price:ℝ) (paid:book.GaussianJets δ₁ upper (degree+1+m) price)
    (coord:ℝ) (one:1≤coord) (forward:‖(nativeMomentEuclidean P.arity).toContinuousLinearMap‖≤coord)
    (backward:‖(nativeMomentEuclidean P.arity).symm.toContinuousLinearMap‖≤coord) :
    P.FrozenMomentResponses degree m price coord := by
  intro j c hc d slots rule response reg Y fee hfee read
  let coefficient:=fun p:NativeMomentSpace P.arity×(ℝ×Model)=>repeatGroundCoefficient 1
    (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • p.1 j) p.2.1)
  have member:c∈W.domain:=whole.symm ▸ hc
  exact menu.fixed_moment_frozen_response anchors hx stamp kernel frames nominal registered
    positive metric j (source j) c (P.inDomain hc) (W.row_near c member) upper (W.frame_bound c member)
    degree slots m rule price paid coord one forward backward d coefficient (fun _=>Filter.EventuallyEq.rfl)
    0 response reg Y fee hfee read

/-- The complete Taylor coefficients of the polynomial chosen on the
compact-center collar have one joint angular, width and center price.
The source-to-sheet projection is a contraction for the physical product
menu. The width coordinate remains part of the derivative. -/
theorem OriginalTerminalTemplates.Anchors.HaarMenu.coefficient_joint_price
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ w:Vg,w≠0→0<met w w) (metric:N.metric=(fun _=>met))
    {Z:Set Model} (inside:Z⊆N.domain)
    (close:∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (upper:ℝ) (boundedFrame:∀ z∈Z,‖N.frame z‖≤upper)
    (v:{t:ℝ // 0<t}) (small:(v:ℝ)≤1) (J:ℕ) (R R₁ S price:ℝ) (hp:0≤price)
    (paid:book.GaussianJets δ₁ upper J price)
    (rows:WeightedJetBound J v Z N.row R) (jets:WeightedJetBound J v Z (fderiv ℝ N.row) R₁)
    (framesPaid:WeightedJetBound J v Z N.frame S)
    (j:Fin P.count) {Θ:Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (project:Θ→L[ℝ]NativeMarkSource 96 (P.arity j)) (contract:‖project‖≤1)
    (Kθ:Set Θ) (cap:ℝ) (hcap:0≤cap) (angleBound:∀ θ∈Kθ,‖θ‖≤cap)
    (projects:MapsTo project Kθ (bodies i (P.sheet j) (P.arity j)))
    {count:ℕ} (coefficient:Θ×(ℝ×Model)→PolynomialMark (Fin count) n (criticalDim n))
    (same:∀ θ∈Kθ,∀ z∈Z,∀ d:ℝ,coefficient =ᶠ[𝓝 (θ,(d,z))] fun p=>repeatGroundCoefficient count
      (P.sheetPolynomial j 1 (p.2.2,(P.original j).offset p.2.2+P.samplingRadius • project p.1) p.2.1))
    (l:Fin count) :
    WeightedJetBound J v {p:Θ×(ℝ×Model)|p.1∈Kθ ∧ p.2.2∈Z}
      (fun p=>let mark:=coefficient p
        (mark.frequency,(mark.damping,(mark.chirp,(mark.realCoeff l,mark.imagCoeff l)))))
      ((J.factorial:ℝ)*price*
        (1+((J:ℝ)+1)*max (r*max cap 1) (max (max anchors.stemBudget (max R R₁)) S))^J) := by
  let slot:anchors.Label i true:=(menu.index j).val
  let fixed:=anchors.frozen slot
  let stem:=(fixed.mark,fixed.action)
  obtain ⟨live,zmem,pair⟩:=registered j
  let addr:=anchors.matched slot live zmem
  let T:=book.template i true addr.room
  let cell:=T.cell addr.center
  let src:=T.source addr.center.val
  let key:=addr.haarSheet (registry:=book)
  let L:=bodies i key cell.d
  let μ:=laws i key cell.d
  let angle:Θ→L[ℝ]NativeMarkSource 96 cell.d:=
    (menu.sourceAngle anchors hx stamp kernel frames j).toContinuousLinearEquiv.toContinuousLinearMap.comp project
  let O:=(fun w:((HeldChartMark Model (n/20)×Vg)×(ObsOut→L[ℝ]ObsOut))×
    ((Vg→L[ℝ]ObsOut)×(Model→L[ℝ]Vg→L[ℝ]ObsOut))=>w.2.1) ⁻¹' {C | Surjective C} ∩
      Metric.ball ((addr.mark,addr.action),addr.nominalJetPair book) r
  obtain ⟨opened,og,regular,works,guard⟩:=addr.gaussian_guard_domain book
  have raw (z:Model) (hz:z∈Z):frozen_mean_jet N stem z∈O:=by
    have move:_root_.Dist.dist stem (addr.mark,addr.action)<δ₁:=
      ((anchors.family i true slot.1).stem_near slot.2 live zmem).trans_le (by linarith only [δpos])
    have fits:_root_.Dist.dist (N.row z,fderiv ℝ N.row z) (addr.nominalJetPair book)<δ₁:=by
      rw [show addr.nominalJetPair book=nominal from pair]
      exact close z hz
    exact ⟨N.onto z (inside hz),(max_lt_iff.mpr ⟨move,fits⟩).trans_le δsmall⟩
  have scaled:P.samplingRadius∈Icc 0 r:=⟨P.radius_pos.le,menu.radius.le.trans menu.scale_le⟩
  have jetsPaid:=jointPhysicalGaussianRaw_from_joint_jet j₀ met eb src cell positive L μ og regular O
    opened (fun w hw=>(works w hw).1) (fun w hw=>(works w hw).2) N stem angle r P.samplingRadius cap scaled
    hcap Kθ angleBound inside v small J hp rows jets framesPaid raw
    (fun θ hθ z hz=>guard _ (raw z hz) _ scaled _ (menu.sourceAngle_maps anchors hx stamp kernel frames j
      (projects hθ)))
    (fun θ hθ z hz=>menu.gaussian_jet_at anchors hx stamp kernel frames nominal registered upper J price paid
      z (close z hz).le (boundedFrame z hz) j P.samplingRadius scaled (project θ) (projects hθ))
  have angleLe:‖angle‖≤1:=by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro θ
    change ‖menu.sourceAngle anchors hx stamp kernel frames j (project θ)‖≤1*‖θ‖
    rw [LinearIsometryEquiv.norm_map]
    exact (project.le_opNorm θ).trans (mul_le_mul_of_nonneg_right contract (norm_nonneg _))
  have hr:0≤r:=δpos.le.trans δsmall
  have hangle:r*‖angle‖*max cap 1≤r*max cap 1:=by
    calc
      _ ≤ r*1*max cap 1:=by gcongr
      _ = _:=by rw [mul_one]
  have host:max (r*‖angle‖*max cap 1) (max (max ‖stem‖ (max R R₁)) S)≤
      max (r*max cap 1) (max (max anchors.stemBudget (max R R₁)) S):=
    max_le_max hangle (max_le_max (max_le_max (anchors.stem_le slot) le_rfl) le_rfl)
  have hostNonneg:0≤max (r*‖angle‖*max cap 1) (max (max ‖stem‖ (max R R₁)) S):=
    (mul_nonneg (mul_nonneg hr (ContinuousLinearMap.opNorm_nonneg _)) ((show (0:ℝ)≤1 from zero_le_one).trans (le_max_right _ _))).trans
      (le_max_left _ _)
  have enlarge:(J.factorial:ℝ)*price*(1+((J:ℝ)+1)*
        max (r*‖angle‖*max cap 1) (max (max ‖stem‖ (max R R₁)) S))^J≤
      (J.factorial:ℝ)*price*(1+((J:ℝ)+1)*
        max (r*max cap 1) (max (max anchors.stemBudget (max R R₁)) S))^J:=by
    gcongr
  refine ⟨jetsPaid.1.trans enlarge,?_⟩
  intro k hk p hp₀
  obtain ⟨θ,d,z⟩:=p
  have eqn:=menu.coefficient_gaussian_jet_eq anchors hx stamp kernel frames metric j
    project coefficient θ d z (same θ hp₀.1 z hp₀.2 d) l k
  rw [eqn]
  exact (jetsPaid.2 k hk (θ,(d,z)) hp₀).trans enlarge

theorem OriginalTerminalTemplates.Anchors.HaarMenu.common_coefficient_price
    {angularScale:ℝ} {P:MaterialHaarRoom (laws i) (bodies i) N y} (menu:anchors.HaarMenu hx stamp kernel frames P angularScale)
    (nominal:(Vg→L[ℝ]ObsOut) × (Model→L[ℝ]Vg→L[ℝ]ObsOut))
    (registered:menu.CommonPair anchors hx stamp kernel frames nominal)
    (positive:∀ w:Vg,w≠0→0<met w w) (metric:N.metric=(fun _=>met))
    {Z:Set Model} (inside:Z⊆N.domain)
    (close:∀ z∈Z,_root_.Dist.dist (N.row z,fderiv ℝ N.row z) nominal<δ₁)
    (upper:ℝ) (boundedFrame:∀ z∈Z,‖N.frame z‖≤upper)
    (v:{t:ℝ // 0<t}) (small:(v:ℝ)≤1) (J:ℕ) (R R₁ S price:ℝ) (hp:0≤price)
    (paid:book.GaussianJets δ₁ upper J price)
    (rows:WeightedJetBound J v Z N.row R) (jets:WeightedJetBound J v Z (fderiv ℝ N.row) R₁)
    (framesPaid:WeightedJetBound J v Z N.frame S)
    (cap:ℝ) (hcap:0≤cap) (angles:∀ l:anchors.Label i true,let a:=anchors.frozen l
      ∀ t∈bodies i (a.haarSheet (registry:=book)) (a.haarArity (registry:=book)),‖t‖≤cap) :
    P.JointCoefficientPrice J v Z ((J.factorial:ℝ)*price*
      (1+((J:ℝ)+1)*max (r*max cap 1) (max (max anchors.stemBudget (max R R₁)) S))^J) := by
  intro j count coefficient same l
  let project : NativeMomentSpace P.arity →L[ℝ] NativeMarkSource 96 (P.arity j) := ContinuousLinearMap.proj j
  have contraction : ‖project‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro θ
    change ‖θ j‖ ≤ 1 * ‖θ‖
    rw [one_mul]
    exact norm_le_pi_norm θ j
  exact menu.coefficient_joint_price anchors hx stamp kernel frames nominal registered positive metric
    inside close upper boundedFrame v small J R R₁ S price hp paid rows jets framesPaid j project
    contraction (Set.univ.pi (fun k => bodies i (P.sheet k) (P.arity k))) cap hcap
    (fun θ hθ => menu.product_body_bound anchors hx stamp kernel frames cap hcap
      angles θ (fun k => hθ k (Set.mem_univ k)))
    (fun θ hθ => hθ j (Set.mem_univ j)) coefficient same l

end FirstAnchoredMenu
end FundedMeanColumns
end MeasuredNormalMean
end OriginalReferenceSampling
end OriginalFrozenTarget

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
