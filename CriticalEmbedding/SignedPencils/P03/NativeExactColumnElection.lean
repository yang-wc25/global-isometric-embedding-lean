import CriticalEmbedding.SignedPencils.P03.OriginalExactColumnElection

/-! # The native Fourier-column election on the actual finite core -/

noncomputable section

set_option quotPrecheck false
namespace CriticalEmbedding.SignedPencils.P03

open Module Set Submodule Bundle Manifold MeasureTheory GlobalEmbedding.Paper GlobalEmbedding.Upgrade
open GlobalEmbedding.Paper.SymmetricSquareNorms CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Coefficients CriticalEmbedding.Coefficients.Continuation
open CriticalEmbedding.Coefficients.FlagStarRows CriticalEmbedding.Incidence
open CriticalEmbedding.Incidence.OldRows CriticalEmbedding.Incidence.OldClassification
open CriticalEmbedding.Incidence.FundedBaseline CriticalEmbedding.Incidence.MasterGroup
open CriticalEmbedding.Incidence.BaselineBlocks CriticalEmbedding.Incidence.FundedInventory
open CriticalEmbedding.Incidence.SharpBaseline CriticalEmbedding.Incidence.FundedGraph
open CriticalEmbedding.Incidence.PhysicalRegister CriticalEmbedding.Incidence.DetectorElection
open CriticalEmbedding.Coefficients.DenseFundedCharacters CriticalEmbedding.Coefficients.DenseRewrittenFunding
open CriticalEmbedding.Coefficients.RewrittenPrefix CriticalEmbedding.Coefficients.MaterialDirection
open CriticalEmbedding.Coefficients.FundedInertia
open CriticalEmbedding.Installation CriticalEmbedding.Installation.ElectedHarmonics
open CriticalEmbedding.Installation.MasterSeparationWindow
open SignedPencilScratch
open Filter CriticalEmbedding.NewBatch01 CriticalEmbedding.Stress CriticalEmbedding.SignedPencils.P04
open scoped BigOperators Classical ContDiff Topology TensorProduct AtlasParameterInstances MeasureTheory InnerProductSpace


section Actual

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {pos : 0<n}

local notation "Vold" => (stressBundleCore I M).Fiber
private local instance (x : M) : NormedAddCommGroup (Vold x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare E))
private local instance (x : M) : NormedSpace ℝ (Vold x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare E))
private local instance (x : M) : FiniteDimensional ℝ (Vold x) :=
  Module.Finite.equiv (stressFiberEquiv I M x).symm

private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private local instance (k : ℕ) : Fintype (RetainedPlanePoint k) := Fintype.ofFinite _
private local instance (k : ℕ) (hk : 0<k) : Fintype (RetainedFlag (RetainedPlanePoint k) (oldRetainedLines k hk)) :=
  Fintype.ofFinite _


variable («D» : NativeInventory I M n pos) {Nmin : Fin 2 → ℕ}
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)


variable (b : Basis (Fin n) ℝ E) (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

local notation "Marks" => HeldChartMark E (n/20)
local notation "Native" => StressCoordinateModel n
local notation "RawStress" => PencilStressCoordinates n
local notation "Slots" => EuclideanSpace ℝ (Fin (2*n-1))
local notation "HeldRows" => EuclideanSpace ℝ (Fin («D».beforePulse+1))

variable (lo hi ε : ℝ)
local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi


local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)
local notation "Cov" => StrongDual ℝ (Eu n)
local notation "Erase" => (31*n+9)/10
local notation:max "Rows" T:arg i:arg => nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code lo hi ε T i
local notation "Paid" => PaidMark n M lo hi

variable (sf : OldLine n → M → ℝ) (hr : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j))

variable {N L J : ℕ}
variable (f : M → Eu N) (R χ : OldLine n → M × ℝ → ℝ) (A : OldLine n → M × ℝ → (Eu 4 →L[ℝ] Eu N))
    (hnA : ∀ y j v, A j y v∈normalSpace (I := I) f y.1)
    (hΩ : ∀ q y j v, referenceNormalSprayGlobalFamily (I := I) f Prod.fst R χ A q y j v∈normalSpace (I := I) f y.1)

include hr in

/-- On any compact subcore of the chosen native atlas rotate the original
fixed-energy coefficients once. Every original angle is allowed. The
residual is the Fourier vector sum on the entire native held space,
measured in the exact moving physical weak frame. -/
theorem ae_native_exact_columns
    (τ : ℝ) (hτ : 0≤τ) (hn : measuredSignedGroupThreshold τ hτ≤n) (hJ : (J:ℝ)≤τ*Real.sqrt (n:ℝ))
    (hp : 1≤n/20) (hL : L=n-1)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := I) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (T : Atlas) (i : T.ids) (K : Set Marks) (hK : IsCompact K) (hKT : K⊆T.K i)
    (H : NativeHeldNormalAtlas (V := Eu L) «D» raw z b m ρ θ d ds δ C code lo hi ε f T)
    (primal : Basis (Fin n) ℝ (Eu n))
    (term : ∀ a (ha : a∈T.K i), nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i a ha primal)
    (hf : ContMDiff I 𝓘(ℝ,Eu N) ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ,Eu N) f x))
    (hR : ∀ i y, 0<R i y) (hRs : ∀ i, ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ) ∞ (R i))
    (hχ : ∀ i, ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ) ∞ (χ i)) (hA : ∀ i, ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,(Eu 4 →L[ℝ] Eu N)) ∞ (A i))
    (henergy : ∀ y i, (∑ k : Fin 4, ‖A i y (EuclideanSpace.single k 1)‖^2)=R i y^2)
    (frame : ∀ x : M, Eu L ≃ₗᵢ[ℝ] normalSpace (I := I) f x)
    (hframe : ∀ j, ContMDiffOn I 𝓘(ℝ,Eu N) ∞ (fun x => (frame x (EuclideanSpace.basisFun _ ℝ j)).val)
      (nativePhysicalFrameWindow (I := I) f (H.anchor i)))
    (plateau : ∀ a∈K, ∀ j, χ j (nativeFiniteSlowPoint «D» T i a)=1)
    (rank : ∀ a∈K, ∀ j, let y := nativeFiniteSlowPoint «D» T i a
      3≤finrank ℝ (((A j y).codRestrict (normalSpace (I := I) f y.1) (hnA y j)).toLinearMap.range))
    (seed : ∀ a∈K, let p := T.decode i a
      let B := NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε p
      let y := nativeFiniteSlowPoint «D» T i a
      let cols := fun j => ((A j y).codRestrict (normalSpace (I := I) f y.1) (hnA y j)).toLinearMap
      Function.Surjective ((NativeStress.originalFourierResidual «D» raw z sf ds p.1 cols p.2.1).domRestrict B.ker)) :
    let db := terminalCovectorBasis primal
    let β := fun a : Marks => nativeChartTerminalLabel «D» raw z b (T.center i:M) db a.1
    let mask := fun a : Marks => nativeChartTerminalMask «D» (T.center i:M) sf ds a.1
    let G := fun (q : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N)))) (a : Marks) => nativeFrameFourierRead z f R χ A hΩ (T.center i:M) frame 0 (0,q,a)
    ∃ r > (0 : ℝ), ∀ᵐ q : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N))), q∈Metric.closedBall (0 : RealChartSpace (finrank ℝ (OldLine n → (Eu 4 →L[ℝ] Eu N)))) r → ∀ a∈K,
      let B := Rows T i a
      measuredSignedPatchConclusion (measuredHeldForms db B)
        (measuredHeldResidual db B ((exactColumnResidual db (β a) (mask a) (G q a)).toLinearMap.domRestrict B.ker))
        (β a) (mask a) n J (n/20) Erase (n/20) := by
  classical
  intro db β mask G
  let c : M := T.center i
  let slow := nativeOpenSlowPoint (I := I) (n := n) c
  let coord := fun a : Marks => (frame (slow a).1).symm.toContinuousLinearEquiv
  let F := fun y j => ((A j y).codRestrict (normalSpace (I := I) f y.1) (hnA y j)).toLinearMap
  have same (a : Marks) (ha : a∈K) : slow a=nativeFiniteSlowPoint «D» T i a :=
    nativeOpenSlowPoint_on_core «D» T i a (hKT ha)
  have hKU : K⊆T.U i := hKT.trans (T.K_subset_U i)
  have sm : ContinuousOn slow K :=
    (nativeOpenSlowPoint_smooth c).continuousOn.mono (hKU.trans (H.contained i))
  have fee (a : Marks) (ha : a∈K) : Erase+n/20≤(Finset.univ.filter fun j => mask a j≠0).card+1 := by
    obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := term a (hKT ha)
    exact h
  have er (a : Marks) (ha : a∈K) (D₀ : Finset (OldLine n)) (hcard : D₀.card=Erase)
      (_ : ∀ j∈D₀, mask a j≠0) :
      span ℝ (heldCubicSquare (measuredHeldForms db (Rows T i a)) (span ℝ (range (β a)))
        (measuredTerminalLabel (β a)) (mask a) '' (D₀ : Set _))=⊤ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := term a (hKT ha)
    rw [nativeAtlasHeld_on_core «D» raw z b m ρ θ d ds δ C code lo hi ε T i a (hKT ha)]
    exact h D₀ hcard
  have hβ (j : OldLine n) : ContDiffOn ℝ ∞ (fun a => β a j) (T.U i) :=
    (nativeChartTerminalLabel_smooth «D» raw z b c hr db j).comp contDiff_fst.contDiffOn (fun _ ha => H.contained i ha)
  have hm (j : OldLine n) : ContDiffOn ℝ ∞ (fun a => mask a j) (T.U i) :=
    nativeMovingTerminalMask_smooth_installed «D» raw c choices ρ sf θ sw K₀ O₀ d ds dw sites
      (fun a : Marks => a.1) (T.U i) contDiff_fst.contDiffOn (fun _ ha => H.contained i ha) j
  have hdim : finrank ℝ E=n := by simpa using finrank_eq_card_basis b
  have hZ : finrank ℝ Slots=n+(n-1) := by rw [finrank_euclideanSpace_fin]; omega
  have hY : finrank ℝ (Eu L)=n-1 := (finrank_euclideanSpace_fin (n := L)).trans hL
  have hseed (a : Marks) (ha : a∈K) := native_original_compression_seed «D» raw z b m ρ θ d ds δ C code
    lo hi ε sf hr T i primal slow F a (hKT ha) (by have hs' := same a ha; revert hs'; generalize slow a = q; rintro rfl; exact seed a ha)
  have hr₀ := native_finite_acceleration_chart «D» z T i
  apply ae_original_spray_exact_columns_of_range (IY := (I.prod 𝓘(ℝ,ℝ))) τ hτ hn hJ K hK f Prod.fst R χ A hf hinj
    contMDiff_fst hR hRs hχ hA hnA henergy slow (nativeFiniteAccelerationRows z) (nativeFiniteMarkedAngle z)
    (fun _ => fourHarmonicAccelerationColumn) (fun a ha => hr₀.1 a (hKT ha)) sm
    (fun j k => (hr₀.2.1 j k).mono hKT) (fun a ha => hr₀.2.2.1 a (hKT ha))
    (fun a ha j => by rw [same a ha]; exact plateau a ha j)
    (fun a ha j => by have hs' := same a ha; revert hs'; generalize slow a = q; rintro rfl; exact rank a ha j)
    coord db (Rows T i) (H.frame i) (fun a ha => (H.full_kernel i a (hKT ha)).1)
    β mask hp fee er hZ hY
    (native_material_mark_dimension (n := n) hdim).le le_rfl (T.U i) (T.openU i) hKU
    (H.frame_smooth i) hβ hm hseed hΩ
  intro k
  have h := nativeFrameFourierRead_smooth z f R χ A hΩ c frame k (T.U i) (H.contained i)
    (nativePhysicalFrameWindow (I := I) f (H.anchor i)) (H.foot_polar i) hframe hf hinj hR hRs hχ hA
  exact h.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffOn (fun _ hw => ⟨mem_univ _,hw⟩)

end Actual
end CriticalEmbedding.SignedPencils.P03

#print axioms CriticalEmbedding.SignedPencils.P03.ae_native_exact_columns
