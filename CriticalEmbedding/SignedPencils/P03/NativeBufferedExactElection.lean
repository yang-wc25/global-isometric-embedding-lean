import CriticalEmbedding.SignedPencils.P03.NativePrescribedSphereSpray
import CriticalEmbedding.SignedPencils.P03.NativeExactRotationAtlas

/-!
# Exact signed measurements on the prescribed-energy slow buffers

Each buffer uses the coefficient field selected there on the original held
kernel. The real-coordinate rotation parameter is common to the finite
family of these fields. At a physical material mark the chosen buffer is
retained when comparing the measured Fourier table with a registered stack.
-/

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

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
open scoped BigOperators Classical ContDiff Topology TensorProduct InnerProductSpace AtlasParameterInstances

open CriticalEmbedding.Stress SignedPencilScratch

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

open Function

open Filter

section Buffered

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _

private local instance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
    [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Marks" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" x:arg => normalSpace (I := 𝓘(ℝ,CriticalEmbedding.E n)) f x
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore 𝓘(ℝ,CriticalEmbedding.E n) M)
local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)

private local instance (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

private local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
    {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
    (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (b : Basis (Fin n) ℝ (CriticalEmbedding.E n))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
    (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)

local notation "Atlas" => NativeCompactMarkAtlas «D».atlas n lo hi
local notation "Paid" => PaidMark n M lo hi
local notation "Held" => NativeStress.nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε
local notation:max "Rows" T:arg i:arg => nativeAtlasHeld «D» raw z b m ρ θ d ds δ C code lo hi ε T i
local notation "Sols" => terminalSolvedScalars «D» raw z m ρ θ ds ε

local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Lift" => (Fin (n/20) → ℝ)
local notation "Frame" => (Fin (2*n-1) → ℝ)
local notation "Holds" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε

local notation "Rad" => nativeRadiusCompression seed «D» raw z m ρ sf θ d ds lo hi ε δ C code

local notation "Jcost" => 13603*(Nat.sqrt n+1)
local notation "Erase" => (31*n+9)/10
local notation "AmbField" => nativePrescribedAmbient seed

/-- The original global-family formula is normal for every raw value, using
the chosen native coefficient array on this buffer even off its compact core. -/
theorem nativeBufferedSprayNormal (R χ : OldLine n → (M × ℝ) → ℝ) (a q : Par) (y : (M × ℝ)) (j : OldLine n)
    (v : FourEnergy) :
    referenceNormalSprayGlobalFamily (I := 𝓘(ℝ,CriticalEmbedding.E n)) f Prod.fst R χ (AmbField R a) q y j v∈Nrm y.1 := by
  let A := AmbField R a
  have h := referenceNormalSphereSpray_normal (I := 𝓘(ℝ,CriticalEmbedding.E n)) f Prod.fst (R j) (χ j) (A j)
    (q j) 1 y (nativePrescribedAmbient_normal seed R a y j) v
  change (referenceNormalSphereSpray (I := 𝓘(ℝ,CriticalEmbedding.E n)) f Prod.fst (R j) (χ j) (A j) (q j) 1 y).toContinuousLinearMap v∈Nrm y.1
  rw [LinearMap.coe_toContinuousLinearMap']
  exact h

/-- Actual first Fourier reading in the physical weak frame. Both parameters
are retained: one chose this buffered seed and one rotates all the fields. -/
def nativeBufferedExactRead (R χ : OldLine n → (M × ℝ) → ℝ) (a : Par) (c : M)
    (frame : ((x : M) → Eu (n-1) ≃ₗᵢ[ℝ] Nrm x)) (q : (RealChartSpace (finrank ℝ Par))) (y : Marks) : OldLine n → Eu (n-1) :=
  nativeFrameFourierRead z f R χ (AmbField R a) (nativeBufferedSprayNormal seed R χ a)
    c frame 0 (0,q,y)

/-- Undoing the physical weak coordinates recovers the original vector
at this raw value, including the original angular representative. -/
theorem nativeBufferedExactRead_vector (R χ : OldLine n → (M × ℝ) → ℝ) (a : Par) (c : M)
    (frame : ((x : M) → Eu (n-1) ≃ₗᵢ[ℝ] Nrm x)) (q : (RealChartSpace (finrank ℝ Par))) (v : Marks) (j : OldLine n) :
    let y := nativeOpenSlowPoint (I := 𝓘(ℝ,CriticalEmbedding.E n)) c v
    ((frame y.1 (nativeBufferedExactRead seed z R χ a c frame q v j)) : ReferenceAmbient n)=
      referenceNormalSprayGlobalFamily (I := 𝓘(ℝ,CriticalEmbedding.E n)) f Prod.fst R χ (AmbField R a)
        (originalSprayRawDecode (OldLine n) (2*n-1) q) y j (nativeFiniteAccelerationRows z v j 0) := by
  intro y
  let u := nativeFiniteAccelerationRows z v j 0
  let b' := originalSprayRawDecode (OldLine n) (2*n-1) q
  let value : Nrm y.1 := ⟨referenceNormalSprayGlobalFamily (I := 𝓘(ℝ,CriticalEmbedding.E n)) f Prod.fst R χ
    (AmbField R a) b' y j u,nativeBufferedSprayNormal seed R χ a b' y j u⟩
  exact congrArg Subtype.val ((frame y.1).apply_symm_apply value)

/-- When two charts cover the same actual mark of the same buffered field,
their physical-frame coordinates give the same ambient vector. -/
theorem nativeBufferedExactRead_overlap (R χ : OldLine n → (M × ℝ) → ℝ) (a : Par) (q : (RealChartSpace (finrank ℝ Par)))
    (T : Atlas) (i i' : T.ids) (v v' : Marks) (hv : v∈T.K i) (hv' : v'∈T.K i')
    (same : T.decode i v=T.decode i' v') (frame frame' : ((x : M) → Eu (n-1) ≃ₗᵢ[ℝ] Nrm x)) (j : OldLine n) :
    ((frame (nativeOpenSlowPoint (I := 𝓘(ℝ,CriticalEmbedding.E n)) (T.center i:M) v).1
      (nativeBufferedExactRead seed z R χ a (T.center i:M) frame q v j)) : ReferenceAmbient n)=
    ((frame' (nativeOpenSlowPoint (I := 𝓘(ℝ,CriticalEmbedding.E n)) (T.center i':M) v').1
      (nativeBufferedExactRead seed z R χ a (T.center i':M) frame' q v' j)) : ReferenceAmbient n) := by
  rw [nativeBufferedExactRead_vector seed z R χ a (T.center i:M) frame q v j,
    nativeBufferedExactRead_vector seed z R χ a (T.center i':M) frame' q v' j]
  have slow : nativeOpenSlowPoint (I := 𝓘(ℝ,CriticalEmbedding.E n)) (T.center i:M) v =
      nativeOpenSlowPoint (I := 𝓘(ℝ,CriticalEmbedding.E n)) (T.center i':M) v' := by
    rw [nativeOpenSlowPoint_on_core «D» T i v hv,nativeOpenSlowPoint_on_core «D» T i' v' hv']
    unfold nativeFiniteSlowPoint
    rw [same]
  have readings := (native_finite_acceleration_overlap «D» z T i i' v v' hv hv' same j).2
  rw [slow,readings]

variable {Reg Lab Donor Copy S F : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {q₁ m₁ s₁ v₁ d₁ p₁ : ℕ}

local notation:max "Accepted" eps:arg T:arg i:arg => nativeExactRegisteredAt (Reg := Reg) (Lab := Lab)
  (Donor := Donor) (Copy := Copy) (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁)
  (v₁ := v₁) (d₁ := d₁) (p₁ := p₁) «D» raw z b m ρ θ d ds δ C code lo hi eps sf T i
local notation "Read" => nativeBufferedExactRead seed z

variable (R χ : OldLine n → (M × ℝ) → ℝ)

/-- The endpoint of the exact-column election at a prescribed-energy core.
The reference-field rank, normalization, and surjectivity on this precise
kernel follow from the buffered sphere theorem. -/
theorem ae_native_buffered_exact_core (a : Par) (T : Atlas) (i : T.ids) (K : Set Marks)
    (hK : IsCompact K) (hKT : K⊆T.K i)
    (paid : nativePrescribedSphereOnCore seed «D» raw z m ρ sf θ d ds lo hi ε δ C code R χ T i K a)
    (H : NativeHeldNormalAtlas (V := Eu (n-1)) «D» raw z b m ρ θ d ds δ C code lo hi ε f T)
    (primal : Basis (Fin n) ℝ (Eu n))
    (term : ∀ y (hy : y∈T.K i), nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i y hy primal)
    (frame : ((x : M) → Eu (n-1) ≃ₗᵢ[ℝ] Nrm x)) (hsFrame : ∀ k,ContMDiffOn 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞
      (fun x => (frame x (EuclideanSpace.basisFun _ ℝ k)).val) (nativePhysicalFrameWindow (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (H.anchor i)))
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hr : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j)) (hR : ∀ j y,0<R j y)
    (hRs : ∀ j,ContMDiff (𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (R j)) (hχs : ∀ j,ContMDiff (𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (χ j))
    (plateau : ∀ y∈K, ∀ k,χ k (nativeFiniteSlowPoint «D» T i y)=1)
    (hn : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw) :
    ∃ r > (0 : ℝ), ∀ᵐ q : (RealChartSpace (finrank ℝ Par)), q∈Metric.closedBall (0 : (RealChartSpace (finrank ℝ Par))) r → ∀ y∈K,
      Accepted ε T i primal (Read R χ a (T.center i:M) frame q y) y := by
  have ht : measuredSignedGroupThreshold 27206 (by norm_num)≤n := (le_max_right _ _).trans hn
  have hbig : 6400*(2048+1)≤n := (le_max_left _ _).trans hn
  have hangle : 1≤n/20 := by omega
  have same (y : Marks) (hy : y∈K) :
      nativeOpenSlowPoint (I := 𝓘(ℝ,CriticalEmbedding.E n)) (T.center i:M) y=nativeFiniteSlowPoint «D» T i y :=
    nativeOpenSlowPoint_on_core «D» T i y (hKT hy)
  obtain ⟨r,hr',hall⟩ := ae_native_exact_columns «D» raw z b m ρ θ d ds δ C code lo hi ε sf hr
    f R χ (AmbField R a) (nativePrescribedAmbient_normal seed R a) (nativeBufferedSprayNormal seed R χ a)
    27206 (by norm_num) ht (funded_direction_fee_bound pos) hangle rfl sw choices K₀ O₀ dw sites
    T i K hK hKT H primal term hf hiRef hR hRs hχs (nativePrescribedAmbient_smooth seed hf hiRef R hRs a)
    (nativePrescribedAmbient_energy seed R a) frame hsFrame plateau
    (fun y hy =>
      Eq.mp (congrArg (fun pt : M × ℝ => ∀ j, 3 ≤ finrank ℝ (((AmbField R a j pt).codRestrict
        (Nrm pt.1) (nativePrescribedAmbient_normal seed R a pt j)).toLinearMap.range)) (same y hy))
        (paid.2.1 y hy))
    (fun y hy =>
      Eq.mp (congrArg (fun pt : M × ℝ =>
        let p := T.decode i y
        let B := Held p
        let coeff := fun j => ((AmbField R a j pt).codRestrict
          (Nrm pt.1) (nativePrescribedAmbient_normal seed R a pt j)).toLinearMap
        Surjective ((NativeStress.originalFourierResidual «D» raw z sf ds p.1 coeff p.2.1).domRestrict B.ker))
        (same y hy))
        (paid.1 y hy))
  refine ⟨r,hr',?_⟩
  filter_upwards [hall] with q good
  intro hq y hy
  let G := Read R χ a (T.center i:M) frame q y
  have hm := good hq y hy
  refine ⟨hm,?_⟩
  intro A equiv hprimal hheld columns
  cases hprimal
  exact native_exact_registered_groups_at «D» raw z b m ρ θ d ds δ C code lo hi ε sf T i
    y (hKT hy) A equiv G (term y (hKT hy)) hheld (H.full_kernel i y (hKT hy)).2.2 columns hm

/-- For a chosen finite slow cover, the same later raw rotation parameter
is generic for every buffer and every mark chart. Each first reading
continues to use the coefficient array which passed on its own closure. -/
theorem ae_native_buffered_exact_atlas (t : Finset (M × Icc lo hi)) (U : t → Set (M × Icc lo hi)) (a : t → Par)
    (cov : (univ : Set (M × Icc lo hi))⊆⋃ j,U j) (T : Atlas)
    (pay : ∀ i j,nativePrescribedSphereOnCore seed «D» raw z m ρ sf θ d ds lo hi ε δ C code R χ T i
      (nativeBufferedMarkCore T i (U j)) (a j))
    (H : NativeHeldNormalAtlas (V := Eu (n-1)) «D» raw z b m ρ θ d ds δ C code lo hi ε f T)
    (primal : T.ids → Basis (Fin n) ℝ (Eu n))
    (term : ∀ i y (hy : y∈T.K i),nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i y hy (primal i))
    (frame : T.ids → ((x : M) → Eu (n-1) ≃ₗᵢ[ℝ] Nrm x)) (hsFrame : ∀ i k,ContMDiffOn 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞
      (fun x => (frame i x (EuclideanSpace.basisFun _ ℝ k)).val) (nativePhysicalFrameWindow (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (H.anchor i)))
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hr : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j)) (hR : ∀ j y,0<R j y)
    (hRs : ∀ j,ContMDiff (𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (R j)) (hχs : ∀ j,ContMDiff (𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (χ j))
    (plateau : ∀ x (s : Icc lo hi) k,χ k (x,s.val)=1)
    (hn : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw) :
    let G := fun j i q y => Read R χ (a j) (T.center i:M) (frame i) q y
    ∃ r > (0 : ℝ), ∀ᵐ q : (RealChartSpace (finrank ℝ Par)), q∈Metric.closedBall (0 : (RealChartSpace (finrank ℝ Par))) r →
      (∀ i j y,y∈nativeBufferedMarkCore T i (U j) → Accepted ε T i (primal i) (G j i q y) y) ∧
      ∀ p : Paid,∃ (i : T.ids) (j : t) (y : Marks),
        y∈nativeBufferedMarkCore T i (U j) ∧ T.decode i y=p ∧ Accepted ε T i (primal i) (G j i q y) y := by
  classical
  intro G
  let good (l : T.ids × t) (_ : ℝ) (q : (RealChartSpace (finrank ℝ Par))) :=
    ∀ y∈nativeBufferedMarkCore T l.1 (U l.2),Accepted ε T l.1 (primal l.1) (G l.2 l.1 q y) y
  have each (l : T.ids × t) : ∃ r > (0 : ℝ), ∃ s > (0 : ℝ), ∀ b' : ℝ,0<b' → b'<s →
      ∀ᵐ q : (RealChartSpace (finrank ℝ Par)), q∈Metric.closedBall (0 : (RealChartSpace (finrank ℝ Par))) r → good l b' q := by
    obtain ⟨r,hr',he⟩ := ae_native_buffered_exact_core (Reg := Reg) (Lab := Lab) (Donor := Donor)
      (Copy := Copy) (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁) (d₁ := d₁) (p₁ := p₁)
      seed «D» raw z m ρ sf θ d ds b lo hi ε δ C code R χ (a l.2) T l.1 (nativeBufferedMarkCore T l.1 (U l.2))
      (nativeBufferedMarkCore_compact T l.1 (U l.2)) inter_subset_left (pay l.1 l.2) H (primal l.1)
      (term l.1) (frame l.1) (hsFrame l.1) hf hiRef hr hR hRs hχs
      (fun y _ k => plateau (T.decode l.1 y).1 (T.decode l.1 y).2.2 k) hn sw choices K₀ O₀ dw sites
    exact ⟨r,hr',1,zero_lt_one,fun _ _ _ => he⟩
  obtain ⟨r,hr',common⟩ := finite_registered_raw_full_measure good each
  refine ⟨r,hr',?_⟩
  filter_upwards [common (r/2) (half_pos hr') (half_lt_self hr')] with q valid
  intro hq
  have all := valid hq
  refine ⟨fun i j => all (i,j),?_⟩
  intro p
  obtain ⟨i,j,y,hy,hp,_⟩ := nativeBufferedMarkCore_paid_cover T U cov p
  exact ⟨i,j,y,hy,hp,all (i,j) y hy⟩

/-- The registered conclusion on this finite list includes every
independent marked representative. The paid-material clause keeps the
identity of the buffer alongside the physical decoding. -/
def nativeBufferedRegisteredAtRaw (R χ : OldLine n → (M × ℝ) → ℝ)
    (t : Finset (M × Icc lo hi)) (U : t → Set (M × Icc lo hi)) (a : t → Par) (T : Atlas)
    (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (frame : T.ids → ((x : M) → Eu (n-1) ≃ₗᵢ[ℝ] Nrm x)) (q : (RealChartSpace (finrank ℝ Par))) : Prop :=
  let G := fun j i y => Read R χ (a j) (T.center i:M) (frame i) q y
  (∀ i j y,y∈nativeBufferedMarkCore T i (U j) → Accepted ε T i (primal i) (G j i y) y) ∧
    ∀ p : Paid,∃ (i : T.ids) (j : t) (y : Marks),
      y∈nativeBufferedMarkCore T i (U j) ∧ T.decode i y=p ∧ Accepted ε T i (primal i) (G j i y) y

local notation:max "RawGood" eps:arg => nativeBufferedRegisteredAtRaw (Reg := Reg) (Lab := Lab) (Donor := Donor)
  (Copy := Copy) (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁) (d₁ := d₁) (p₁ := p₁)
  seed «D» raw z m ρ sf θ d ds b lo hi eps δ C code

/-- A positive-measure portion of the common raw ball can be imposed
after the buffers, fields, frames, and all original marked tests have
been fixed. The decoded rotation is identical in each chart. -/
theorem choose_native_buffered_exact_parameter
    (R χ : OldLine n → (M × ℝ) → ℝ) (t : Finset (M × Icc lo hi)) (U : t → Set (M × Icc lo hi)) (a : t → Par)
    (T : Atlas) (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (frame : T.ids → ((x : M) → Eu (n-1) ≃ₗᵢ[ℝ] Nrm x))
    (r : ℝ) (he : ∀ᵐ q : (RealChartSpace (finrank ℝ Par)), q∈Metric.closedBall (0 : (RealChartSpace (finrank ℝ Par))) r → RawGood ε R χ t U a T primal frame q)
    (P : Set (RealChartSpace (finrank ℝ Par))) (hP : 0<volume P) (hsub : P⊆Metric.closedBall (0 : (RealChartSpace (finrank ℝ Par))) r)
    (prior : Par → Prop) (hprior : ∀ᵐ q : (RealChartSpace (finrank ℝ Par)), prior (originalSprayRawDecode (OldLine n) (2*n-1) q)) :
    ∃ q∈P, prior (originalSprayRawDecode (OldLine n) (2*n-1) q) ∧ RawGood ε R χ t U a T primal frame q := by
  obtain ⟨q,hq,hpre,ok⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hP.ne'
    (ae_restrict_of_ae (hprior.and he))
  exact ⟨q,hq,hpre,ok (hsub hq)⟩

/-- From a common selected raw value, restrict to a material phase and
keep the selected array, its compact core, and the exact character angles.
The input scale can be arbitrary, including pulse endpoints and angular cuts. -/
theorem native_buffered_exact_material_phase
    (t : Finset (M × Icc lo hi)) (U : t → Set (M × Icc lo hi)) (a : t → Par) (T : Atlas)
    (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (frame : T.ids → ((x : M) → Eu (n-1) ≃ₗᵢ[ℝ] Nrm x))
    (q : (RealChartSpace (finrank ℝ Par))) (hq : RawGood ε R χ t U a T primal frame q)
    (x : M) (scale : ℝ) (pulse : Icc lo hi) :
    let θ' := physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) scale x
    ∃ (i : T.ids) (j : t) (v : Marks), v∈nativeBufferedMarkCore T i (U j) ∧
      T.decode i v=(x,θ',pulse) ∧
      (∀ k,nativeFiniteMarkedAngle z v k=((installedOptionalScalar «D» raw z k x / scale : ℝ) : Real.Angle)) ∧
      Accepted ε T i (primal i) (Read R χ (a j) (T.center i:M) (frame i) q v) v := by
  intro θ'
  obtain ⟨i,j,v,hv,decode,ok⟩ := hq.2 (x,θ',pulse)
  refine ⟨i,j,v,hv,decode,?_,ok⟩
  intro k
  have hp : (T.decode i v).2.1=physicalTorusPhase (masterSlowMap (fundedTorusAxis n) raw) scale (T.decode i v).1 := by
    rw [decode]
  have char := native_finite_acceleration_material_angle «D» z raw T i v hv.1 scale hp k
  simpa only [decode] using char

/-- With the native normal atlas and the pre-existing compact buffered
family in hand, all exact tests for arbitrary compatible physical
weak-coordinate frames hold on one raw ball. -/
theorem native_exact_after_sphere_buffers
    (bound : ℝ) (t : Finset (M × Icc lo hi)) (U : t → Set (M × Icc lo hi)) (a : t → Par) (cov : (univ : Set (M × Icc lo hi))⊆⋃ j,U j)
    (pay : ∀ (T : Atlas) (i : T.ids) j,
      nativePrescribedSphereOnCore seed «D» raw z m ρ sf θ d ds lo hi ε δ C code R χ T i (nativeBufferedMarkCore T i (U j)) (a j))
    (small : ∀ j, ‖a j‖<bound)
    (T : Atlas) (H : NativeHeldNormalAtlas (V := Eu (n-1)) «D» raw z b m ρ θ d ds δ C code lo hi ε f T)
    (term : ∀ (i : T.ids) (y : Marks) (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n)),
      nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i y hy primal)
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hr : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j)) (hR : ∀ j y,0<R j y)
    (hRs : ∀ j,ContMDiff (𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (R j)) (hχs : ∀ j,ContMDiff (𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (χ j))
    (plateau : ∀ x (s : Icc lo hi) k,χ k (x,s.val)=1)
    (hn : exactNativeGroupThreshold≤n)
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw) :
    (∀ j, ‖a j‖<bound) ∧ ∀ (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (frame : T.ids → ((x : M) → Eu (n-1) ≃ₗᵢ[ℝ] Nrm x)),
      (∀ i k,ContMDiffOn 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞
        (fun x => (frame i x (EuclideanSpace.basisFun _ ℝ k)).val) (nativePhysicalFrameWindow (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (H.anchor i))) →
      ∃ r > (0 : ℝ), (∀ᵐ q : (RealChartSpace (finrank ℝ Par)), q∈Metric.closedBall (0 : (RealChartSpace (finrank ℝ Par))) r → RawGood ε R χ t U a T primal frame q) ∧
        ∀ u > (0 : ℝ), ∃ q∈Metric.ball (0 : (RealChartSpace (finrank ℝ Par))) (min u r), RawGood ε R χ t U a T primal frame q := by
  refine ⟨small,?_⟩
  intro primal frame haxes
  obtain ⟨r,hr',he⟩ := ae_native_buffered_exact_atlas (Reg := Reg) (Lab := Lab) (Donor := Donor)
    (Copy := Copy) (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁) (d₁ := d₁) (p₁ := p₁)
    seed «D» raw z m ρ sf θ d ds b lo hi ε δ C code R χ t U a cov T (pay T) H primal
    (fun i y hy => term i y hy (primal i)) frame haxes hf hiRef hr hR hRs hχs plateau hn sw choices K₀ O₀ dw sites
  refine ⟨r,hr',he,?_⟩
  intro u hu
  obtain ⟨q,hq,_,good⟩ := choose_registered_raw_from_full_measure
    (originalSprayRawDecode (OldLine n) (2*n-1)) (RawGood ε R χ t U a T primal frame) hr'
    he u hu (fun _ => True) (Filter.Eventually.of_forall (fun _ => trivial))
  exact ⟨q,hq,good⟩

private theorem native_buffered_exact_atlas_window
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : exactNativeGroupThreshold≤n) (hr : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (paid : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ e κ : ℝ, 0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
      nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b g (lo := lo) (hi := hi) δ C code ε κ ∧
      ∃ (T : Atlas) (_ : NativeHeldNormalAtlas (V := Eu (n-1)) «D» raw z b m ρ θ d ds δ C code lo hi ε f T),
        ∀ (i : T.ids) (y : Marks) (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n)),
          nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i y hy primal := by
  have large : 6400*(2048+1)≤n := (le_max_left _ _).trans hn
  have dimension : finrank ℝ (CriticalEmbedding.E n)=n := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  have hV : finrank ℝ (Eu (n-1))=(2*n-1)-finrank ℝ (CriticalEmbedding.E n) := by
    rw [finrank_euclideanSpace_fin,dimension]
    omega
  obtain ⟨e₀,κ,he₀,hκ,terms⟩ := native_every_finite_terminal_atlas «D» raw z m ρ sf θ sw d ds
    b g δ C code large hr choices K₀ O₀ dw sites paid
  have exactHeld := nativeExact_of_basic_window «D» raw z m ρ sf θ d ds b g δ C code paid
  obtain ⟨e₁,he₁,atlas⟩ := native_window_finite_held_normal_atlas «D» raw z b m ρ θ d ds δ C code lo hi f
    sf g hr sites.layout.donor_smooth exactHeld hf hiRef hV
  refine ⟨min e₀ e₁,κ,lt_min he₀ he₁,hκ,?_⟩
  intro ε heps
  obtain ⟨floor,term⟩ := terms ε ⟨heps.1,heps.2.trans (min_le_left _ _)⟩
  obtain ⟨T,⟨H⟩⟩ := atlas ε ⟨heps.1,heps.2.trans (min_le_right _ _)⟩
  exact ⟨floor,T,H,term T⟩

/-- On the common terminal and held-atlas interval, apply the exact rotation election
to the buffers for a fixed reference seed. Each chosen buffer array retains its
terminal fields at the given coupling and inside the original normal ball. -/
theorem native_fixed_seed_buffered_exact_election
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : exactNativeGroupThreshold≤n) (hr : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (paid : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) (ord : lo≤hi) :
    ∃ e κ : ℝ, 0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
      nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b g (lo := lo) (hi := hi) δ C code ε κ ∧
      ∃ (T : Atlas) (H : NativeHeldNormalAtlas (V := Eu (n-1)) «D» raw z b m ρ θ d ds δ C code lo hi ε f T),
      (∀ (i : T.ids) (y : Marks) (hy : y∈T.K i) (primal : Basis (Fin n) ℝ (Eu n)),
        nativeFiniteTerminalInputsAt «D» raw z m ρ sf θ d ds b δ C code ε T i y hy primal) ∧
      ∀ r κnative : ℝ, 0<r →
        ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,Fin («D».beforePulse+1) → ℝ) ∞ (terminalSolvedScalars «D» raw z m ρ θ ds ε) →
        NativeOptionalFramesOn «D» raw z sf ds b m ρ θ d g lo hi δ C code ε κnative →
        (∀ a∈Metric.closedBall (0 : Par) r, TerminalFieldsAt «D» raw z m ρ sf θ d ds lo hi δ C code seed a ε) →
        ∀ (O : Set (M × ℝ)) (R₀ : OldLine n → (M × ℝ) → ℝ), IsOpen O → Set.univ ×ˢ Icc lo hi ⊆ O →
          (∀ j,ContMDiffOn (𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (R₀ j) O) → (∀ x s,s∈Icc lo hi → ∀ j,0<R₀ j (x,s)) →
          ∃ R : OldLine n → (M × ℝ) → ℝ, (∀ j,ContMDiff (𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (R j)) ∧ (∀ j y,0<R j y) ∧
            (∀ x s,s∈Icc lo hi → ∀ᶠ y in 𝓝 (x,s), ∀ j,R j y=R₀ j y) ∧
            ∀ bound > (0 : ℝ), ∃ (t : Finset (M × Icc lo hi)) (U : t → Set (M × Icc lo hi)) (a : t → Par),
              (univ : Set (M × Icc lo hi))⊆⋃ j,U j ∧
              (∀ j, IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ ‖a j‖<bound ∧
                a j∈Metric.closedBall (0 : Par) r ∧ TerminalFieldsAt «D» raw z m ρ sf θ d ds lo hi δ C code seed (a j) ε) ∧
              (∀ i,(⋃ j,nativeBufferedMarkCore T i (U j))=T.K i) ∧
              (∀ i j,nativePrescribedSphereOnCore seed «D» raw z m ρ sf θ d ds lo hi ε δ C code R (fun _ _ => 1)
                T i (nativeBufferedMarkCore T i (U j)) (a j)) ∧
              ∀ (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (frame : T.ids → ((x : M) → Eu (n-1) ≃ₗᵢ[ℝ] Nrm x)),
                (∀ i k,ContMDiffOn 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞
                  (fun x => (frame i x (EuclideanSpace.basisFun _ ℝ k)).val)
                  (nativePhysicalFrameWindow (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (H.anchor i))) →
                ∃ s > (0 : ℝ), (∀ᵐ q : (RealChartSpace (finrank ℝ Par)),q∈Metric.closedBall (0 : (RealChartSpace (finrank ℝ Par))) s → RawGood ε R (fun _ _ => 1) t U a T primal frame q) ∧
                  ∀ u > (0 : ℝ), ∃ q∈Metric.ball (0 : (RealChartSpace (finrank ℝ Par))) (min u s), RawGood ε R (fun _ _ => 1) t U a T primal frame q := by
  classical
  obtain ⟨e,κ,he,hκ,atlases⟩ := native_buffered_exact_atlas_window «D» raw z m ρ sf θ d ds b g lo hi δ C code
    hf hiRef hn hr sw choices K₀ O₀ dw sites paid
  refine ⟨e,κ,he,hκ,?_⟩
  intro ε hε
  obtain ⟨floor,T,H,term⟩ := atlases ε hε
  refine ⟨floor,T,H,term,?_⟩
  intro r κnative hrad solve frames fields O R₀ hO sub smooth positive
  have large : 6400*(2048+1)≤n := (le_max_left _ _).trans hn
  obtain ⟨R,hRs,hRp,germ,elect⟩ := native_sphere_families_of_prescribed_radii_smooth_at
    seed «D» raw z m ρ sf θ d ds b g lo hi ε δ C code hf hiRef (by omega) hr ord r κnative hrad
    solve frames fields O R₀ hO sub smooth positive
  refine ⟨R,hRs,hRp,germ,?_⟩
  intro bound hb
  obtain ⟨t,U,a,cov,buf,live⟩ := elect bound hb
  refine ⟨t,U,a,cov,buf,fun i => (live T i).1,fun i j => ((live T i).2 j).2,?_⟩
  exact (native_exact_after_sphere_buffers (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy)
    (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁) (d₁ := d₁) (p₁ := p₁)
    seed «D» raw z m ρ sf θ d ds b lo hi ε δ C code R (fun _ _ => 1) bound t U a cov
    (fun T i j => ((live T i).2 j).2) (fun j => (buf j).2.2.1) T H term hf hiRef hr
    hRp hRs (fun _ => contMDiff_const (c := (1 : ℝ))) (fun _ _ _ => rfl) hn sw choices K₀ O₀ dw sites).2

/-- The original paid window fixes the coupling threshold, score floor and
held-normal atlas. Locally supplied positive smooth radii then determine
the buffered smooth seed fields. All exact registered signed conclusions on
their closures are elected using one additional parameter of arbitrarily
small norm, retaining the actual material-pulse cover. -/
theorem native_basic_window_buffered_exact_election
    (hf : ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (hiRef : ∀ x,Injective (mfderiv 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (hn : exactNativeGroupThreshold≤n) (hr : ∀ j,ContMDiff 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ℝ) ∞ (raw j))
    (sw : Fin 2 → M → ℝ) (choices : AllCoordinates n pos (RemainingRegister n) (MasterRegister n))
    (K₀ O₀ : RetainedSite n («D».beforePulse+1) → Set M) (dw : ℝ)
    (sites : InstalledRewrittenSites (I := 𝓘(ℝ,CriticalEmbedding.E n)) pos «D».name raw choices ρ sf θ sw K₀ O₀ d ds dw)
    (paid : NativeBasicRankWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f, ∃ e κ : ℝ, 0<e ∧ 0<κ ∧ ∀ ε∈Ioc 0 e,
      nativeTerminalScoreFloor «D» raw z m ρ sf θ d ds b g (lo := lo) (hi := hi) δ C code ε κ ∧
      ∃ (T : Atlas) (H : NativeHeldNormalAtlas (V := Eu (n-1)) «D» raw z b m ρ θ d ds δ C code lo hi ε f T),
      ∀ (O : Set (M × ℝ)) (R₀ : OldLine n → (M × ℝ) → ℝ), IsOpen O → Set.univ ×ˢ Icc lo hi ⊆ O →
        (∀ j,ContMDiffOn (𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (R₀ j) O) → (∀ x s, s∈Icc lo hi → ∀ j,0<R₀ j (x,s)) →
        ∃ R : OldLine n → (M × ℝ) → ℝ, (∀ j,ContMDiff (𝓘(ℝ,CriticalEmbedding.E n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (R j)) ∧ (∀ j y,0<R j y) ∧
          (∀ x s,s∈Icc lo hi → ∀ᶠ y in 𝓝 (x,s), ∀ j,R j y=R₀ j y) ∧
          ∀ bound > (0 : ℝ), ∃ (t : Finset (M × Icc lo hi)) (U : t → Set (M × Icc lo hi)) (a : t → Par),
            (univ : Set (M × Icc lo hi))⊆⋃ j,U j ∧ (∀ j,IsOpen (U j) ∧ IsCompact (closure (U j)) ∧ ‖a j‖<bound) ∧
            (∀ i,(⋃ j,nativeBufferedMarkCore T i (U j))=T.K i) ∧
            (∀ i j,nativePrescribedSphereOnCore seed «D» raw z m ρ sf θ d ds lo hi ε δ C code R (fun _ _ => 1)
              T i (nativeBufferedMarkCore T i (U j)) (a j)) ∧
            ∀ (primal : T.ids → Basis (Fin n) ℝ (Eu n)) (frame : T.ids → ((x : M) → Eu (n-1) ≃ₗᵢ[ℝ] Nrm x)),
              (∀ i k,ContMDiffOn 𝓘(ℝ,CriticalEmbedding.E n) 𝓘(ℝ,ReferenceAmbient n) ∞
                (fun x => (frame i x (EuclideanSpace.basisFun _ ℝ k)).val)
                (nativePhysicalFrameWindow (I := 𝓘(ℝ,CriticalEmbedding.E n)) f (H.anchor i))) →
              ∃ r > (0 : ℝ), (∀ᵐ q : (RealChartSpace (finrank ℝ Par)), q∈Metric.closedBall (0 : (RealChartSpace (finrank ℝ Par))) r →
                nativeBufferedRegisteredAtRaw (Reg := Reg) (Lab := Lab) (Donor := Donor)
                  (Copy := Copy) (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁)
                  (d₁ := d₁) (p₁ := p₁) seed «D» raw z m ρ sf θ d ds b lo hi ε δ C code R (fun _ _ => 1)
                  t U a T primal frame q) ∧
                ∀ u > (0 : ℝ), ∃ q∈Metric.ball (0 : (RealChartSpace (finrank ℝ Par))) (min u r),
                  nativeBufferedRegisteredAtRaw (Reg := Reg) (Lab := Lab) (Donor := Donor)
                    (Copy := Copy) (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁)
                    (d₁ := d₁) (p₁ := p₁) seed «D» raw z m ρ sf θ d ds b lo hi ε δ C code R (fun _ _ => 1)
                    t U a T primal frame q := by
  classical
  have large : 6400*(2048+1)≤n := (le_max_left _ _).trans hn
  obtain ⟨e₀,κ,he₀,hκ,atlases⟩ := native_buffered_exact_atlas_window «D» raw z m ρ sf θ d ds b g lo hi δ C code
    hf hiRef hn hr sw choices K₀ O₀ dw sites paid
  obtain ⟨seed,e₂,he₂,fields⟩ := native_basic_window_sphere_families «D» raw z m ρ sf θ d ds b g lo hi δ C code
    hf hiRef (by omega) hr sites.layout.flag_selector_smooth sites.layout.selector_smooth sites.layout.donor_smooth paid
  let e := min e₀ e₂
  have he : 0<e := lt_min he₀ he₂
  refine ⟨seed,e,κ,he,hκ,?_⟩
  intro ε heps
  have h₀ : ε∈Ioc 0 e₀ := ⟨heps.1,heps.2.trans (min_le_left _ _)⟩
  have h₂ : ε∈Ioc 0 e₂ := ⟨heps.1,heps.2.trans (min_le_right _ _)⟩
  obtain ⟨floor,T,H,hterm⟩ := atlases ε h₀
  refine ⟨floor,T,H,?_⟩
  intro O R₀ hO sub smooth positive
  obtain ⟨R',hRs,hRp,germ,elect⟩ := fields ε h₂ O R₀ hO sub smooth positive
  refine ⟨R',hRs,hRp,germ,?_⟩
  intro bound hb
  obtain ⟨t,U,a,cov,buf,live⟩ := elect bound hb
  refine ⟨t,U,a,cov,buf,fun i => (live T i).1,fun i j => ((live T i).2 j).2,?_⟩
  exact (native_exact_after_sphere_buffers (Reg := Reg) (Lab := Lab) (Donor := Donor) (Copy := Copy)
    (S := S) (F := F) (q₁ := q₁) (m₁ := m₁) (s₁ := s₁) (v₁ := v₁) (d₁ := d₁) (p₁ := p₁)
    seed «D» raw z m ρ sf θ d ds b lo hi ε δ C code R' (fun _ _ => 1) bound t U a cov
    (fun T i j => ((live T i).2 j).2) (fun j => (buf j).2.2) T H hterm hf hiRef hr
    hRp hRs (fun _ => contMDiff_const (c := (1 : ℝ))) (fun _ _ _ => rfl) hn sw choices K₀ O₀ dw sites).2

end Buffered

end CriticalEmbedding.SignedPencils.P03
