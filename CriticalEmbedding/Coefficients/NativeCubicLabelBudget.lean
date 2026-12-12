import CriticalEmbedding.Coefficients.NativeMovingCubicFrame
import CriticalEmbedding.Coefficients.NativeKernelJetWindows

/-! # The active integer labels of the original moving cubic incidence

The paid list and its covectors are taken at one material mark. The
count of zero masks is inherited from the installed selectors. The
separate rank bound for the common register is inherited from the
actual basic map of the same original integer table. -/

noncomputable section
set_option quotPrecheck false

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
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private theorem cubicActiveOutside {J X : Type*} [Fintype J] [AddCommGroup X] [Module ℝ X]
    {p e : ℕ} (u : J → X) (mask : J → ℝ)
    (full : ∀ L : Finset J, L.card = p → Submodule.span ℝ (u '' (L : Set J)) = ⊤)
    (budget : e + p ≤ (Finset.univ.filter (fun i => mask i ≠ 0)).card + 1)
    (S : Submodule ℝ X) (proper : S ≠ ⊤) :
    e ≤ (Finset.univ.filter (fun i => mask i ≠ 0 ∧ u i ∉ S)).card := by
  let live := Finset.univ.filter (fun i => mask i ≠ 0)
  let dead := live.filter (fun i => u i ∈ S)
  have few : dead.card < p := by
    by_contra! too
    obtain ⟨L,hL,hcount⟩ := Finset.exists_subset_card_eq too
    apply proper
    apply top_unique
    rw [← full L hcount]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact (Finset.mem_filter.mp (hL hi)).2
  have cut := Finset.card_filter_add_card_filter_not (s := live) (fun i => u i ∈ S)
  change dead.card + (live.filter (fun i => u i ∉ S)).card = live.card at cut
  change e + p ≤ live.card + 1 at budget
  have count : e ≤ (live.filter (fun i => u i ∉ S)).card := by omega
  simpa only [live,Finset.filter_filter] using count

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n}
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => Torus (n/20)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe «D».atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld «D» raw z m ρ θ d ds δ C code ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation "Endp" ε' => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


open CategoryTheory
open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "UnitSlow" => M × Pulse
local notation "UnitMark" => UnitSlow × Angles
local notation "UnitModel" => ModelWithCorners.prod IM (𝓡∂ 1)
local notation "HeldIndex" => Fin ((n-2)*(n-1)/2)
local notation "Label" => Fin (4*n)
local notation "axis" => fundedTorusAxis n
local notation "recv" => fundedReceiver «D».name
local notation "Sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Detector" => restoredMasterCode z «D».name recv (rowCode code)

attribute [local instance] NewBatch05.realAngleChartedSpace
private local instance sprayTorusChart (p : ℕ) : ChartedSpace (Fin p → EuclideanSpace ℝ (Fin 1)) (Torus p) :=
  freeFiniteProductChartedSpace (fun _ : Fin p => EuclideanSpace ℝ (Fin 1)) (fun _ : Fin p => Real.Angle)

local notation "MarkModel" => ModelWithCorners.prod UnitModel 𝓘(ℝ,Fin (n/20) → EuclideanSpace ℝ (Fin 1))
local notation "IS" => ModelWithCorners.prod IM 𝓘(ℝ,ℝ)
local notation "Held" => sprayHeld «D» raw z m ρ θ d ds ε δ C code
local notation "Row" => sprayRow «D» raw z sf ds
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => sprayLabel n
local notation "wk" => SmallEndpoint.weak «D» raw z m ρ sf θ d ds ε δ C code f

local notation "SF" => SymmetricSquare Model
local notation "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "StressModel" => EuclideanSpace ℝ (Fin (Module.finrank ℝ SF))
local notation "Primitives" => (Fin (Nat.choose (n+1) 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation "Pressed" ord:arg v:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (Hold (sprayMark ord v)))


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε

/-- If a selector suppresses no more factors than the counting mask,
every zero of the realized mask is included in the old changed set.
The comparison permits a donor unrelated to the old labels. -/
private theorem realized_zeros_le {J I₀ : Type*} [Fintype I₀] [Fintype J]
    (e : J ≃ I₀) (count actual : I₀ → ℝ) (compare : ∀ i,count i ≤ actual i) (d : ℕ)
    (cap : (Finset.univ.filter (fun i => count i≠1)).card≤d) :
    (Finset.univ.filter (fun j => actual (e j)=0)).card≤d := by
  let Z := Finset.univ.filter (fun j => actual (e j)=0)
  have sub : Z.map e.toEmbedding⊆Finset.univ.filter (fun i => count i≠1) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    have zero : actual (e j)=0 := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    have h := compare (e j)
    rw [zero] at h
    exact ne_of_lt (lt_of_le_of_lt h zero_lt_one)
  calc
    Z.card = (Z.map e.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ _ := (Finset.card_le_card sub).trans cap

/-- The zero masks among the four-n terminal labels at any material
point have the absolute retained-mask budget. The active labels satisfy
the sum of the erasure size and the common-register size. -/
theorem installed_cubic_label_budget (tail : 6400*(2048+1)≤n)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (x : M) :
    let mask := fun j : Label => installedOptionalMask «D» sf ds (ℓ j) x
    let zeros := (Finset.univ.filter fun j => mask j=0).card
    zeros≤retainedOldMaskLoss n ∧ zeros^2≤2048*n ∧
      (31*n+9)/10+n/20 ≤ (Finset.univ.filter (fun j => mask j≠0)).card+1 := by
  intro mask zeros
  let ren := «D».name.trans expandName
  let fallback : OldLine n := .inl ⟨0,by omega⟩
  let tag (s : Site) := boundedOldTag fallback (ren (upperSiteLabel s))
  let major := fun i => oldOptionalMask (retainedPointStar pos) tag sf ds i x
  let actual := fun i => installedOptionalMask «D» sf ds i x
  have compare (i : OldLine n) : major i≤actual i :=
    oldOptionalMask_le_actual (retainedPointStar pos) fallback ren upperSiteLabel sf ds
      installed.layout.flag_selector_range installed.layout.selector_range i x
  have hzero : zeros≤retainedOldMaskLoss n :=
    realized_zeros_le ℓ major actual compare (retainedOldMaskLoss n) (installed.layout.changed x)
  have square := (Nat.pow_le_pow_left hzero 2).trans (retainedOldMaskLoss_squared pos)
  have sum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Label)) (fun j => mask j=0)
  have budget := retainedOldMask_listBudget tail
  simp only [Finset.card_univ,Fintype.card_fin] at sum
  change zeros + (Finset.univ.filter (fun j => mask j≠0)).card=4*n at sum
  exact ⟨hzero,square,by omega⟩

private theorem span_internal {X J : Type*} [AddCommGroup X] [Module ℝ X]
    (U : Submodule ℝ X) (r : J → X) (belongs : ∀ i,r i∈U) (S : Set J)
    (spans : Submodule.span ℝ (r '' S)=U) :
    Submodule.span ℝ ((fun i => (⟨r i,belongs i⟩ : U)) '' S)=⊤ := by
  let u (i : J) : U := ⟨r i,belongs i⟩
  let A := Submodule.span ℝ (u '' S)
  have image : U.subtype '' (u '' S)=r '' S := by rw [Set.image_image]; rfl
  have full : A.map U.subtype=U := by rw [A,Submodule.map_span,image,spans]
  apply top_unique
  intro w _
  have hw : (w : X)∈A.map U.subtype := by rw [full]; exact w.property
  obtain ⟨a,ha,eq⟩ := hw
  have h : a=w := Subtype.ext eq
  exact h ▸ ha

section Patch

variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)}
  {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) →
    (M × Icc (0:ℝ) 1) × Torus (n/20)}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))

/-- Chart and label dimensions on the actual held kernel and on the
actual normal space. The coordinate graph has the expected size at
the genuine compression center. -/
theorem MaterialKernelPatch.cubic_dimensions {κ : ℝ} (geom : Runtime κ)
    (p : ChartSpace×Velocities P) (hp : p.1∈P.support)
    (imm : Injective (mfderiv IM 𝓘(ℝ,Amb) f (μ P.center.2).1.1)) :
    Module.finrank ℝ Cov=n ∧ Module.finrank ℝ P.domain=n+(n-1) ∧
      Module.finrank ℝ (Nrm (μ P.center.2).1.1)=n-1 ∧
      Module.finrank ℝ (P.compression P.center).ker=n ∧
      Module.finrank ℝ ((P.compression P.center).ker →L[ℝ] (P.compression P.center).kerᗮ)=n*(n-1) ∧
      Module.finrank ℝ ChartSpace=n+1+n/20 := by
  let k := sprayMark ord (μ p.1)
  let L := nativeOriginalHeldOperator «D» raw z m ρ θ d ds δ C code ε k
  have a := geom.2.2 k
  have hdim : Module.finrank ℝ L.ker=2*n-1 :=
    (originalHeldForms_finrank (I := IM) k.1 L).symm.trans a.2.1
  have dom : Module.finrank ℝ P.domain=2*n-1 := (P.heldCoord p.1 hp).finrank_eq.trans hdim
  have cov : Module.finrank ℝ Cov=n := by
    simpa only [Module.finrank_pi,Fintype.card_fin] using (modelCotangentBasis b).equivFun.finrank_eq
  have norm := referenceHorizontalNormal_finrank (I := IM) f (by simp [CriticalEmbedding.E]) (μ P.center.2).1.1 imm
  have rk := (P.compression P.center).toLinearMap.finrank_range_add_finrank_ker
  have onto : (P.compression P.center).toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr P.center_onto
  rw [onto,finrank_top,norm,dom] at rk
  have ker : Module.finrank ℝ (P.compression P.center).toLinearMap.ker=n := by omega
  exact ⟨cov,by omega,norm,ker,P.dim,materialChartSpace_finrank⟩

/-- On the same mark all p-element selections of original integer
labels span the internal common cotangent space, including its
codimension-one drop. All large selections of their measured squares
span the complete dual of the actual held pencil. -/
theorem MaterialKernelPatch.cubic_register_labels (hn : 20≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) {κ κframe : ℝ} (hκ : 0<κ)
    (geom : Runtime κframe) (floor : C05 κ) (p : ChartSpace×Velocities P) (hp : p.1∈P.support) :
    ∃ (U : Submodule ℝ Cov) (u : Label → U),
      (∀ i,(u i : Cov)=P.cubicBeta p i) ∧
      (Module.finrank ℝ U=n/20 ∨ Module.finrank ℝ U=n/20-1) ∧
      (∀ L : Finset Label,L.card=n/20 → Submodule.span ℝ (u '' (L : Set Label))=⊤) ∧
      ∀ L : Finset Label,(31*n+9)/10≤L.card →
        Submodule.span ℝ ((fun i => maskedFormSquare (P.materialForm b p).range (u i : Cov)
          (P.cubicMask p i)) '' (L : Set Label))=⊤ := by
  obtain ⟨U,hdim,_,mem,hspan⟩ := P.common_cotangent_span b hn hf p.1 hp
  let k := sprayMark ord (μ p.1)
  have basic := ((geom.2.2 k).2.2.1 RetainedBasicRegister.full).1
  let u (i : Label) : U := ⟨P.beta p.1 i,mem i⟩
  refine ⟨U,u,fun _ => rfl,?_,?_,?_⟩
  · rw [hdim]
    exact basic
  · intro L hL
    exact span_internal U (P.beta p.1) mem L (hspan L hL)
  · intro L hL
    exact P.forms_erased_span b g hf hκ floor p hp L hL

/-- The erasure and bad-witness counts are simultaneous on this original
material slice. In particular a proper subspace cannot remove p or more
of the active integer covectors. -/
theorem MaterialKernelPatch.cubic_active_register (tail : 6400*(2048+1)≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) {κ κframe : ℝ} (hκ : 0<κ) (geom : Runtime κframe) (floor : C05 κ)
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (p : ChartSpace×Velocities P) (hp : p.1∈P.support) :
    ∃ (U : Submodule ℝ Cov) (u : Label → U),
      (∀ i,(u i : Cov)=P.cubicBeta p i) ∧
      (Module.finrank ℝ U=n/20 ∨ Module.finrank ℝ U=n/20-1) ∧
      (∀ L : Finset Label,L.card=n/20 → Submodule.span ℝ (u '' (L : Set Label))=⊤) ∧
      (31*n+9)/10+n/20≤(Finset.univ.filter (fun i => P.cubicMask p i≠0)).card+1 ∧
      (∀ L : Finset Label,(31*n+9)/10≤L.card → Submodule.span ℝ
        ((fun i => maskedFormSquare (P.materialForm b p).range (u i : Cov) (P.cubicMask p i)) '' (L : Set Label))=⊤) ∧
      ∀ (S : Submodule ℝ U), S≠⊤ →
        let active := Finset.univ.filter (fun i => P.cubicMask p i≠0 ∧ u i∉S)
        (31*n+9)/10≤active.card ∧
          Submodule.span ℝ ((fun i => maskedFormSquare (P.materialForm b p).range (u i : Cov)
            (P.cubicMask p i)) '' (active : Set Label))=⊤ := by
  obtain ⟨U,u,hu,dim,span,full⟩ := P.cubic_register_labels b g (by omega) hf hκ geom floor p hp
  have budget := (installed_cubic_label_budget «D» raw ρ sf θ d ds tail numeric sw K O η installed (μ p.1).1.1).2.2
  have live : (31*n+9)/10+n/20 ≤ (Finset.univ.filter (fun i => P.cubicMask p i ≠ 0)).card+1 := budget
  refine ⟨U,u,hu,dim,span,live,full,?_⟩
  intro S proper active
  have count : (31*n+9)/10 ≤ active.card :=
    cubicActiveOutside u (P.cubicMask p) span live S proper
  exact ⟨count,full active count⟩

/-- Complete label data read by a variable Grassmann chart. The square
row is intrinsic on the range of the original held bilinear forms and
permits any active sublist of the named size. -/
def MaterialKernelPatch.registerData (p : ChartSpace×Velocities P) : Prop :=
  ∃ (U : Submodule ℝ Cov) (u : Label → U), (∀ i,(u i : Cov)=P.cubicBeta p i) ∧
    (Module.finrank ℝ U=n/20 ∨ Module.finrank ℝ U=n/20-1) ∧
    (∀ L : Finset Label,L.card=n/20 → Submodule.span ℝ (u '' (L : Set Label))=⊤) ∧
    (31*n+9)/10+n/20≤(Finset.univ.filter (fun i => P.cubicMask p i≠0)).card+1 ∧
    (∀ L : Finset Label,(31*n+9)/10≤L.card → Submodule.span ℝ
      ((fun i => maskedFormSquare (P.materialForm b p).range (u i : Cov) (P.cubicMask p i)) '' (L : Set Label))=⊤) ∧
    ∀ (S : Submodule ℝ U), S≠⊤ → let A := Finset.univ.filter (fun i => P.cubicMask p i≠0 ∧ u i∉S)
      (31*n+9)/10≤A.card ∧ Submodule.span ℝ
        ((fun i => maskedFormSquare (P.materialForm b p).range (u i : Cov) (P.cubicMask p i)) '' (A : Set Label))=⊤


end Patch

/-- The original paid window supplies every label, size and erasure
input on one interval of positive couplings. The common interval is
chosen before any chart center, four target directions, or raw rotation. -/
theorem original_cubic_label_window (tail : 6400*(2048+1)≤n)
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (numeric : Numerical) (sw : Fin 2 → M → ℝ) (K O : Site → Set M) (η : ℝ)
    (installed : InstalledRewrittenSites (I := IM) pos «D».name raw numeric ρ sf θ sw K O d ds η)
    (win : NativeMainlineWindow «D» raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ a : ℝ,0<a ∧ ∀ ε'∈Ioc 0 a,∀ (ord : lo≤hi) (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → Arr)
      (μ : ChartSpace → UnitMark)
      (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε' δ C code (f := f) ord radius B μ)
      (p : ChartSpace×(Label → Nrm (μ P.center.2).1.1)),p.1∈P.support →
      P.registerData b p ∧ Module.finrank ℝ Cov=n ∧ Module.finrank ℝ P.domain=n+(n-1) ∧
        Module.finrank ℝ (Nrm (μ P.center.2).1.1)=n-1 ∧ Module.finrank ℝ (P.compression P.center).ker=n ∧
        Module.finrank ℝ ((P.compression P.center).ker →L[ℝ] (P.compression P.center).kerᗮ)=n*(n-1) ∧
        Module.finrank ℝ ChartSpace=n+1+n/20 := by
  obtain ⟨a,κframe,κ,ha,_,hκ,works⟩ := NativeMainlineWindow.original_floor_and_geometry «D» raw z m ρ sf θ d ds
    b g lo hi δ C code win
  refine ⟨a,ha,?_⟩
  intro ε' he ord radius B μ P p hp
  obtain ⟨geom,floor,_⟩ := works ε' he
  exact ⟨P.cubic_active_register b g tail hf hκ geom floor numeric sw K O η installed p hp,
    P.cubic_dimensions b g geom p hp (imm _)⟩

#print axioms original_cubic_label_window
#print axioms installed_cubic_label_budget
#print axioms MaterialKernelPatch.cubic_dimensions
#print axioms MaterialKernelPatch.cubic_register_labels
#print axioms MaterialKernelPatch.cubic_active_register

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
