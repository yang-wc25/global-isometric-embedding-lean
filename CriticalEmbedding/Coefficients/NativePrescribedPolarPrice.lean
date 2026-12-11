import CriticalEmbedding.Coefficients.NativeAugmentedReferencePrice
import CriticalEmbedding.Coefficients.PrescribedMetricCoordinates
import CriticalEmbedding.Coefficients.OriginalPrimitiveFrames
import CriticalEmbedding.Coefficients.OriginalPrimitiveColumns

/-! The polar row on the actual finite first-jet probes, measured
using the original prescribed metric on both cotangent factors. -/

noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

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
open Installation.FiniteInstallationFamily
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
local notation "IM" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore IM M)
local notation "Amb" => ReferenceAmbient n
local notation "Angles" => (Fin (n/20) → Real.Angle)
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

open scoped Manifold

local notation "Pulse" => Icc (0:ℝ) 1
local notation "Label" => Fin (4*n)
local notation "Raw" => (Label → FourEnergy →L[ℝ] Amb)
local notation "ℓ" => SliceCoordinates.sprayLabel n

local notation "lo₄" => materialPulseLower 4
local notation "hi₄" => materialPulseUpper 4
local notation "width" => (And.left (And.right (materialPulseInterval 4)))
local notation "ProbeSpace" => (Probe «D».atlas → ℝ)
local notation "Rows" => (Fin («D».beforePulse+1) → ℝ)
local notation "Marks" => PaidMark n M lo₄ hi₄
local notation "Slow" => M×Icc lo₄ hi₄
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo₄) (hi := hi₄) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "sol" => nativeWindowSolution «D» raw z m ρ θ ds ε

/-- The dual unit ball for the given original Riemannian metric. -/
def prescribedDualUnit (x : M) (ξ : TangentSpace IM x →L[ℝ] ℝ) : Prop :=
  ∀ v : TangentSpace IM x,(ξ v)^2≤g.inner x v v

private theorem bounded_of_square {u A : ℝ} (h : u^2≤A) : |u|≤max 1 A := by
  by_cases small : |u|≤1
  · exact small.trans (le_max_left _ _)
  · have large : 1≤|u| := (lt_of_not_ge small).le
    have prod := mul_nonneg (abs_nonneg u) (sub_nonneg.mpr large)
    have := sq_abs u
    exact (show |u|≤A by nlinarith).trans (le_max_right _ _)

include b in
private theorem polar_price_on_chart (c : M) (K : Set M) (hk : IsCompact K)
    (inside : K⊆(extChartAt IM c).source) :
    ∃ B₀ : ℝ,0<B₀ ∧ ∀ x∈K,∀ (ξ η : TangentSpace IM x →L[ℝ] ℝ),
      prescribedDualUnit g x ξ → prescribedDualUnit g x η →
      ‖(packetPolarRow x ξ η).toContinuousLinearMap.comp (ProbeRetraction.original «D» x)‖≤ B₀ := by
  let e := extChartAt IM c
  let gram (u : Model) := prescribedMaterialMetric g b c u
  let diag (u : Model) := 1 + ∑ i : Fin n,(gram u i i)^2
  let A (u : Model) := (materialStress n).comp
    ((modelPrimitiveCoordinates (I := IM) b c).toContinuousLinearMap.comp (displayed b «D» c u))
  have compact := hk.image_of_continuousOn ((continuousOn_extChartAt (I := IM) c).mono inside)
  have inc : e '' K ⊆ e.target := by rintro _ ⟨x,hx,rfl⟩; exact e.map_source (inside hx)
  have sm := prescribedMaterialMetric_smooth g b c
  have diagc : ContinuousOn diag e.target := by
    apply ContDiffOn.continuousOn (n := ∞)
    apply contDiffOn_const.add
    apply ContDiffOn.sum (s := Finset.univ)
    intro i _
    exact (contDiffOn_pi.mp (contDiffOn_pi.mp sm i) i).pow 2
  have op : ContinuousOn A e.target := by
    intro u hu
    have reg := (displayed_smoothAt b «D» c u hu).continuousAt
    have chart : ContinuousAt (fun _ : Model => (modelPrimitiveCoordinates (I := IM) b c).toContinuousLinearMap) u :=
      continuousAt_const
    have form : ContinuousAt (fun _ : Model => materialStress n) u := continuousAt_const
    exact (form.clm_comp (chart.clm_comp reg)).continuousWithinAt
  obtain ⟨C,hC⟩ := compact.bddAbove_image (diagc.mono inc)
  obtain ⟨L,hL⟩ := compact.bddAbove_image (op.norm.mono inc)
  let P := max 1 C
  let R := max 1 L
  have pp : 0<P := zero_lt_one.trans_le (le_max_left _ _)
  have rr : 0<R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R*P*P,mul_pos (mul_pos rr pp) pp,?_⟩
  intro x hx ξ η hξ hη
  let B := materialCoframe (I := IM) b (c := c) (x := x) (inside hx)
  let τ := materialChartBasis (I := IM) b (c := c) (x := x) (inside hx)
  let u := e x
  have hu : u∈e '' K := ⟨x,hx,rfl⟩
  have covBound (v : TangentSpace IM x →L[ℝ] ℝ) (hv : prescribedDualUnit g x v) : ‖B.equivFun v‖≤P := by
    apply (pi_norm_le_iff_of_nonneg pp.le).mpr
    intro i
    change |B.repr v i|≤P
    dsimp only [B]
    rw [materialCoframe_repr]
    apply bounded_of_square
    calc (v (τ i))^2 ≤ g.inner x (τ i) (τ i) := hv _
         _ = gram u i i := (prescribedMaterialMetric_at g b (inside hx) i i).symm
         _ ≤ diag u := by
           have entry := Finset.single_le_sum (s := Finset.univ) (f := fun j => (gram u j j)^2)
             (fun j _ => sq_nonneg _) (Finset.mem_univ i)
           dsimp only [diag]
           nlinarith only [entry,sq_nonneg (gram u i i-1/2)]
         _ ≤ C := hC ⟨u,hu,rfl⟩
  have xBound := covBound ξ hξ
  have yBound := covBound η hη
  have cap : ‖A u‖≤R := (hL ⟨u,hu,rfl⟩).trans (le_max_right _ _)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg rr.le pp.le) pp.le)
  intro v
  let q' := displayed b «D» c u v
  have core := displayed_original b «D» c x (inside hx) v
  have coords := modelPrimitiveCoordinates_original (I := IM) b (inside hx) q'
  let a := modelPrimitiveCoordinates (I := IM) b c q'
  have eq : (originalStressCoordinates b (inside hx)).symm a=ProbeRetraction.original «D» x v := by
    rw [show a=originalStressCoordinates b (inside hx) (originalStressFrame b c x (inside hx) q') from coords,
      LinearEquiv.symm_apply_apply]
    exact core
  have mixed := originalStressCoordinates_mixed b (inside hx) ξ η a
  change packetPolarRow x ξ η ((originalStressCoordinates b (inside hx)).symm a) = A u v (B.equivFun ξ) (B.equivFun η) at mixed
  rw [eq] at mixed
  change ‖packetPolarRow x ξ η (ProbeRetraction.original «D» x v)‖ ≤ _
  rw [mixed]
  have Av := ((A u).le_opNorm v).trans (mul_le_mul_of_nonneg_right cap (norm_nonneg v))
  have Avx := ((A u v).le_opNorm (B.equivFun ξ)).trans (mul_le_mul Av xBound
    (norm_nonneg _) (mul_nonneg rr.le (norm_nonneg v)))
  exact ((A u v (B.equivFun ξ)).le_opNorm (B.equivFun η)).trans ((mul_le_mul Avx yBound
    (norm_nonneg _) (mul_nonneg (mul_nonneg rr.le (norm_nonneg v)) pp.le)).trans_eq (by ring))

include b in
/-- A single price for both intrinsic dual unit balls and every
material point. The original finite atlas supplies compact supports
contained in the individual coordinate domains. -/
theorem prescribedPolarProbe_price :
    ∃ C : ℝ,0<C ∧ ∀ (x : M) (ξ η : TangentSpace IM x →L[ℝ] ℝ),
      prescribedDualUnit g x ξ → prescribedDualUnit g x η →
      ‖(packetPolarRow x ξ η).toContinuousLinearMap.comp (ProbeRetraction.original «D» x)‖≤C := by
  let K (c : «D».atlas.centers) := tsupport («D».atlas.bump c : M → ℝ)
  have compact (c : «D».atlas.centers) : IsCompact (K c) := (isClosed_tsupport _).isCompact
  have inside (c : «D».atlas.centers) : K c⊆(extChartAt IM (c:M)).source := («D».atlas.bump c).tsupport_subset_extChartAt_source
  choose L pos bound using fun c : «D».atlas.centers => polar_price_on_chart b «D» g c.val (K c) (compact c) (inside c)
  have nonneg : 0≤∑ c,L c := Finset.sum_nonneg (fun i _ => (pos i).le)
  refine ⟨1+∑ c,L c,by linarith,?_⟩
  intro x ξ η hξ hη
  obtain ⟨c,hx,plateau⟩ := «D».atlas.covers x
  have active : x∈K c := subset_tsupport _ (show («D».atlas.bump c : M → ℝ) x≠0 by rw [plateau.eq_of_nhds]; exact one_ne_zero)
  have single := Finset.single_le_sum (s := Finset.univ) (f := L) (fun i _ => (pos i).le) (Finset.mem_univ c)
  exact (bound c x active ξ η hξ hη).trans (by linarith only [single])

variable (radius : OldLine n → M×ℝ → ℝ) (B : M×ℝ → FourColumnFamily n (ReferenceAmbient n))
  (spray : SliceCoordinates.NativePhysicalSprayAt (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    («D» := «D») (code := code) (f := f) raw z m ρ sf θ d ds ε δ C
    (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B)
  (q : Fin (Module.finrank ℝ (Fin (4*n) → FourEnergy →L[ℝ] ReferenceAmbient n)) → ℝ)
  (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
  (rot : OriginalFourRotation b «D» raw z m ρ sf θ d ds δ C code ε (le_of_lt (And.left (And.right (materialPulseInterval 4)))) radius B imm q)
  (weight : Fin 4 → M → ℝ) (rad : ℝ)
  (geom : ElectedPulseGeometry «D» raw z seed m ρ sf θ d ds ε δ C code b g weight rad)

local notation "decode" => frameRawDecode (n := n) q
local notation:max "sliceAt₄" p:arg => SliceCoordinates.electedSliceColumn
  (n := n) (M := M) (pos := pos) (Nmin := Nmin) (lo := lo₄) (hi := hi₄)
  («D» := «D») (code := code) (f := f) raw z m ρ sf θ d ds ε δ C
  (le_of_lt width) radius B spray decode (fun y => physicalPulseCoordinate width (p y))

include imm rot geom in
/-- The complete physical coefficients of every intrinsic unit polar
row use one earlier price. The response map, material pulse, local
output basis and marks are all free after it. -/
theorem prescribedPhysicalNormal_price (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i)) (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j))
    (hs : ContMDiff IM 𝓘(ℝ,Rows) ∞ sol) :
    ∃ L : ℝ,0<L ∧ ∀ (p : M → Icc lo₄ hi₄) (x : M) (a : Angles)
      (r h : ℕ) (names : Fin h ≃ Fin «D».beforePulse ⊕ (Unit ⊕ Fin r))
      (basis : CriticalEmbedding.E r ≃ₗᵢ[ℝ] Nrm x) (e : Fin h → ℝ) (ξ η : TangentSpace IM x →L[ℝ] ℝ),
      let k : Marks := (x,a,p x)
      let R := originalFourierResidual (I := IM) «D» raw z sf ds x (fun i => (sliceAt₄ p i x).toLinearMap) a
      prescribedDualUnit g x ξ → prescribedDualUnit g x η →
      (∀ Q,∑ j,e j*NativeStress.packetStratumRows names basis (Hold k).toLinearMap R Q j=packetPolarRow x ξ η Q) →
        max ‖referencePaidReader names e‖ ‖referenceWeakReader (f := f) x names basis e‖ ≤ L := by
  obtain ⟨C₁,pos₁,reader⟩ := physical_reference_reader_price
    (b:=b) («D»:=«D») (raw:=raw) (z:=z) (m:=m) (ρ:=ρ) (sf:=sf) (θ:=θ)
    (d:=d) (ds:=ds) (ε:=ε) (δ:=δ) (C:=C) (code:=code) (seed:=seed) (g:=g)
    (radius:=radius) (B:=B) (q:=q) (imm:=imm) (rot:=rot) (weight:=weight) (rad:=rad) (geom:=geom) (spray:=spray)
    href hf hd hflag hsite hs
  obtain ⟨C₂,pos₂,polar⟩ := prescribedPolarProbe_price b «D» g
  refine ⟨C₁*C₂,mul_pos pos₁ pos₂,?_⟩
  intro p x a r h names basis e ξ η k R hξ hη read
  exact (reader p x a r h names basis e (packetPolarRow x ξ η).toContinuousLinearMap read).trans
    (mul_le_mul_of_nonneg_left (polar x ξ η hξ hη) pos₁.le)

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
