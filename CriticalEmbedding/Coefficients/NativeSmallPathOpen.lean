import CriticalEmbedding.Coefficients.NativeSmallPathRetraction

/-! # The material path domain and a common threshold for prescribed radii

One finite polynomial is elected on the original paid coupling window. Its
approximation margin admits an arbitrary continuous choice of the individual
positive radii, at a single large multiplier for the whole slow slab. The
path domain uses the original Fourier operator on the current held kernel.
-/
noncomputable section

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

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
local notation "Angles" => (Fin (n/20) → Real.Angle)
local notation "Freq" => Frequency (n/20)
local notation "Arr" => FourColumnFamily n Amb
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "G" => (Probe D.atlas → ℝ)
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe D raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε g
local notation "sol" => terminalSolvedScalars D raw z m ρ θ ds ε
local notation "Read" => ambientRead D raw z sf ds
local notation "Endp" ε':max => UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) b D raw z sf ds seed m ρ θ d δ C ε'

/-- The unrestricted actual weak field for one family of projected slow
matrices, prior to restricting it to the current held kernel. -/
def slowResidual (A : Slo → Arr) (k : Marks) : Old k.1 →L[ℝ] Nrm k.1 :=
  (originalFourierResidual D raw z sf ds k.1 (fun i => ((Nrm k.1).orthogonalProjectionOnto.comp
    (energyColumnOperator (A (k.1,k.2.2) i))).toLinearMap) k.2.1).toContinuousLinearMap

/-- The fixed-space norm of this field is measured by the genuine finite
probe retraction onto the old stress fiber. -/
theorem slowResidual_shadow (A : Slo → Arr) (k : Marks) :
    shadow D f (slowResidual D raw z sf ds (f := f) A) k=(Nrm k.1).starProjection.comp (Read (A (k.1,k.2.2)) k) := by
  apply ContinuousLinearMap.ext
  intro u
  change (Nrm k.1).subtypeL (originalFourierResidual D raw z sf ds k.1 (fun i => ((Nrm k.1).orthogonalProjectionOnto.comp
    (energyColumnOperator (A (k.1,k.2.2) i))).toLinearMap) k.2.1 (ProbeRetraction.original D k.1 u))=_
  simp only [ambientRead,probeRow,ContinuousLinearMap.comp_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply,originalFourierResidual,LinearMap.sum_apply,
    LinearMap.smulRight_apply,ContinuousLinearMap.coe_coe,terminalFourierVector,integerEnergyValue,map_sum,map_smul] <;> rfl

include b in
theorem slowResidual_shadow_continuous (A : Slo → Arr) (hA : Continuous A)
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) : Continuous (shadow D f (slowResidual D raw z sf ds (f := f) A)) := by
  have P : Continuous (fun k : Marks => (Nrm k.1).starProjection) :=
    (smooth_immersion_normal_projection (I := IM) f href imm).continuous.comp continuous_fst
  have S : Continuous (fun k : Marks => A (k.1,k.2.2)) := hA.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have H := (ambientRead_continuous b D raw z sf ds (lo := lo) (hi := hi) hf hflag hsite).comp (S.prodMk continuous_id)
  change Continuous (fun k : Marks => shadow D f (slowResidual D raw z sf ds (f := f) A) k)
  simp_rw [slowResidual_shadow]
  exact P.clm_comp H

section Larger

variable {J : Type*} [Fintype J] (a : J → Frequency (n/20) →₀ ℂ)
local notation "Pol" => (J → G →L[ℝ] Amb)
local notation "State" => Arr × Pol
local notation "Good" => materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) D raw z m ρ sf θ d ds ε δ C a
local notation "Idx" => indexedOperator (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (f := f) (code := code) D raw z sf ds m ρ θ d δ C ε a

/-- Evaluation of a fixed probe polynomial against an original stress. -/
theorem polynomial_read (p : Pol) (k : Marks) (Q : Old k.1) :
    (Nrm k.1).orthogonalProjectionOnto (angularPolynomialValue a p k.2.1 (originalProbes D.atlas k.1 Q))=
      angularPolynomialValue a (fun j => compressPoly D (f := f) k.1 (p j)) k.2.1 Q := by
  simp only [angularPolynomialValue,compressPoly,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,map_sum,map_smul]

/-- Actual weak-plus-polynomial reads in the one fixed probe space. -/
def totalRead (v : State) (k : Marks) : G →L[ℝ] Amb := Read v.1 k+angularPolynomialValue a v.2 k.2.1

theorem totalRead_on_original (v : State) (k : Marks) (Q : (Hold k).ker) :
    (Nrm k.1).orthogonalProjectionOnto (totalRead D raw z sf ds a v k (originalProbes D.atlas k.1 Q))=
      Idx k.1 k.2.2 (fun i => ((Nrm k.1).orthogonalProjectionOnto.comp (energyColumnOperator (v.1 i))).toLinearMap)
      (fun j => compressPoly D (f := f) k.1 (v.2 j)) k.2.1 Q := by
  rw [totalRead,ContinuousLinearMap.add_apply,map_add,ambientRead_weak D raw z m ρ sf θ d ds ε δ C code f,
    polynomial_read D a,indexedOperator_apply] <;> rfl

private theorem continuous_read_with_polynomial
    {A B W : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {p : ℕ}
    (c : J → Frequency p →₀ ℂ) (R : A → B → W) (angle : B → Torus p)
    (hR : Continuous (fun x : A × B => R x.1 x.2)) (ha : Continuous angle) :
    Continuous (fun x : (A × (J → W)) × B =>
      R x.1.1 x.2 + ∑ j, realPolynomial (c j) (angle x.2) • x.1.2 j) := by
  have hr : Continuous (fun x : (A × (J → W)) × B => R x.1.1 x.2) :=
    hR.comp (f := fun x : (A × (J → W)) × B => (x.1.1,x.2))
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  refine hr.add ?_
  apply continuous_finset_sum
  intro j _
  have coeff : Continuous (fun x : (A × (J → W)) × B => x.1.2 j) :=
    ((continuous_apply j).comp continuous_snd).comp continuous_fst
  exact ((realPolynomial (c j)).continuous.comp (ha.comp continuous_snd)).smul coeff

include b in
theorem totalRead_continuous (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) : Continuous (fun x : State × Marks => totalRead D raw z sf ds a x.1 x.2) := by
  have readCont := ambientRead_continuous b D raw z sf ds (lo := lo) (hi := hi) hf hflag hsite
  have angleCont : Continuous (fun k : Marks => k.2.1) := continuous_fst.comp continuous_snd
  exact continuous_read_with_polynomial a (ambientRead D raw z sf ds (lo := lo) (hi := hi))
    (fun k : Marks => k.2.1) readCont angleCont

include b g in
theorem materialGood_open (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ sol) (paid : ∀ k : Marks,Surjective (Hold k)) :
    IsOpen {t : Slo × State | t.2∈Good t.1} := by
  let mark (t : (Slo × State) × Angles) : Marks := (t.1.1.1,t.2,t.1.1.2)
  have mk : Continuous mark := ((continuous_fst.comp continuous_fst).comp continuous_fst).prodMk
    (continuous_snd.prodMk ((continuous_snd.comp continuous_fst).comp continuous_fst))
  let test (t : (Slo × State) × Angles) := stack (Nrm (mark t).1) (totalRead D raw z sf ds a t.1.2 (mark t)) (KP (mark t))
  have normal := (smooth_immersion_normal_projection (I := IM) f href imm).continuous.comp (continuous_fst.comp mk)
  have read := (totalRead_continuous b D raw z sf ds a hf hflag hsite).comp ((continuous_snd.comp continuous_fst).prodMk mk)
  have basis := (kernelProbe_continuous b D raw z m ρ θ d ds δ C code ε g hf hinner hs paid).comp mk
  have ct : Continuous test := (normal.clm_comp ((read.clm_comp basis).clm_comp continuous_const)).add
    ((continuous_const.sub normal).clm_comp continuous_const)
  let S := {t : Slo × State | ∀ u : Angles,Surjective (test (t,u))}
  have op : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    apply compact_mark_eventually t (fun q : (Slo × State) × Angles => Surjective (test q))
    intro u
    exact (isOpen_surjective_finite_target.preimage ct).mem_nhds (ht u)
  have eq : {t : Slo × State | t.2∈Good t.1} = {t : Slo × State | allFourRankThree t.2.1} ∩ S := by
    ext t
    refine and_congr_right (fun _ => ?_)
    constructor
    · intro orig u
      let k := mark (t,u)
      apply stack_onto
      intro v
      obtain ⟨Q,hQ⟩ := orig u v
      refine ⟨originalProbes D.atlas k.1 Q,?_⟩
      change (Nrm k.1).orthogonalProjectionOnto (totalRead D raw z sf ds a t.2 k (KP k (originalProbes D.atlas k.1 Q)))=v
      rw [kernelProbe_fixes D raw z m ρ θ d ds δ C code ε g k Q,totalRead_on_original]
      exact hQ
    · intro original u v
      let k := mark (t,u)
      obtain ⟨r,hr⟩ := original u (v:Amb)
      let Q : (Hold k).ker := ⟨Proj k (ProbeRetraction.original D k.1 r.1),
        (heldProjection_spec D raw z m ρ θ d ds δ C code ε g k (paid k) _).1⟩
      exact ⟨Q,(totalRead_on_original D raw z m ρ sf θ d ds ε δ C code a t.2 k Q).symm.trans
        (unstack (Nrm k.1) _ _ v r hr)⟩
  rw [eq]
  exact ((isOpen_allFourRankThree n).preimage (continuous_fst.comp continuous_snd)).inter op

end Larger

/-- Finite projection on the fixed probe space taking a probe vector to the
probe readings of its own least-squares stress. -/
def probeId (x : M) : G →L[ℝ] G := (originalProbes D.atlas x).comp (ProbeRetraction.original D x)

include b in
theorem probeId_continuous : Continuous (probeId D) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  let ch := extChartAt IM c
  have hc := mem_extChartAt_source (I := IM) c
  have hy := ch.map_source hc
  have near := (isOpen_extChartAt_target (I := IM) c).mem_nhds hy
  have cx := (continuousOn_extChartAt (I := IM) c).continuousAt ((isOpen_extChartAt_source c).mem_nhds hc)
  have first := ((chartProbes_smooth D.atlas b c).contDiffAt near).continuousAt.comp cx
  have second := (displayed_smoothAt b D c _ hy).continuousAt.comp cx
  apply (first.clm_comp second).congr_of_eventuallyEq
  filter_upwards [(isOpen_extChartAt_source c).mem_nhds hc] with x hx
  apply ContinuousLinearMap.ext
  intro v
  change originalProbes D.atlas x (ProbeRetraction.original D x v)=chartProbes D.atlas b c (ch x) (displayed b D c (ch x) v)
  rw [chartProbes_original D.atlas b c x hx,displayed_original b D c x hx v]

private theorem polyProjector_eq {J : Type*} [Fintype J] (x : M) (p : J → G →L[ℝ] Amb) (j : J) :
    polyProjector D (f := f) x p j=(Nrm x).starProjection.comp ((p j).comp (probeId D x)) := by
  ext v
  rfl

variable (e : GlobalPolynomialEndpoint.UniformEndpoint (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (code := code) (f := f) b D raw z sf ds seed m ρ θ d δ C ε)
  («λ₀» : ℝ) (R : OldLine n → M × Icc lo hi → ℝ) (hR : ∀ i y,0<R i y)

local notation "Ept" => materialEndpoint (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ)
  (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
  (lo := lo) (hi := hi) (f := f) (seed := seed) (e := e) («λ₀» := «λ₀») R hR
local notation "Pol" => (e.samples → G →L[ℝ] Amb)
local notation "Vary" => Variables (OldLine n) EC Pol
local notation "Point" => (Slo × Vary) × unitInterval
local notation "Good" => materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (lo := lo) (hi := hi) (code := code) (f := f) D raw z m ρ sf θ d ds ε δ C e.fourier

include g in
/-- The admissible path variables form an actual open subset of slow point
and uniform path space. Both time and every original angle are tested. -/
theorem materialPathDomain_open (rc : ∀ i,Continuous (R i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) (hinner : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d j))
    (hs : ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ sol) (paid : ∀ k : Marks,Surjective (Hold k)) :
    IsOpen {p : Slo × Vary | (Ept p.1).Admissible (Good p.1) p.2} := by
  let y (t : Point) : Slo := t.1.1
  let value (t : Point) := t.1.2.val t.2
  have cy : Continuous y := continuous_fst.comp continuous_fst
  have cx := continuous_fst.comp cy
  have params : Continuous value := continuous_eval.comp ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd)
  have cb := (columnCoordinates.continuous.comp seed.smooth.continuous).comp cx
  have proj := (smooth_immersion_normal_projection (I := IM) f href imm).continuous.comp cx
  have input := (probeId_continuous b D).comp cx
  let vec (i : OldLine n) (t : Point) := (Ept (y t)).vector t.2 t.1.2 i
  have cvec (i : OldLine n) : Continuous (vec i) := by
    have v₀ := ((rc i).comp cy).smul cb
    have v₁ := projectColumns_smooth.continuous.comp (proj.prodMk (((continuous_apply i).comp continuous_fst).comp params))
    exact v₀.add v₁
  have cf := shadow_continuous b D f e.field e.chart e.smooth e.original
  have pe (j : e.samples) : Continuous (fun t : Point => (Ept (y t)).poly j) := by
    have k : Continuous (fun t : Point => ((y t).1,j.val,(y t).2)) := cx.prodMk (continuous_const.prodMk (continuous_snd.comp cy))
    have eq (t : Point) : (Ept (y t)).poly j=«λ₀» • shadow D f e.field ((y t).1,j.val,(y t).2) := by
      ext v
      rfl
    simp_rw [eq]
    have constant : Continuous (fun _ : Point => «λ₀») := continuous_const
    exact constant.smul (cf.comp k)
  have cup (j : e.samples) : Continuous (fun t : Point => (Ept (y t)).polynomial t.2 t.1.2 j) := by
    have rawJ := (((continuous_apply j).comp continuous_snd).comp params)
    have corr := proj.clm_comp (rawJ.clm_comp input)
    change Continuous (fun t : Point => (t.2:ℝ) • (Ept (y t)).poly j+polyProjector D (f := f) (y t).1 (value t).2 j)
    simp_rw [polyProjector_eq]
    exact ((continuous_subtype_val.comp continuous_snd).smul (pe j)).add corr
  have openGood := materialGood_open b D raw z m ρ sf θ d ds ε δ C code g e.fourier href imm hf hflag hsite hinner hs paid
  rw [isOpen_iff_mem_nhds]
  intro p hp
  apply compact_mark_eventually p (fun q : Point =>
    (∀ i,vec i q ≠ 0) ∧ (Ept (y q)).realize q.2 q.1.2 ∈ Good (y q))
  intro s
  have nz := (hp s).1
  have live : ∀ᶠ t : Point in 𝓝 (p,s), ∀ i,vec i t≠0 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (isOpen_ne_fun (cvec i) continuous_const).mem_nhds (nz i)
  have ce : ContinuousAt (fun t : Point => (Ept (y t)).realize t.2 t.1.2) (p,s) := by
    apply ContinuousAt.prodMk _ (continuous_pi cup).continuousAt
    apply continuousAt_pi.mpr
    intro i
    have hv : ContinuousAt (vec i) (p,s) := (cvec i).continuousAt
    have nonzero : vec i (p,s) ≠ 0 := nz i
    have cr : ContinuousAt (fun t : Point => R i (y t)) (p,s) := ((rc i).comp cy).continuousAt
    have weight : ContinuousAt (fun t : Point => R i (y t) / ‖vec i t‖) (p,s) :=
      cr.div hv.norm (norm_ne_zero_iff.mpr nonzero)
    change ContinuousAt (fun t : Point => (R i (y t) / ‖vec i t‖) • vec i t) (p,s)
    exact weight.smul hv
  exact live.and ((cy.continuousAt.prodMk ce) (openGood.mem_nhds ((hp s).2)))

include hR in
/-- A positive lower radius over the whole finite label set and compact slab,
including the case where the slow space is empty. -/
theorem positiveRadii_floor (rc : ∀ i,Continuous (R i)) :
    ∃ r : ℝ,0<r ∧ ∀ i y,r<R i y := by
  have each (i : OldLine n) : ∀ᶠ s in 𝓝 (0:ℝ),∀ y : Slo,s<R i y := by
    apply compact_mark_eventually (0:ℝ) (fun q : ℝ × Slo => q.1 < R i q.2)
    intro y
    exact (isOpen_lt continuous_fst ((rc i).comp continuous_snd)).mem_nhds (hR i y)
  have near := Filter.eventually_all.mpr each
  obtain ⟨s,hs,ball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨s/2,half_pos hs,?_⟩
  intro i y
  have live : s/2∈Metric.ball (0:ℝ) s := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos (half_pos hs)]
    exact half_lt_self hs
  exact ball live i y

/-- A different positive scalar at each label preserves its own rank. The
Fourier sum need not be a common positive multiple of the original sum. -/
private theorem scaled_rank (x : M) (r : OldLine n → ℝ) (hr : ∀ i,0<r i) :
    allFourRankThree (fun i => r i • columnCoordinates (seed.columns x)) := by
  intro i
  let B := (seed.columns x).toLinearMap
  have form : energyColumnEquiv.symm (r i • columnCoordinates (seed.columns x))=r i • B := by
    rw [map_smul]
    exact congrArg (fun v => r i • v) (energyColumnEquiv.symm_apply_apply B)
  have sub : B.range ≤ (r i • B).range := by
    rintro _ ⟨u,rfl⟩
    refine ⟨(r i)⁻¹ • u,?_⟩
    rw [LinearMap.smul_apply,map_smul,smul_smul,mul_inv_cancel₀ (hr i).ne',one_smul]
  rw [form]
  exact (seed.rank x).trans (Submodule.finrank_mono sub)

/-- Elect the polynomial before the prescribed radii. For each continuous
positive array of radii it admits a common enlargement threshold over every
slow point and every angle. The residual of each individual label is scaled
inside the actual operator before its uniform norm is used. -/
theorem elect_prescribed_radii_endpoint (hn : 11≤n)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ η : ℝ,0<η ∧ ∀ ε'∈Ioc 0 η,∃ E : Endp ε',
      ∀ (r : OldLine n → Slo → ℝ) (hc : ∀ i,Continuous (r i)) (hr : ∀ i y,0<r i y),
      ∃ μ ηR : ℝ,0<μ ∧ 0<ηR ∧ (∀ i y,ηR<r i y) ∧ ∀ «λ»≥μ,∀ y : Slo,
        let E₀ := materialEndpoint (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ)
          (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε') (δ := δ) (C := C) (code := code)
          (seed := seed) (e := E) («λ₀» := «λ») r hr y
        (E₀.value,E₀.poly) ∈ materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
          (lo := lo) (hi := hi) (code := code) (f := f) D raw z m ρ sf θ d ds ε' δ C E.fourier y := by
  obtain ⟨η,hη,all⟩ := paid_margin b D raw z m ρ θ d ds δ C code f g sf (by omega) hf hinner href imm win
  refine ⟨η,hη,?_⟩
  intro ε' hε
  obtain ⟨F,A,r₀,L,cont,smooth,link,margin⟩ := all ε' hε
  let reorder (k : Slo × Angles) : Marks := (k.1.1,k.2,k.1.2)
  have ck : Continuous reorder := (continuous_fst.comp continuous_fst).prodMk (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  obtain ⟨t,c,near⟩ := compact_family_uniform_approximation (shadow D f F ∘ reorder) (cont.comp ck) (r₀/2) (half_pos margin.1)
  have approx (k : Marks) : ‖polynomial D F t c k-shadow D f F k‖<r₀/2 := near (k.1,k.2.2) k.2.1
  obtain ⟨μ₀,hμ₀,seedOnto⟩ := large_multiple D raw z m ρ θ d ds δ C code ε' f g
    (shadow D f F) (polynomial D F t c) r₀ L margin approx (residual D raw z sf ds seed)
    (residual_shadow_continuous b D raw z sf ds seed hf hflag hsite)
  let E : Endp ε' := ⟨F,A,t,c,μ₀,hμ₀,smooth,link,seedOnto⟩
  refine ⟨E,?_⟩
  intro r hc hr
  let vals (y : Slo) : Arr := fun i => r i y • columnCoordinates (seed.columns y.1)
  have ch : Continuous vals := continuous_pi fun i => (hc i).smul ((columnCoordinates.continuous.comp seed.smooth.continuous).comp continuous_fst)
  let res : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1 := slowResidual D raw z sf ds (f := f) vals
  have cr := slowResidual_shadow_continuous b D raw z sf ds vals ch href imm hf hflag hsite
  obtain ⟨μ,hμ,onto⟩ := large_multiple D raw z m ρ θ d ds δ C code ε' f g
    (shadow D f F) (polynomial D F t c) r₀ L margin approx res cr
  obtain ⟨ηR,hηR,lower⟩ := positiveRadii_floor r hr hc
  refine ⟨μ,ηR,hμ,hηR,lower,?_⟩
  intro scale hscale y E₀
  refine ⟨scaled_rank seed y.1 (fun i => r i y) (fun i => hr i y),?_⟩
  intro ξ v
  let k : Marks := (y.1,ξ,y.2)
  obtain ⟨Q,hQ⟩ := onto scale hscale k v
  refine ⟨Q,?_⟩
  change indexedOperator (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (lo := lo) (hi := hi) (f := f) (code := code) D raw z sf ds m ρ θ d δ C ε' E.fourier y.1 y.2
    (fun i => ((Nrm y.1).orthogonalProjectionOnto.comp (energyColumnOperator (vals y i))).toLinearMap)
    (fun j => compressPoly D (f := f) y.1 (liftPoly D (f := f) y.1 (E.coefficientsAt scale y.1 y.2 j))) ξ Q=v
  simp only [compress_liftPoly]
  have evaluation := E.coefficient_polynomial_original scale y.1 y.2 ξ Q
  exact (congrArg (fun u : Nrm y.1 => res k Q.val + u) evaluation).trans hQ

/-- Choose a coupling below the requested upper bound and one finite
polynomial for the entire slow slab. After a positive radius is prescribed
at each label, all sufficiently large multipliers give actual good endpoints. -/
theorem choose_prescribed_radii_endpoint_with_solution (hn : 11≤n)
    (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds i)) (hinner : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (d i))
    (href : ContMDiff IM 𝓘(ℝ,Amb) ∞ f) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (full : NativeMainlineWindow (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z m ρ sf θ d ds b g lo hi δ C) (upper : ℝ) (hu : 0<upper) :
    ∃ ε∈Ioo 0 upper, ∃ κ : ℝ, 0<κ ∧
      NativeMainlineGeometry (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
        (code := code) D raw z m ρ sf θ d ds b g lo hi δ C ε κ ∧
      InstalledMixedFrames D raw z sf ds b m ρ θ d lo hi δ C code seed ε ∧
      KernelTransport.ActualKernelComparison b g D raw z m ρ θ d ds δ C code (lo := lo) (hi := hi) ε ∧
      ContMDiff IM 𝓘(ℝ,Fin (D.beforePulse+1) → ℝ) ∞ (terminalSolvedScalars D raw z m ρ θ ds ε) ∧
      (∀ k : Marks, Surjective (originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos)
        (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) D raw z m ρ θ d ds δ C ε k)) ∧
      ∃ endpoint : Endp ε,
        ∀ (r : OldLine n → Slo → ℝ) (hc : ∀ i,Continuous (r i)) (hr : ∀ i y,0<r i y),
          ∃ μ ηR : ℝ, 0<μ ∧ 0<ηR ∧ (∀ i y,ηR<r i y) ∧ ∀ scale≥μ, ∀ y : Slo,
            let p := materialEndpoint (b := b) (D := D) (raw := raw) (z := z) (m := m) (ρ := ρ)
              (sf := sf) (θ := θ) (d := d) (ds := ds) (ε := ε) (δ := δ) (C := C) (code := code)
              (lo := lo) (hi := hi) (f := f) (seed := seed) (e := endpoint) («λ₀» := scale) r hr y
            (p.value,p.poly) ∈ materialGood (n := n) (M := M) (pos := pos) (Nmin := Nmin)
              (lo := lo) (hi := hi) (code := code) (f := f) D raw z m ρ sf θ d ds ε δ C endpoint.fourier y := by
  have basic := NativeMainlineWindow.basic D raw z m ρ sf θ d ds b g lo hi δ C code full
  have held := NativeBasicRankWindow.exact_held D raw z m ρ sf θ d ds b g lo hi δ C code basic
  obtain ⟨a,ha,elect⟩ := elect_prescribed_radii_endpoint (b := b) (D := D) (raw := raw) (z := z)
    (m := m) (ρ := ρ) (sf := sf) (θ := θ) (d := d) (ds := ds) (δ := δ) (C := C) (code := code)
    (lo := lo) (hi := hi) (f := f) (seed := seed) (g := g) hn hf hflag hsite hinner href imm held
  have windowSource := full
  obtain ⟨_,_,window⟩ := windowSource
  obtain ⟨_,_,s,_,hs,_,_,_,_,_,hsolve,_⟩ := window
  obtain ⟨ε,hε,κ,hκ,geometry,_,mixed,kernel⟩ := NativeMainlineWindow.choose_mixed_kernel_complex
    D raw z sf ds b m ρ θ d g lo hi δ C code seed (by omega : 4≤n) hf hinner full
    (min upper (min a s)) (lt_min hu (lt_min ha hs))
  have hin : ε ≤ min a s := hε.2.le.trans (min_le_right _ _)
  have smooth := (hsolve ε (by rw [abs_of_pos hε.1]; exact hin.trans (min_le_right _ _))).1
  exact ⟨ε,⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩,κ,hκ,geometry,mixed,kernel,smooth,geometry.1.1,
    elect ε ⟨hε.1,hin.trans (min_le_left _ _)⟩⟩

#print axioms materialGood_open
#print axioms materialPathDomain_open
#print axioms positiveRadii_floor
#print axioms elect_prescribed_radii_endpoint
#print axioms choose_prescribed_radii_endpoint_with_solution

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

