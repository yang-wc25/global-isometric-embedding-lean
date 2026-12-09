import CriticalEmbedding.Coefficients.NativeProbeRetraction
import CriticalEmbedding.Coefficients.OriginalPrimitiveColumns
import CriticalEmbedding.Stress.QuantitativeKernelSurjectivity

/-! # A uniform epimorphism margin for the enlarged endpoint

Small perturbations are measured on the fixed space of physical probe
values. The codomain projection and the held kernel are taken at the
original point, angle and pulse. The same margin admits a large positive
multiple of any sufficiently close polynomial in the presence of the
true four-harmonic coefficient term.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Matrix Set Filter Function MeasureTheory Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint

open HeldHomotopy KernelTransport FrozenNormal ProbeRetraction Stress

section Uniform

variable {K G F : Type*} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Retain the normal part of the candidate and supply the orthogonal
complement from an independent ambient input. The auxiliary summand
does not contribute to solving an equation in the normal space. -/
def stack (N : Submodule ℝ F) (C : G →L[ℝ] F) (J : G →L[ℝ] G) : (G×F) →L[ℝ] F :=
  (N.starProjection.comp ((C.comp J).comp (ContinuousLinearMap.fst ℝ G F))) +
    ((ContinuousLinearMap.id ℝ F-N.starProjection).comp (ContinuousLinearMap.snd ℝ G F))

theorem stack_onto (N : Submodule ℝ F) (C : G →L[ℝ] F) (J : G →L[ℝ] G)
    (onto : Surjective (N.orthogonalProjectionOnto.comp (C.comp J))) : Surjective (stack N C J) := by
  intro y
  obtain ⟨u,hu⟩ := onto (N.orthogonalProjectionOnto y)
  have eq : N.starProjection (C (J u))=N.starProjection y := congrArg Subtype.val hu
  refine ⟨(u,y),?_⟩
  change N.starProjection (C (J u))+(y-N.starProjection y)=y
  rw [eq]
  abel

theorem unstack (N : Submodule ℝ F) (C : G →L[ℝ] F) (J : G →L[ℝ] G) (y : N)
    (r : G×F) (eq : stack N C J r=(y:F)) : N.orthogonalProjectionOnto (C (J r.1))=y := by
  have h := congrArg N.orthogonalProjectionOnto eq
  change N.orthogonalProjectionOnto (N.starProjection (C (J r.1)) + (r.2-N.starProjection r.2))=N.orthogonalProjectionOnto y at h
  simpa only [map_add,map_sub,Submodule.orthogonalProjectionOnto_starProjection_of_le (le_refl N),
    sub_self,add_zero,N.orthogonalProjectionOnto_mem_subspace_eq_self] using h

/-- Uniform parameter radius and bounded normal solutions for all
varying perturbations, without requiring continuity of the perturbation. -/
theorem uniform_margin (N : K → Submodule ℝ F) (C : K → G →L[ℝ] F) (J : K → G →L[ℝ] G)
    (hN : Continuous (fun k => (N k).starProjection)) (hC : Continuous C) (hJ : Continuous J)
    (onto : ∀ k, Surjective ((N k).orthogonalProjectionOnto.comp ((C k).comp (J k)))) :
    ∃ δ L : ℝ, 0<δ ∧ 0<L ∧ ∀ (A : K → G →L[ℝ] F), (∀ k, ‖A k-C k‖<δ) →
      ∀ k (y : N k), ∃ u : G, (N k).orthogonalProjectionOnto (A k (J k u))=y ∧ ‖u‖≤L*‖y‖ := by
  let Op := G →L[ℝ] F
  let S (z : Op × K) := stack (N z.2) (C z.2+z.1) (J z.2)
  have smooth : Continuous S := by
    have n : Continuous (fun z : Op × K => (N z.2).starProjection) := hN.comp continuous_snd
    have cj : Continuous (fun z : Op × K => (C z.2+z.1).comp (J z.2)) :=
      ((hC.comp continuous_snd).add continuous_fst).clm_comp (hJ.comp continuous_snd)
    exact (n.clm_comp (cj.clm_comp continuous_const)).add ((continuous_const.sub n).clm_comp continuous_const)
  have base (k : K) : Surjective (S (0,k)) := by
    simpa only [S,add_zero] using stack_onto (N k) (C k) (J k) (onto k)
  obtain ⟨L,hL,h⟩ := exists_uniform_preimage_bound_of_compact_marks S 0 (fun k => smooth.continuousAt) base
  obtain ⟨δ,hδ,ball⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ,L,hδ,hL,?_⟩
  intro A small k y
  have inside : A k-C k ∈ Metric.ball (0:Op) δ := by simpa only [Metric.mem_ball,dist_zero_right] using small k
  obtain ⟨r,hr,hn⟩ := ball inside k (y:F)
  have eq : C k+(A k-C k)=A k := by abel
  change stack (N k) (C k+(A k-C k)) (J k) r=(y:F) at hr
  rw [eq] at hr
  exact ⟨r.1,unstack (N k) (A k) (J k) y r hr,(norm_fst_le r).trans hn⟩

/-- A bounded error term is absorbed by a single positive scalar,
uniformly over the entire family of marks. -/
theorem large_scale {C P : K → G →L[ℝ] F} (R : K → G →L[ℝ] F)
    (δ : ℝ) (hd : 0<δ) (near : ∀ k, ‖P k-C k‖<δ/2) (bounded : Continuous R) :
    ∃ «λ₀» : ℝ, 0<«λ₀» ∧ ∀ «λ»≥«λ₀», 0<«λ» ∧ ∀ k, ‖(P k+«λ»⁻¹ • R k)-C k‖<δ := by
  obtain ⟨B,cap⟩ := isCompact_univ.exists_bound_of_continuousOn bounded.continuousOn
  let b := max B 0+1
  have hb : 0<b := by dsimp [b]; linarith [le_max_right B (0:ℝ)]
  refine ⟨2*b/δ,div_pos (by positivity) hd,?_⟩
  intro scale hscale
  have hp : 0<scale := (div_pos (by positivity : 0<2*b) hd).trans_le hscale
  refine ⟨hp,?_⟩
  intro k
  have bound : ‖R k‖≤b := (cap k (mem_univ k)).trans (by dsimp [b]; linarith [le_max_left B (0:ℝ)])
  have fee : scale⁻¹*‖R k‖≤δ/2 := by
    rw [← div_eq_inv_mul,div_le_iff₀ hp]
    have paid := (div_le_iff₀ hd).mp hscale
    linarith
  calc
    ‖(P k+scale⁻¹ • R k)-C k‖ = ‖(P k-C k)+scale⁻¹ • R k‖ := by congr 1; abel
    _ ≤ ‖P k-C k‖+‖scale⁻¹ • R k‖ := norm_add_le _ _
    _ < δ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]; linarith [near k]

end Uniform

open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.BaselineBlocks Incidence.FundedBaseline Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Continuation Installation
  Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped AtlasParameterInstances

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)
private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {n : ℕ} {pos : 0<n}

local notation "Old" => VectorBundleCore.Fiber (stressBundleCore I M)
local notation "S" => SymmetricSquare E
local notation "Y" => StressCoordinateModel n
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup S)
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ S)
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ S)

variable (b : Module.Basis (Fin n) ℝ E) (D : NativeInventory I M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ε : ℝ) {lo hi : ℝ}
  (f : M → ReferenceAmbient n) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

local notation "G" => (Probe D.atlas → ℝ)
local notation "Amb" => ReferenceAmbient n
local notation "Marks" => PaidMark n M lo hi
local notation "Lifts" => HeldChartMark E (n/20)
local notation "Values" => (Fin (D.beforePulse+1) → ℝ)
local notation "Nrm" => normalSpace (I := I) f
local notation "Hold" => originalIntegerHeld D raw z m ρ θ d ds δ C code ε
local notation "axis" => fundedTorusAxis n
local notation "layout" => CoupledQuint.measuring pos D.name
  (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n))) (paidSiteColor (n := n))
local notation "base" => fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
local notation "Sols" => solvedScalarFamily layout ds base ε
local notation "Proj" => heldProjection D raw z m ρ θ d ds δ C code ε g
local notation "KP" => kernelProbe D raw z m ρ θ d ds δ C code ε g

/-- Restrict one fixed-space trial operator at the actual held kernel,
then return its value in the actual normal fiber. -/
def trial (A : Marks → G →L[ℝ] Amb) (k : Marks) : (Hold k).ker →L[ℝ] Nrm k.1 :=
  (Nrm k.1).orthogonalProjectionOnto.comp ((A k).comp ((originalProbes D.atlas k.1).comp (Hold k).ker.subtypeL))

local notation "Test" => trial D raw z m ρ θ d ds δ C code ε f

theorem trial_shadow (R : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1) (k : Marks) (w : (Hold k).ker) :
    Test (shadow D f R) k w=R k w := by
  change (Nrm k.1).orthogonalProjectionOnto (shadow D f R k (originalProbes D.atlas k.1 w))=_
  rw [shadow_probes,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The positive uniform radius is expressed in the one fixed norm on
the probe operators. All the bounded solves restrict to true stresses
with every held reading zero. -/
def Margin (A : Marks → G →L[ℝ] Amb) (r L : ℝ) : Prop :=
  0<r ∧ 0<L ∧ ∀ (T : Marks → G →L[ℝ] Amb), (∀ k, ‖T k-A k‖<r) → ∀ (k : Marks) (y : Nrm k.1),
    ∃ u : G, ‖u‖≤L*‖y‖ ∧ ∃ Q : (Hold k).ker, (Q:Old k.1)=Proj k (ProbeRetraction.original D k.1 u) ∧ Test T k Q=y

local notation "Radius" => Margin D raw z m ρ θ d ds δ C code ε f g

theorem original_margin [BoundarylessManifold I M] (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d j)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols)
    (hmap : ContMDiff I 𝓘(ℝ,Amb) ∞ f) (inj : ∀ x, Injective (mfderiv I 𝓘(ℝ,Amb) f x))
    (onto : ∀ k : Marks, Surjective (Hold k))
    (R : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1) (A : M → Lifts → Y →L[ℝ] Amb)
    (full : ∀ k : Marks, Surjective ((R k).comp (Hold k).ker.subtypeL))
    (smooth : ∀ (c : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi), ContDiffAt ℝ ∞ (A c) (extChartAt I c c,v,s.val))
    (agree : ∀ (c x : M) (hx : x∈(extChartAt I c).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y),
      A c (extChartAt I c x,v,s.val) Q=(R (x,(fun i => (v i:Real.Angle)),s) (originalStressFrame b c x hx Q):Amb)) :
    ∃ r L, Radius (shadow D f R) r L := by
  let N (k : Marks) := Nrm k.1
  let A₀ := shadow D f R
  have hN : Continuous (fun k : Marks => (N k).starProjection) :=
    (smooth_immersion_normal_projection (I := I) f hmap inj).continuous.comp continuous_fst
  have baseOnto (k : Marks) : Surjective ((N k).orthogonalProjectionOnto.comp ((A₀ k).comp (KP k))) := by
    intro y
    obtain ⟨w,hw⟩ := full k y
    refine ⟨originalProbes D.atlas k.1 w,?_⟩
    change (N k).orthogonalProjectionOnto (shadow D f R k (KP k (originalProbes D.atlas k.1 w)))=y
    rw [kernelProbe_fixes D raw z m ρ θ d ds δ C code ε g k w,shadow_probes,
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact hw
  obtain ⟨r,L,hr,hL,work⟩ := uniform_margin N A₀ KP hN (shadow_continuous b D f R A smooth agree)
    (kernelProbe_continuous b D raw z m ρ θ d ds δ C code ε g hf hd hs onto) baseOnto
  refine ⟨r,L,hr,hL,?_⟩
  intro T near k y
  obtain ⟨u,hit,bound⟩ := work T near k y
  let Q := Proj k (ProbeRetraction.original D k.1 u)
  have hQ : Hold k Q=0 := (heldProjection_spec D raw z m ρ θ d ds δ C code ε g k (onto k) _).1
  exact ⟨u,bound,⟨Q,hQ⟩,rfl,hit⟩

/-- Transfer the common margin to a large multiple of a near polynomial
plus any continuous normal term. The added term uses the original
unnormalized stresses and retains its original coefficient. -/
theorem large_multiple (A P : Marks → G →L[ℝ] Amb) (r L : ℝ) (margin : Radius A r L)
    (near : ∀ k, ‖P k-A k‖<r/2) (R : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1)
    (bounded : Continuous (shadow D f R)) :
    ∃ a : ℝ, 0<a ∧ ∀ «λ»≥a, ∀ k : Marks,
      Surjective ((R k).comp (Hold k).ker.subtypeL + «λ» • Test P k) := by
  obtain ⟨a,ha,paid⟩ := large_scale (shadow D f R) r margin.1 near bounded
  refine ⟨a,ha,?_⟩
  intro scale hscale k target
  obtain ⟨positive,nearby⟩ := paid scale hscale
  let T (j : Marks) := P j + scale⁻¹ • shadow D f R j
  obtain ⟨_,_,Q,_,hit⟩ := margin.2.2 T nearby k (scale⁻¹ • target)
  have eq : Test T k Q=Test P k Q+scale⁻¹ • R k Q := by
    change (Nrm k.1).orthogonalProjectionOnto
      (P k (originalProbes D.atlas k.1 Q)+scale⁻¹ • shadow D f R k (originalProbes D.atlas k.1 Q))=_
    rw [map_add,map_smul,shadow_probes,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] <;> rfl
  rw [eq] at hit
  refine ⟨Q,?_⟩
  have scaled := congrArg (fun u : Nrm k.1 => scale • u) hit
  change R k Q + scale • Test P k Q = target
  simp only [smul_add,smul_smul,mul_inv_cancel₀ positive.ne',one_smul] at scaled
  exact (add_comm _ _).trans scaled

/-- Take the actual enlarged moving section from the common paid
coupling window. Its shadow and the uniform radius are chosen together. -/
theorem paid_margin [BoundarylessManifold I M] (sf : OldLine n → M → ℝ) (large : 4≤n)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i)) (hd : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d j))
    (hmap : ContMDiff I 𝓘(ℝ,Amb) ∞ f) (inj : ∀ x, Injective (mfderiv I 𝓘(ℝ,Amb) f x))
    (win : NativeExactHeldWindow D raw z m ρ sf θ d ds b g lo hi δ C code) :
    ∃ a : ℝ, 0<a ∧ ∀ ε∈Ioc 0 a,
      ∃ (R : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1) (A : M → Lifts → Y →L[ℝ] Amb) (r L : ℝ),
        Continuous (shadow D f R) ∧ (∀ c v (s : Icc lo hi), ContDiffAt ℝ ∞ (A c) (extChartAt I c c,v,s.val)) ∧
        (∀ (c x : M) (hx : x∈(extChartAt I c).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y),
          A c (extChartAt I c x,v,s.val) Q=(R (x,(fun i => (v i:Real.Angle)),s) (originalStressFrame b c x hx Q):Amb)) ∧
        Margin D raw z m ρ θ d ds δ C code ε f g (shadow D f R) r L := by
  obtain ⟨a,ha,epi⟩ := original_normal_epimorphism b D raw z m ρ θ d ds δ C code f g sf large hf hd hmap inj win
  obtain ⟨_,_,a₀,_,ha₀,_,_,_,_,_,works,paid⟩ := win
  refine ⟨min a a₀,lt_min ha ha₀,?_⟩
  intro e he
  have h₀ : e∈Ioc 0 a₀ := ⟨he.1,he.2.trans (min_le_right _ _)⟩
  obtain ⟨P,t,N,T,full,smooth,agree⟩ := epi e ⟨he.1,he.2.trans (min_le_left _ _)⟩
  let R : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1 :=
    movingRead (lo := lo) (hi := hi) D raw z m ρ θ d ds δ C code e f g P t N T
  let A (c : M) : Lifts → Y →L[ℝ] Amb := chartRead b D raw z m ρ θ d ds δ C code e f g c lo P t N T
  have onto (k : Marks) := ((paid e h₀).2.2.2 k).1.1
  have hs := (works e (by rw [abs_of_pos he.1]; exact h₀.2)).1
  obtain ⟨r,L,margin⟩ := original_margin b D raw z m ρ θ d ds δ C code e f g hf hd hs hmap inj onto R A full smooth agree
  exact ⟨R,A,r,L,shadow_continuous b D f R A smooth agree,smooth,agree,margin⟩

#print axioms uniform_margin
#print axioms large_multiple
#print axioms paid_margin

end CriticalEmbedding.Coefficients.FlagStarRows.EnlargedEndpoint

