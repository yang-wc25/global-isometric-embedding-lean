import CriticalEmbedding.Coefficients.NativeFrozenNormalEpi

/-! # Finite physical probes as coordinates for moving stress operators

The left inverse of the probe reading solves a positive definite system
on the stress and its dual. The only scalar product in that system is
on the fixed space of probe values. Changing the stress frame preserves
the equations and their unique solution.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Bundle Set Filter Function MeasureTheory Manifold GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction

open HeldHomotopy KernelTransport FrozenNormal Continuation

section Linear

variable {V V' G Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Pull a functional back from the fixed reading space. -/
def pull (B : V →L[ℝ] G) : (G →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ V G ℝ).flip B

def gram (J : G →L[ℝ] G →L[ℝ] ℝ) (B : V →L[ℝ] G) : V →L[ℝ] V →L[ℝ] ℝ :=
  (pull B).comp (J.comp B)

theorem gram_invertible (J : G →L[ℝ] G →L[ℝ] ℝ) (pos : ∀ u : G, u≠0 → 0<J u u)
    (B : V →L[ℝ] G) (inj : Injective B) : (gram J B).IsInvertible := by
  let A := gram J B
  have hi : Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.eq_bot_iff.mpr
    intro u hu
    by_contra h
    have n : B u≠0 := fun eq => h (inj (eq.trans (map_zero B).symm))
    have hz : A u=0 := hu
    exact (pos (B u) n).ne' (DFunLike.congr_fun hz u)
  have dims : Module.finrank ℝ V=Module.finrank ℝ (V →L[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm.trans
      (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).finrank_eq
  let e := (LinearEquiv.ofBijective A.toLinearMap ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mp hi⟩).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

/-- The unique least-squares stress for the target probe values. -/
def retract (J : G →L[ℝ] G →L[ℝ] ℝ) (B : V →L[ℝ] G) : G →L[ℝ] V :=
  (gram J B).inverse.comp ((pull B).comp J)

theorem retract_spec (J : G →L[ℝ] G →L[ℝ] ℝ) (pos : ∀ u : G, u≠0 → 0<J u u)
    (B : V →L[ℝ] G) (inj : Injective B) (v : G) (w : V) :
    J (B (retract J B v)) (B w)=J v (B w) :=
  DFunLike.congr_fun ((gram_invertible J pos B inj).self_apply_inverse (pull B (J v))) w

theorem retract_left (J : G →L[ℝ] G →L[ℝ] ℝ) (pos : ∀ u : G, u≠0 → 0<J u u)
    (B : V →L[ℝ] G) (inj : Injective B) (w : V) : retract J B (B w)=w :=
  (gram_invertible J pos B inj).inverse_apply_self w

theorem retract_natural (J : G →L[ℝ] G →L[ℝ] ℝ) (pos : ∀ u : G, u≠0 → 0<J u u)
    (B : V →L[ℝ] G) (B' : V' →L[ℝ] G) (frame : V' ≃L[ℝ] V) (link : ∀ w, B' w=B (frame w))
    (inj : Injective B) (v : G) : frame (retract J B' v)=retract J B v := by
  have inj' : Injective B' := fun w u h => frame.injective (inj ((link w).symm.trans (h.trans (link u))))
  have same : gram J B (frame (retract J B' v))=gram J B (retract J B v) := by
    ext w
    obtain ⟨u,rfl⟩ := frame.surjective w
    change J (B (frame (retract J B' v))) (B (frame u))=J (B (retract J B v)) (B (frame u))
    rw [retract_spec J pos B inj v (frame u),← link (retract J B' v),← link u,retract_spec J pos B' inj]
  have inv := gram_invertible J pos B inj
  exact (inv.inverse_apply_self _).symm.trans ((congrArg (gram J B).inverse same).trans (inv.inverse_apply_self _))

theorem retract_smoothAt (J : G →L[ℝ] G →L[ℝ] ℝ) (pos : ∀ u : G, u≠0 → 0<J u u)
    (B : Z → V →L[ℝ] G) (z : Z) (smooth : ContDiffAt ℝ ∞ B z) (inj : Injective (B z)) :
    ContDiffAt ℝ ∞ (fun x => retract J (B x)) z := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  have ht : ContDiffAt ℝ ∞ (fun x => pull (B x)) z :=
    (ContinuousLinearMap.compL ℝ V G ℝ).flip.contDiff.contDiffAt.comp z smooth
  have hg : ContDiffAt ℝ ∞ (fun x => gram J (B x)) z := ht.clm_comp (contDiffAt_const.clm_comp smooth)
  exact ((gram_invertible J pos (B z) inj).contDiffAt_map_inverse.comp z hg).clm_comp
    (ht.clm_comp contDiffAt_const)

variable (ι : Type*) [Fintype ι]

/-- The Euclidean pairing of the fixed finite ordered measurements.
The function space may retain its usual operator sup norm. -/
def pairing : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i : ι, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)

theorem pairing_eq (v w : ι → ℝ) : pairing ι v w=∑ i, v i*w i := by
  simp [pairing,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smulRight_apply]

theorem pairing_pos (v : ι → ℝ) (hn : v≠0) : 0<pairing ι v v := by
  obtain ⟨i,hi⟩ : ∃ i, v i≠0 := by
    by_contra! h
    exact hn (funext h)
  rw [pairing_eq]
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,Finset.mem_univ i,mul_self_pos.mpr hi⟩

end Linear

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule

private local instance relationsClosed {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : IsClosed (symmetricSquareRelations U : Set (U ⊗[ℝ] U)) :=
  Submodule.closed_of_finiteDimensional _
private local instance squareNorm {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] : NormedAddCommGroup (SymmetricSquare U) :=
  Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations U)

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

open scoped AtlasParameterInstances
variable (b : Module.Basis (Fin n) ℝ E) (D : NativeInventory I M n pos)
local notation "G" => (Probe D.atlas → ℝ)

/-- A global left inverse to the physical probe vector, with values in
the genuine stress fiber. It fixes the representation of every stress. -/
def original (x : M) : G →L[ℝ] Old x :=
  retract (pairing _) (originalProbes D.atlas x)

theorem original_left (x : M) (Q : Old x) : original D x (originalProbes D.atlas x Q)=Q :=
  retract_left (pairing _) (pairing_pos _) _ (originalProbes_injective D.atlas x) Q

def displayed (c : M) (y : E) : G →L[ℝ] Y :=
  retract (pairing _) (chartProbes D.atlas b c y)

theorem displayed_original (c x : M) (hx : x∈(extChartAt I c).source) (v : G) :
    originalStressFrame b c x hx (displayed b D c (extChartAt I c x) v)=original D x v :=
  retract_natural (pairing _) (pairing_pos _) _ _ (originalStressFrame b c x hx)
    (chartProbes_original D.atlas b c x hx) (originalProbes_injective D.atlas x) v

theorem displayed_smoothAt (c : M) (y : E) (hy : y∈(extChartAt I c).target) :
    ContDiffAt ℝ ∞ (displayed b D c) y :=
  retract_smoothAt (pairing _) (pairing_pos _) _ _ ((chartProbes_smooth D.atlas b c).contDiffAt
    ((isOpen_extChartAt_target (I := I) c).mem_nhds hy)) (chartProbes_injective D.atlas b c y hy)

section Descent

variable {X : Type*} [TopologicalSpace X] {lo hi : ℝ}
local notation "Marks" => PaidMark n M lo hi
local notation "K" => LiftedMark n M lo hi
local notation "Lifts" => HeldChartMark E (n/20)

/-- Local coordinate representatives of a fixed-space operator descend
through all torus cuts. Only a compact angle box is used in the descent. -/
theorem continuous_of_chart (F : Marks → X) (charts : M → Lifts → X)
    (smooth : ∀ (c : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi),
      ContinuousAt (charts c) (extChartAt I c c,v,s.val))
    (equal : ∀ (c x : M), x∈(extChartAt I c).source → ∀ (v : Fin (n/20) → ℝ) (s : Icc lo hi),
      charts c (extChartAt I c x,v,s.val)=F (x,(fun i => (v i:Real.Angle)),s)) : Continuous F := by
  let π : K → Marks := toMark
  have angle : Continuous (fun k : K => fun i => (((k.2.1 i:ℝ)):Real.Angle)) :=
    continuous_pi fun i => Real.Angle.continuous_coe.comp
      (continuous_subtype_val.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
  have hπ : Continuous π := continuous_fst.prodMk (angle.prodMk (continuous_snd.comp continuous_snd))
  apply (Topology.IsQuotientMap.of_surjective_continuous (toMark_surjective (n := n) (M := M) (lo := lo) (hi := hi)) hπ).continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro k
  let c := k.1
  let co (q : K) : Lifts := (extChartAt I c q.1,(fun i => (q.2.1 i:ℝ)),q.2.2.val)
  have hsrc := mem_extChartAt_source (I := I) c
  have hmat := ((continuousOn_extChartAt (I := I) c).continuousAt ((isOpen_extChartAt_source c).mem_nhds hsrc)).comp k continuousAt_fst
  have hv : Continuous (fun q : K => fun i => (q.2.1 i:ℝ)) := continuous_pi fun i =>
    continuous_subtype_val.comp ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  have hco : ContinuousAt co k := hmat.prodMk (hv.continuousAt.prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousAt))
  apply ((smooth c _ k.2.2).comp k hco).congr_of_eventuallyEq
  have mem : ∀ᶠ q : K in 𝓝 k, q.1∈(extChartAt I c).source :=
    ((isOpen_extChartAt_source (I := I) c).preimage continuous_fst).mem_nhds hsrc
  filter_upwards [mem] with q hq
  exact (equal c q.1 hq _ q.2.2).symm

end Descent

open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.BaselineBlocks Incidence.FundedBaseline Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation
  Installation.ElectedHarmonics Installation.MasterSeparationWindow

variable {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
  (code : Fin ((D.beforePulse+1)*colors n) → ℝ) (ε : ℝ) {lo hi : ℝ}
  (f : M → ReferenceAmbient n) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))

local notation "H₀" => ReferenceAmbient n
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
local notation "CP" => chartProjection b D raw z m ρ θ d ds δ C code ε g

/-- An endomorphism on the single fixed probe space whose range encodes
exactly the current kernel. In particular every kernel stress is
represented by its own probe vector. -/
def kernelProbe (k : Marks) : G →L[ℝ] G :=
  (originalProbes D.atlas k.1).comp ((Proj k).comp (original D k.1))

local notation "KP" => kernelProbe D raw z m ρ θ d ds δ C code ε g

theorem kernelProbe_fixes (k : Marks) (w : (Hold k).ker) :
    KP k (originalProbes D.atlas k.1 w)=originalProbes D.atlas k.1 w := by
  change originalProbes D.atlas k.1 (Proj k (original D k.1 (originalProbes D.atlas k.1 w)))=_
  rw [original_left,heldProjection_fixed D raw z m ρ θ d ds δ C code ε g k w w.property]

theorem kernelProbe_continuous (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (hd : ∀ j, ContMDiff I 𝓘(ℝ,ℝ) ∞ (d j)) (hs : ContMDiff I 𝓘(ℝ,Values) ∞ Sols)
    (onto : ∀ k : Marks, Surjective (Hold k)) : Continuous (KP (lo := lo) (hi := hi)) := by
  let chart (c : M) (y : Lifts) := (chartProbes D.atlas b c y.1).comp ((CP c y).comp (displayed b D c y.1))
  apply continuous_of_chart (I := I) _ chart
  · intro c v s
    let y : Lifts := (extChartAt I c c,v,s.val)
    have mem := (extChartAt I c).map_source (mem_extChartAt_source (I := I) c)
    have hp := ((chartProbes_smooth D.atlas b c).contDiffAt
      ((isOpen_extChartAt_target (I := I) c).mem_nhds mem)).comp y contDiffAt_fst
    exact (hp.clm_comp ((chartProjection_smooth b D raw z m ρ θ d ds δ C code ε g hf hd hs onto c v s).clm_comp
      ((displayed_smoothAt b D c _ mem).comp y contDiffAt_fst))).continuousAt
  · intro c x hx v s
    ext u
    let y : Lifts := (extChartAt I c x,v,s.val)
    let k : Marks := (x,(fun i => (v i:Real.Angle)),s)
    let a := displayed b D c y.1 u
    change chartProbes D.atlas b c y.1 (CP c y a)=originalProbes D.atlas x (Proj k (original D x u))
    rw [chartProbes_original D.atlas b c x hx,
      chartProjection_original b D raw z m ρ θ d ds δ C code ε g hf hs onto,
      displayed_original b D c x hx u]

/-- The enlarged normal map as a field of operators between fixed
finite spaces. Composing with the actual probes recovers it exactly. -/
def shadow (F : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1) (k : Marks) : G →L[ℝ] H₀ :=
  (Nrm k.1).subtypeL.comp ((F k).comp (original D k.1))

theorem shadow_probes (F : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1) (k : Marks) (Q : Old k.1) :
    shadow D f F k (originalProbes D.atlas k.1 Q)=(F k Q:H₀) := by
  change (F k (original D k.1 (originalProbes D.atlas k.1 Q)):H₀)=_
  rw [original_left]

theorem shadow_charts (F : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1) (A : M → Lifts → Y →L[ℝ] H₀)
    (agree : ∀ (c x : M) (hx : x∈(extChartAt I c).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y),
      A c (extChartAt I c x,v,s.val) Q=(F (x,(fun i => (v i:Real.Angle)),s) (originalStressFrame b c x hx Q):H₀))
    (c x : M) (hx : x∈(extChartAt I c).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi) :
    (A c (extChartAt I c x,v,s.val)).comp (displayed b D c (extChartAt I c x)) =
      shadow D f F (x,(fun i => (v i:Real.Angle)),s) := by
  ext a
  change A c _ (displayed b D c (extChartAt I c x) a)=_
  rw [agree,displayed_original b D c x hx]

theorem shadow_continuous (F : ∀ k : Marks, Old k.1 →L[ℝ] Nrm k.1) (A : M → Lifts → Y →L[ℝ] H₀)
    (smooth : ∀ (c : M) (v : Fin (n/20) → ℝ) (s : Icc lo hi),
      ContDiffAt ℝ ∞ (A c) (extChartAt I c c,v,s.val))
    (agree : ∀ (c x : M) (hx : x∈(extChartAt I c).source) (v : Fin (n/20) → ℝ) (s : Icc lo hi) (Q : Y),
      A c (extChartAt I c x,v,s.val) Q=(F (x,(fun i => (v i:Real.Angle)),s) (originalStressFrame b c x hx Q):H₀)) :
    Continuous (shadow D f F) := by
  apply continuous_of_chart (I := I) _ (fun c y => (A c y).comp (displayed b D c y.1))
  · intro c v s
    let y : Lifts := (extChartAt I c c,v,s.val)
    have mem := (extChartAt I c).map_source (mem_extChartAt_source (I := I) c)
    exact ((smooth c v s).clm_comp ((displayed_smoothAt b D c _ mem).comp y contDiffAt_fst)).continuousAt
  · exact shadow_charts b D f F A agree

#print axioms retract_natural
#print axioms original_left
#print axioms kernelProbe_continuous
#print axioms shadow_continuous

end CriticalEmbedding.Coefficients.FlagStarRows.ProbeRetraction
