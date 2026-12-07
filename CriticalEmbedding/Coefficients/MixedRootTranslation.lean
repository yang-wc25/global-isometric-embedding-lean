import CriticalEmbedding.Coefficients.TwoRootTranslation

/-! Angular critical directions of the actual moving held kernel. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper CriticalEmbedding.Phase1 Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding
open GlobalEmbedding.Paper.SymmetricSquareNorms
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace BigOperators Classical AtlasParameterInstances TensorProduct Bundle

attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relationsClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsClosed (symmetricSquareRelations E : Set (E ⊗[ℝ] E)) := Submodule.closed_of_finiteDimensional _
private local instance squareNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    NormedAddCommGroup (SymmetricSquare E) := Submodule.Quotient.normedAddCommGroup (symmetricSquareRelations E)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}
local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Old" => VectorBundleCore.Fiber (stressBundleCore Iₘ M)
local notation "Ang" => (Fin (n/20) → ℝ)
local notation "Frm" => (Fin (2*n-1) → ℝ)
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "Par" => NormalCoefficientParameters n
local notation "Nrm" => normalSpace (I := Iₘ) f
private local instance originalNorm (x : M) : NormedAddCommGroup (Old x) :=
  inferInstanceAs (NormedAddCommGroup (SymmetricSquare (CriticalEmbedding.E n)))
private local instance originalSpace (x : M) : NormedSpace ℝ (Old x) :=
  inferInstanceAs (NormedSpace ℝ (SymmetricSquare (CriticalEmbedding.E n)))

local instance : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
local instance (n : ℕ) : Fintype (RetainedPlanePoint n) := Fintype.ofFinite _
local instance (n : ℕ) (pos : 0<n) : Fintype (RetainedFlag (RetainedPlanePoint n) (oldRetainedLines n pos)) :=
  Fintype.ofFinite _

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (D : NativeInventory Iₘ M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric Iₘ ∞ (CriticalEmbedding.E n) (TangentSpace Iₘ : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

variable (x : M) (pulse : Icc lo hi) {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] Par)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

local notation "Compression" => fixedSlowCompression seed x D raw z m ρ sf θ d ds b lo hi ε δ C code pulse

/-- The joint velocity is tested on differentiable curves in the actual
kernel; the kernel membership only needs to hold near the marked time. -/
def heldRootDirection (a : Par) (u du : Ang×Nrm x) : Prop :=
  let y : Host := (extChartAt Iₘ x x,u.1,pulse.val)
  let line := kernelFrameAngleLine y du.1
  let ζ := fun j => (u.1 j : Real.Angle)
  let H := nativeIntegerHeldChart b x D raw z m ρ θ d ds δ C code ε
  ∀ q : ℝ → StressCoordinateModel n, DifferentiableAt ℝ q 0 →
    (∀ᶠ t in 𝓝 (0 : ℝ),q t∈(H (line t)).ker) →
    deriv (fun t => ∑ i,chartOptionalRow D raw z sf ds b x i (line t) (q t) *
      inner ℝ (u.2+t•du.2) (seed.parameterNormal x (a i)
        (integerEnergyValue z.oldRows (torusLine ζ du.1 t) i))) 0=0

theorem fixedMarkProfile_mark_derivative (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (a : Par)
    (row : ℝ → OldLine n → Module.Dual ℝ Frm) (dr : OldLine n → Module.Dual ℝ Frm)
    (l dl : Nrm x) (ζ : Fin (n/20) → Real.Angle) (ω : Ang)
    (hr : ∀ i w,HasDerivAt (fun t => row t i w) (dr i w) 0) :
    HasDerivAt (fun t : ℝ => fixedMarkProfile seed x a (row t) (l+t•dl) (integerEnergyValue A (torusLine ζ ω t)))
      (mixedMarkProfile seed x A a (row 0) dr l dl ζ ω) 0 := by
  have hl : HasDerivAt (fun t : ℝ => l+t•dl) dl 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const dl).const_add l
  apply hasDerivAt_pi.mpr
  intro j
  let w := (Pi.single j 1 : Frm)
  let B (i) := seed.parameterNormal x (a i)
  have de (i) := (B i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (integerEnergyValue_hasDerivAt A ζ ω i)
  have h (i) := (hr i w).mul (hl.inner ℝ (de i))
  change HasDerivAt (fun t => ∑ i,row t i w * inner ℝ (l+t•dl) (B i (integerEnergyValue A (torusLine ζ ω t) i))) _ 0
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i) using 1
  simp only [mixedMarkProfile,Pi.add_apply,fixedMarkProfile,dualEntries_apply,scalarIncidenceVariation_apply,
    zero_smul,add_zero,torusLine_zero,Finset.sum_add_distrib,mul_add,B,w]
  ring_nf <;> abel

/-- In a smooth held frame the coordinate derivative is the actual
three-term derivative of the same physical readings. -/
theorem heldRootDirection.frame_zero {a : Par} {u du : Ang×Nrm x}
    (dir : heldRootDirection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a u du)
    (U : Set Host) (ho : IsOpen U) (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
    (hs : ∀ i,ContDiffOn ℝ ∞ (fr i) U)
    (hy : (extChartAt Iₘ x x,u.1,pulse.val)∈U)
    (ker : ∀ y∈U,Submodule.span ℝ (range fun i => fr i y)=(nativeIntegerHeldChart b x D raw z m ρ θ d ds δ C code ε y).ker)
    (hr : ∀ i,ContDiffOn ℝ ∞ (frameOptionalRow D raw z sf ds b x fr i) U) :
    let y : Host := (extChartAt Iₘ x x,u.1,pulse.val)
    let R := frameOptionalRow D raw z sf ds b x fr
    mixedMarkProfile seed x z.oldRows a (fun i => (R i y).toLinearMap)
      (fun i => (fderiv ℝ (R i) y (0,du.1,0)).toLinearMap)
      u.2 du.2 (fun j => (u.1 j : Real.Angle)) du.1=0 := by
  intro y R
  let line := kernelFrameAngleLine y du.1
  have hd : HasDerivAt line (0,du.1,0) 0 := by
    simpa only [line,kernelFrameAngleLine,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (0,du.1,0 : Host)).const_add y
  have h0 : line 0=y := kernelFrameAngleLine_zero _ _
  have near : ∀ᶠ t in 𝓝 (0:ℝ),line t∈U := hd.continuousAt (by rw [h0]; exact ho.mem_nhds hy)
  let rd (i : OldLine n) := (fderiv ℝ (R i) y (0,du.1,0)).toLinearMap
  let row (t : ℝ) (i : OldLine n) := (R i (line t)).toLinearMap
  let ζ := fun j => (u.1 j : Real.Angle)
  have ray := fixedMarkProfile_mark_derivative seed x z.oldRows a row rd u.2 du.2 ζ du.1
    (kernelFrameAngleLine_optional_derivative ho y hy du.1 R hr)
  funext j
  let w := (Pi.single j 1 : Frm)
  let q (t : ℝ) := ∑ i,w i • fr i (line t)
  have dq : DifferentiableAt ℝ q 0 := by
    apply DifferentiableAt.fun_sum
    intro i _
    have hfr := ((hs i).contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp)
    have hfr' : DifferentiableAt ℝ (fr i) (line 0) := by rw [h0]; exact hfr
    exact (hfr'.comp 0 hd.differentiableAt).const_smul _
  have hk : ∀ᶠ t in 𝓝 (0:ℝ),q t∈(nativeIntegerHeldChart b x D raw z m ρ θ d ds δ C code ε (line t)).ker := by
    filter_upwards [near] with t ht
    rw [← ker _ ht]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have hz := dir q dq hk
  have obs := (hasDerivAt_pi.mp ray j).deriv
  have eq (t : ℝ) : fixedMarkProfile seed x a (row t) (u.2+t•du.2) (integerEnergyValue z.oldRows (torusLine ζ du.1 t)) j=
      ∑ i,chartOptionalRow D raw z sf ds b x i (line t) (q t) *
        inner ℝ (u.2+t•du.2) (seed.parameterNormal x (a i) (integerEnergyValue z.oldRows (torusLine ζ du.1 t) i)) := by
    simp only [fixedMarkProfile,dualEntries_apply,scalarIncidenceVariation_apply,row,R,frameOptionalRow,rowInFrame_apply,q,w]
  simp_rw [eq] at obs
  simpa only [row,h0] using obs.symm.trans hz

/-- The velocity of the integer Fourier row is smooth in both the lifted
angle and its velocity. Identify it by differentiating the actual value. -/
theorem integerEnergyVelocity_lift_smooth (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (i : OldLine n) :
    ContDiff ℝ ∞ (fun u : Ang×Ang => integerEnergyVelocity A (fun j => (u.1 j : Real.Angle)) u.2 i) := by
  let e (v : Ang) := integerEnergyValue A (fun j => (v j : Real.Angle)) i
  have he : ContDiff ℝ ∞ e := integerEnergyValue_lift_smooth A i
  have df : ContDiff ℝ ∞ (fderiv ℝ e) :=
    contDiffOn_univ.mp (he.contDiffOn.fderiv_of_isOpen isOpen_univ (by simp))
  have eq (u : Ang×Ang) : fderiv ℝ e u.1 u.2=integerEnergyVelocity A (fun j => (u.1 j : Real.Angle)) u.2 i := by
    let line (t : ℝ) := u.1+t•u.2
    have dl : HasDerivAt line u.2 0 := by
      simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const u.2).const_add u.1
    have h : HasFDerivAt e (fderiv ℝ e u.1) (line 0) := by
      simpa only [line,zero_smul,add_zero] using (he.differentiable (by simp) u.1).hasFDerivAt
    have angle (t : ℝ) : (fun j => ((line t j : ℝ) : Real.Angle))=torusLine (fun j => (u.1 j : Real.Angle)) u.2 t :=
      funext fun j => Real.Angle.coe_add _ _
    have phys : HasDerivAt (fun t => e (line t)) (integerEnergyVelocity A (fun j => (u.1 j : Real.Angle)) u.2 i) 0 := by
      simpa only [e,angle] using integerEnergyValue_hasDerivAt A (fun j => (u.1 j : Real.Angle)) u.2 i
    exact (h.comp_hasDerivAt 0 dl).unique phys
  simpa only [eq] using (df.comp contDiff_fst).clm_apply (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Ang×Ang → Ang))

theorem fixedMarkProfile_smooth {U : Set X} {p : X → Par} {l : X → Nrm x} {r : OldLine n → X → FourEnergy}
    {row : OldLine n → X → Frm →L[ℝ] ℝ} (hp : ContDiffOn ℝ ∞ p U) (hl : ContDiffOn ℝ ∞ l U)
    (hr : ∀ i,ContDiffOn ℝ ∞ (r i) U) (hrow : ∀ i,ContDiffOn ℝ ∞ (row i) U) :
    ContDiffOn ℝ ∞ (fun t => fixedMarkProfile seed x (p t) (fun i => (row i t).toLinearMap) (l t) (fun i => r i t)) U := by
  apply contDiffOn_pi.mpr
  intro j
  apply ContDiffOn.sum
  intro i _
  have hi := energyColumnOperator.contDiff.comp_contDiffOn ((seed.parameterColumns_contDiff x).comp_contDiffOn
    ((contDiff_apply ℝ _ i).comp_contDiffOn hp))
  have read := hl.inner ℝ (hi.clm_apply (hr i))
  have scale := (hrow i).clm_apply (show ContDiffOn ℝ ∞ (fun _ : X => (Pi.single j 1 : Frm)) U from contDiffOn_const)
  simpa only [fixedMarkProfile,dualEntries_apply,scalarIncidenceVariation_apply,
    UnitReferenceSeed.parameterColumns,energyColumnOperator_apply] using scale.mul read

theorem mixedRoot_translation_projection_null (r κ : ℝ)
    (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (off : X → Par) (mark speed : X → Ang × Nrm x)
    (hoff : ContDiff ℝ ∞ off) (hm : ContDiff ℝ ∞ mark) (hd : ContDiff ℝ ∞ speed)
    (cost : Module.finrank ℝ X < 2*(2*n-1)) :
    let root := fixedSlowRoot seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
    let dir := heldRootDirection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
    let R : Set ((Fin k → ℝ) × X) := {s | let a := coord s.1+off s.2
      a∈Metric.closedBall (0 : Par) r ∧ (mark s.2).2≠0 ∧ (speed s.2).1≠0 ∧
      root a (mark s.2) ∧ dir a (mark s.2) (speed s.2)}
    volume (Prod.fst '' R)=0 := by
  intro root dir R
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
  intro s hs
  obtain ⟨ha,hl,hnz,hroot,hdir⟩ := hs
  let a := coord s.1+off s.2
  let y (t : (Fin k → ℝ) × X) : Host := (extChartAt Iₘ x x,(mark t.2).1,pulse.val)
  let v (t : (Fin k → ℝ) × X) : Host := (0,(speed t.2).1,0)
  let ang (t : (Fin k → ℝ) × X) := (mark t.2).1
  let vel (t : (Fin k → ℝ) × X) := (speed t.2).1
  let l (t : (Fin k → ℝ) × X) := (mark t.2).2
  let dl (t : (Fin k → ℝ) × X) := (speed t.2).2
  let ζ (t : (Fin k → ℝ) × X) := fun j => (ang t j : Real.Angle)
  obtain ⟨V,ho,hy,_,fr,hfr,ker,hR,_,_,varies,_,_⟩ :=
    frames x x (mem_extChartAt_source (I := Iₘ) x) (ang s) pulse
  let row := frameOptionalRow D raw z sf ds b x fr
  let r₀ (i : OldLine n) (t : (Fin k → ℝ) × X) := row i (y t)
  let r₁ (i : OldLine n) (t : (Fin k → ℝ) × X) := fderiv ℝ (row i) (y t) (v t)
  let param (t : (Fin k → ℝ) × X) := coord t.1+off t.2
  let eqn (t : (Fin k → ℝ) × X) :=
    (fixedMarkProfile seed x (param t) (fun i => (r₀ i t).toLinearMap) (l t) (integerEnergyValue z.oldRows (ζ t)),
      mixedMarkProfile seed x z.oldRows (param t) (fun i => (r₀ i t).toLinearMap) (fun i => (r₁ i t).toLinearMap)
        (l t) (dl t) (ζ t) (vel t))
  let W := y ⁻¹' V
  have hA : ContDiff ℝ ∞ ang := contDiff_fst.comp (hm.comp contDiff_snd)
  have hω : ContDiff ℝ ∞ vel := contDiff_fst.comp (hd.comp contDiff_snd)
  have hλ : ContDiff ℝ ∞ l := contDiff_snd.comp (hm.comp contDiff_snd)
  have hdλ : ContDiff ℝ ∞ dl := contDiff_snd.comp (hd.comp contDiff_snd)
  have hY : ContDiff ℝ ∞ y := contDiff_const.prodMk (hA.prodMk contDiff_const)
  have hV : ContDiff ℝ ∞ v := contDiff_const.prodMk (hω.prodMk contDiff_const)
  have hP : ContDiff ℝ ∞ param := (coord.contDiff.comp contDiff_fst).add (hoff.comp contDiff_snd)
  have op : IsOpen W := ho.preimage hY.continuous
  have hsW : s∈W := hy
  have h₀ (i) : ContDiffOn ℝ ∞ (r₀ i) W := (hR i).comp hY.contDiffOn (fun _ h => h)
  have h₁ (i) : ContDiffOn ℝ ∞ (r₁ i) W :=
    (((hR i).fderiv_of_isOpen ho (by simp)).comp hY.contDiffOn (fun _ h => h)).clm_apply hV.contDiffOn
  have hval (i) : ContDiffOn ℝ ∞ (fun t => integerEnergyValue z.oldRows (ζ t) i) W :=
    ((integerEnergyValue_lift_smooth z.oldRows i).comp hA).contDiffOn
  have hdot (i) : ContDiffOn ℝ ∞ (fun t => integerEnergyVelocity z.oldRows (ζ t) (vel t) i) W :=
    ((integerEnergyVelocity_lift_smooth z.oldRows i).comp (hA.prodMk hω)).contDiffOn
  have smooth : ContDiffOn ℝ ∞ eqn W :=
    (fixedMarkProfile_smooth seed x hP.contDiffOn hλ.contDiffOn hval h₀).prodMk
      (((fixedMarkProfile_smooth seed x hP.contDiffOn hλ.contDiffOn hval h₁).add
        (fixedMarkProfile_smooth seed x hP.contDiffOn hdλ.contDiffOn hval h₀)).add
        (fixedMarkProfile_smooth seed x hP.contDiffOn hλ.contDiffOn hdot h₀))
  have zeros (t) (ht : t∈W) (bad : t∈R) : eqn t=0 :=
    Prod.ext (fixedSlowRoot.frame_zero seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
      _ _ _ fr (ker _ ht).2 bad.2.2.2.1)
      (heldRootDirection.frame_zero seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
        bad.2.2.2.2 V ho fr hfr ht (fun p hp => (ker p hp).2) hR)
  let rows (i : OldLine n) := (r₀ i s).toLinearMap
  let dot (i : OldLine n) := (r₁ i s).toLinearMap
  let F := seed.movedReading a x rows (l s) (integerEnergyValue z.oldRows (ζ s))
  let G := seed.movedMixed a x rows dot (l s) (dl s) z.oldRows (ζ s) (vel s)
  have onto : Surjective (F.prod G) :=
    seed.moved_mixed_onto a x (rank _ ha) rows dot (l s) (dl s) hl z.oldRows (ζ s) (vel s) (varies _ hnz)
  have ray (u : Par) := (affine_profile_ray seed x coord s.1 (off s.2) u rows (l s) (integerEnergyValue z.oldRows (ζ s))).prodMk
    (affine_mixed_profile_ray seed x coord z.oldRows s.1 (off s.2) u rows dot (l s) (dl s) (ζ s) (vel s))
  have lead := affine_joint_profile_rank (n := n) coord s eqn
    ((smooth.contDiffAt (op.mem_nhds hsW)).differentiableAt (by simp)) (F.prod G) ray
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_prod,Subspace.dual_finrank_eq,Module.finrank_fin_fun] at lead
  have dim : Module.finrank ℝ ((Fin k → ℝ)×X) < k+Module.finrank ℝ (fderiv ℝ eqn s).toLinearMap.range := by
    rw [Module.finrank_prod,Module.finrank_fin_fun]
    omega
  obtain ⟨N,hN,hsN,_,null⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null op smooth contDiff_fst.contDiffOn
    hsW (zeros s hsW ⟨ha,hl,hnz,hroot,hdir⟩) dim
  refine ⟨N∩W,hN.inter op,⟨hsN,hsW⟩,measure_mono_null ?_ null⟩
  rintro _ ⟨t,⟨hr,ht⟩,rfl⟩
  exact ⟨t,⟨ht.1,zeros t ht.2 hr⟩,rfl⟩

theorem finiteTest_no_mixed_critical_root (hn : 100≤n) (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (test : X → Par) (smooth : ContDiff ℝ ∞ test) (dim : Module.finrank ℝ X ≤ n+5) :
    let root := fixedSlowRoot seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
    let dir := heldRootDirection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
    ∀ᵐ p : Fin k → ℝ,∀ t : X,let a := coord p+test t
      a∈Metric.closedBall (0 : Par) r → ∀ u du : Ang×Nrm x,
        u.2≠0 → root a u → dir a u du → du.1=0 := by
  intro root dir
  let src := X×((Ang×Nrm x)×(Ang×Nrm x))
  have hd := referenceHorizontalNormal_finrank (I := Iₘ) f (by simp [CriticalEmbedding.E]) x hiRef
  have cost : Module.finrank ℝ src < 2*(2*n-1) := by
    simp only [src,Module.finrank_prod,Module.finrank_fin_fun,hd]
    omega
  have null := mixedRoot_translation_projection_null seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse coord
    r κ rank frames (fun s : src => test s.1) (fun s => s.2.1) (fun s => s.2.2)
    (smooth.comp contDiff_fst) (contDiff_fst.comp contDiff_snd) (contDiff_snd.comp contDiff_snd) cost
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with p hp
  intro t a ha u du hu hit vel
  by_contra bad
  exact hp ⟨(p,t,u,du),⟨ha,hu,bad,hit,vel⟩,rfl⟩

/-- A purely left velocity at a singular root is a second annihilator of the
very same held kernel. It may only be radial once the projective root is unique. -/
theorem heldRootDirection.pure_left {a : Par} {v : Ang} {l dl : Nrm x}
    (dir : heldRootDirection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a (v,l) (0,dl)) :
    fixedSlowRoot seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse a (v,dl) := by
  intro Q
  let y : Host := (extChartAt Iₘ x x,v,pulse.val)
  let ζ := fun j => (v j : Real.Angle)
  have straight (t : ℝ) : kernelFrameAngleLine y 0 t=y := by simp [kernelFrameAngleLine]
  have flat (t : ℝ) : torusLine ζ 0 t=ζ := by ext j; simp [torusLine]
  have hk : ∀ᶠ t in 𝓝 (0:ℝ),Q.val∈(nativeIntegerHeldChart b x D raw z m ρ θ d ds δ C code ε (kernelFrameAngleLine y 0 t)).ker :=
    Filter.Eventually.of_forall fun t => by rw [straight]; exact Q.property
  have hz := dir (fun _ => Q.val) differentiableAt_const hk
  change deriv (fun t => ∑ i,chartOptionalRow D raw z sf ds b x i (kernelFrameAngleLine y 0 t) Q.val *
    inner ℝ (l+t•dl) (seed.parameterNormal x (a i) (integerEnergyValue z.oldRows (torusLine ζ 0 t) i))) 0=0 at hz
  have eq (t : ℝ) : (∑ i,chartOptionalRow D raw z sf ds b x i (kernelFrameAngleLine y 0 t) Q.val *
      inner ℝ (l+t•dl) (seed.parameterNormal x (a i) (integerEnergyValue z.oldRows (torusLine ζ 0 t) i))) =
      inner ℝ (l+t•dl) (Compression a v Q) := by
    rw [straight,flat,fixedSlowCompression_apply,inner_sum]
    simp only [real_inner_smul_right,y,ζ]
  simp_rw [eq] at hz
  have hl : HasDerivAt (fun t : ℝ => l+t•dl) dl 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const dl).const_add l
  have hq : HasDerivAt (fun _ : ℝ => Compression a v Q) 0 0 := hasDerivAt_const _ _
  have calc := (hl.inner ℝ hq).deriv
  simp only [inner_zero_right,add_zero,zero_add] at calc
  exact calc.symm.trans hz

/-- Simultaneously on the entire translated test, every root is unique
as a torus point and projective line. The full vertical differential there
has only the radial kernel from using nonprojectivized left coordinates. -/
theorem finiteTest_regular_projective_roots (hn : 100≤n) (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn D raw z sf ds b m ρ θ d g lo hi δ C code ε κ)
    (test : X → Par) (smooth : ContDiff ℝ ∞ test) (dim : Module.finrank ℝ X ≤ n+5) :
    let root := fixedSlowRoot seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
    let dir := heldRootDirection seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse
    ∀ᵐ p : Fin k → ℝ,∀ t : X,let a := coord p+test t
      a∈Metric.closedBall (0 : Par) r → ∀ u : Ang×Nrm x, u.2≠0 → root a u →
        (∀ v : Ang×Nrm x,v.2≠0 → root a v →
          (fun j => (u.1 j : Real.Angle))=(fun j => (v.1 j : Real.Angle)) ∧
            Submodule.span ℝ {u.2}=Submodule.span ℝ {v.2}) ∧
        (∀ du : Ang×Nrm x,dir a u du → du.1=0 ∧ du.2∈Submodule.span ℝ {u.2}) := by
  intro root dir
  filter_upwards [finiteTest_unique_projective_root seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse coord
    hn hiRef r κ rank frames test smooth dim,
    finiteTest_no_mixed_critical_root seed D raw z m ρ sf θ d ds b g lo hi ε δ C code x pulse coord
      hn hiRef r κ rank frames test smooth dim] with p unique pure
  intro t a ha u hl hroot
  refine ⟨fun v hv h => unique t ha u v hl hv hroot h,?_⟩
  rintro ⟨ω,dl⟩ vel
  obtain rfl : ω=0 := pure t ha u (ω,dl) hl hroot vel
  refine ⟨rfl,?_⟩
  by_cases hdl : dl=0
  · rw [hdl]; exact Submodule.zero_mem _
  have h := heldRootDirection.pure_left seed D raw z m ρ sf θ d ds b lo hi ε δ C code x pulse vel
  rw [(unique t ha u (u.1,dl) hl hdl hroot h).2]
  exact Submodule.subset_span (Set.mem_singleton _)

#print axioms mixedRoot_translation_projection_null
#print axioms finiteTest_regular_projective_roots
end CriticalEmbedding.Coefficients.FlagStarRows
