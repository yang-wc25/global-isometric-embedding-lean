import CriticalEmbedding.Coefficients.RootDirectionFrames

/-! Local separation of a normalized simple root in the original coefficient and mark charts. -/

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

private local instance simpleRootNeighborhoodCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

section LocalImmersion

variable {P Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Projection to a fixed linear left inverse reduces the local statement
for an immersion to the ordinary inverse function theorem on its source. -/
theorem injective_smooth_chart (F : P → Y) {Ω : Set P} (ho : IsOpen Ω) (hf : ContDiffOn ℝ ∞ F Ω)
    {p : P} (hp : p∈Ω) (inj : Injective (fderiv ℝ F p)) :
    ∃ V : Set P, IsOpen V ∧ p∈V ∧ V⊆Ω ∧ InjOn F V ∧ ∀ q∈V,Injective (fderiv ℝ F q) := by
  letI : CompleteSpace P := FiniteDimensional.complete ℝ P
  let D : P →L[ℝ] Y := fderiv ℝ F p
  obtain ⟨L,hL⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let T : Y →L[ℝ] P := L.toContinuousLinearMap
  let H := fun q => T (F q)
  have left : T.comp D=ContinuousLinearMap.id ℝ P := ContinuousLinearMap.ext fun u => DFunLike.congr_fun hL u
  have strict : HasStrictFDerivAt H (T.comp D) p :=
    T.hasStrictFDerivAt.comp p ((hf.contDiffAt (ho.mem_nhds hp)).hasStrictFDerivAt (by simp))
  have norm : HasStrictFDerivAt H ((ContinuousLinearEquiv.refl ℝ P : P ≃L[ℝ] P) : P →L[ℝ] P) p := by
    change HasStrictFDerivAt H (ContinuousLinearMap.id ℝ P) p
    rw [← left]
    exact strict
  let e := norm.toOpenPartialHomeomorph H
  let V := Ω∩(fderiv ℝ F) ⁻¹' {d | Injective d}
  have hv : IsOpen V := (hf.fderiv_of_isOpen ho (by simp)).continuousOn.isOpen_inter_preimage ho ContinuousLinearMap.isOpen_injective
  refine ⟨e.source∩V,e.open_source.inter hv,⟨norm.mem_toOpenPartialHomeomorph_source,hp,inj⟩,fun _ h => h.2.1,?_,fun _ h => h.2.2⟩
  intro a ha b hb he
  exact e.injOn ha.1 hb.1 (congrArg T he)

/-- Append the input parameter to a family of section values. Its derivative
is injective precisely when the mark derivative is injective. -/
theorem marked_graph_injective (S : P×X → Y) (a : P) (m : X) (hS : DifferentiableAt ℝ S (a,m))
    (hmark : Injective (fderiv ℝ (fun v => S (a,v)) m)) :
    Injective (fderiv ℝ (fun t : P×X => (t.1,S t)) (a,m)) := by
  let D : P×X →L[ℝ] Y := fderiv ℝ S (a,m)
  have ds : fderiv ℝ (fun v => S (a,v)) m=D.comp (ContinuousLinearMap.inr ℝ P X) :=
    (hS.hasFDerivAt.comp m (hasFDerivAt_prodMk_right (𝕜 := ℝ) a m)).fderiv
  have jac : fderiv ℝ (fun t : P×X => (t.1,S t)) (a,m)=(ContinuousLinearMap.fst ℝ P X).prod D :=
    (hasFDerivAt_fst.prodMk hS.hasFDerivAt).fderiv
  rw [jac]
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨p,v⟩ h
  have hp : p=0 := congrArg Prod.fst h
  subst p
  have hz : fderiv ℝ (fun v => S (a,v)) m v=0 := by
    rw [ds]
    exact congrArg Prod.snd h
  exact Prod.ext rfl (hmark (hz.trans (map_zero _).symm))

end LocalImmersion

section Material

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
  (x : M) (pulse : Icc lo hi)

/-- Add one fixed linear height on the left normal to remove the radial
parameter. At a genuine simple projective root, the augmented section is
an immersion and injective on a neighborhood, with the coefficient and
angular lifts varying simultaneously. -/
theorem simpleRoot_local_separation (a : Par) (u : Ang×Nrm x) (hu : u.2≠0)
    (root : fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a u)
    (simple : ∀ du : Ang×Nrm x,heldRootDirection (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a u du →
      du.1=0 ∧ du.2∈Submodule.span ℝ {u.2})
    (U : Set Host) (ho : IsOpen U) (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
    (hs : ∀ i,ContDiffOn ℝ ∞ (fr i) U) (hy : (extChartAt Iₘ x x,u.1,pulse.val)∈U)
    (ker : ∀ y∈U,LinearIndependent ℝ (fun i => fr i y) ∧
      Submodule.span ℝ (range fun i => fr i y)=LinearMap.ker (ContinuousLinearMap.toLinearMap
        (nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
          (code := code) b x D raw z m ρ θ d ds δ C ε y)))
    (hr : ∀ i,ContDiffOn ℝ ∞ (frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i) U) :
    let sectionAt := markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) seed D raw z sf ds b lo hi x pulse
    let H (p : Par×(Ang×Nrm x)) := (p.1,inner ℝ u.2 p.2.2,sectionAt p.1 fr p.2)
    ∃ V : Set (Par×(Ang×Nrm x)), IsOpen V ∧ (a,u)∈V ∧ InjOn H V ∧
      (∀ q∈V,Injective (fderiv ℝ H q)) ∧
      ∀ q v w, (q,v)∈V → (q,w)∈V → inner ℝ u.2 v.2=inner ℝ u.2 w.2 →
        fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
          seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse q v →
        fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
          seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse q w → v=w := by
  intro sectionAt H
  let S (q : Par×(Ang×Nrm x)) := sectionAt q.1 fr q.2
  let B (v : Ang×Nrm x) : Host := (extChartAt Iₘ x x,v.1,pulse.val)
  let O : Set (Par×(Ang×Nrm x)) := {q | B q.2∈U}
  have hB : ContDiff ℝ ∞ B := contDiff_const.prodMk (contDiff_fst.prodMk contDiff_const)
  have hO : IsOpen O := ho.preimage (hB.continuous.comp continuous_snd)
  have hS : ContDiffOn ℝ ∞ S O :=
    fixedMarkProfile_smooth seed x contDiff_fst.contDiffOn (contDiff_snd.comp contDiff_snd).contDiffOn
      (fun i => ((integerEnergyValue_lift_smooth z.oldRows i).comp (contDiff_fst.comp contDiff_snd)).contDiffOn)
      (fun i => (hr i).comp (hB.comp contDiff_snd).contDiffOn (fun _ h => h))
  let height := (innerSL ℝ u.2).comp (ContinuousLinearMap.snd ℝ Ang (Nrm x))
  let aug (q : Par×(Ang×Nrm x)) := (height q.2,S q)
  have smooth : ContDiffOn ℝ ∞ aug O := (height.contDiff.comp contDiff_snd).contDiffOn.prodMk hS
  have partial : DifferentiableAt ℝ (fun v => S (a,v)) u :=
    ((hS.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)).comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) a u).differentiableAt
  have markInj : Injective (fderiv ℝ (fun v => aug (a,v)) u) := by
    rw [(height.hasFDerivAt.prodMk partial.hasFDerivAt).fderiv]
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hheight : inner ℝ u.2 v.2=0 := congrArg Prod.fst hv
    have hsec : fderiv ℝ (sectionAt a fr) u v=0 := congrArg Prod.snd hv
    obtain ⟨hangle,hline⟩ := simple v ((heldRootDirection_iff_markedFrameSection_fderiv
      (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code) seed D raw z m ρ sf θ d ds b
      lo hi ε δ C x pulse root U ho fr hs hy ker hr).mpr hsec)
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hline
    rw [← hc,real_inner_smul_right] at hheight
    have hc₀ : c=0 := (mul_eq_zero.mp hheight).resolve_right (real_inner_self_pos.mpr hu).ne'
    exact Prod.ext hangle (by rw [← hc,hc₀,zero_smul])
  have inj := marked_graph_injective aug a u ((smooth.contDiffAt (hO.mem_nhds hy)).differentiableAt (by simp)) markInj
  obtain ⟨V,openV,localV,inO,one,regular⟩ := injective_smooth_chart H hO (contDiff_fst.contDiffOn.prodMk smooth) hy inj
  refine ⟨V,openV,localV,one,regular,?_⟩
  intro q v w hv hw heights h₁ h₂
  have z₁ := fixedSlowRoot.frame_zero (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse q v.1 v.2 fr
    (ker _ (inO hv)).2 h₁
  have z₂ := fixedSlowRoot.frame_zero (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse q w.1 w.2 fr
    (ker _ (inO hw)).2 h₂
  exact congrArg Prod.snd (one hv hw (Prod.ext rfl (Prod.ext heights (z₁.trans z₂.symm))))

/-- A radial change of left representative differentiates to zero on a root. -/
theorem markedFrameSection_radial {a : Par} {u : Ang×Nrm x}
    (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
    (root : markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin) seed D raw z sf ds b lo hi x pulse a fr u=0)
    (smooth : DifferentiableAt ℝ (markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed D raw z sf ds b lo hi x pulse a fr) u) :
    fderiv ℝ (markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
      seed D raw z sf ds b lo hi x pulse a fr) u (0,u.2)=0 := by
  let S : Ang × Nrm x → Frm := markedFrameSection (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    seed D raw z sf ds b lo hi x pulse a fr
  let v : Ang×Nrm x := (0,u.2)
  let line (t : ℝ) := u+t•v
  have dl : HasDerivAt line v 0 := by
    rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
    refine (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun t => ?_
    change (0 : Ang × Nrm x) = (u+t•v) - (u+(0:ℝ)•v) - (t-0)•v
    simp
  have dj : HasFDerivAt S (fderiv ℝ S u) (line 0) := by
    simpa only [line,zero_smul,add_zero] using smooth.hasFDerivAt
  have eq (t : ℝ) : S (line t)=0 := by
    have lu : line t=(u.1,(1+t)•u.2) := by
      refine Prod.ext ?_ ?_
      · change u.1+t•(0:Ang)=u.1
        rw [smul_zero,add_zero]
      · change u.2+t•u.2=(1+t)•u.2
        rw [add_smul,one_smul]
    rw [lu]
    funext j
    change (∑ i, frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i (extChartAt Iₘ x x,u.1,pulse.val) (Pi.single j 1) *
      inner ℝ ((1+t)•u.2) (seed.parameterNormal x (a i) (integerEnergyValue z.oldRows (fun j => (u.1 j : Real.Angle)) i)))=0
    simp only [real_inner_smul_left]
    calc
      _ = (1+t)*S u j := by
        unfold S markedFrameSection fixedMarkProfile
        simp only [dualEntries_apply,scalarIncidenceVariation_apply,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _=0 := by rw [show S u=0 from root,Pi.zero_apply,mul_zero]
  have ray : HasDerivAt (fun t : ℝ => S (line t)) (fderiv ℝ S u v) 0 := dj.comp_hasDerivAt 0 dl
  exact ray.unique ((hasDerivAt_const (0:ℝ) (0:Frm)).congr_of_eventuallyEq (Filter.Eventually.of_forall eq))

end Material

/-- In an augmented chart a zero mark derivative is exactly the radial
direction, since subtraction of the normalized radial component kills
the fixed height coordinate as well. -/
theorem simple_of_fixed_height {A V F : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c l : V) (hcl : inner ℝ c l≠0) (D : A×V →L[ℝ] F) (radial : D (0,l)=0)
    (inj : Injective (((innerSL ℝ c).comp (ContinuousLinearMap.snd ℝ A V)).prod D))
    {v : A×V} (hv : D v=0) : v.1=0 ∧ v.2∈Submodule.span ℝ {l} := by
  let α := inner ℝ c v.2 / inner ℝ c l
  let w : A×V := v-α•(0,l)
  have d : D w=0 := by simp [w,hv,radial]
  have h : inner ℝ c w.2=0 := by
    change inner ℝ c (v.2-α•l)=0
    rw [inner_sub_right,real_inner_smul_right]
    field_simp [α,hcl]
  let J := ((innerSL ℝ c).comp (ContinuousLinearMap.snd ℝ A V)).prod D
  have jw : J w=0 := Prod.ext h d
  have wz : w=0 := inj (jw.trans (map_zero J).symm)
  have back : v=α•(0,l) := sub_eq_zero.mp wz
  rw [back]
  exact ⟨smul_zero _,Submodule.mem_span_singleton.mpr ⟨α,rfl⟩⟩

#print axioms simpleRoot_local_separation
#print axioms markedFrameSection_radial
end CriticalEmbedding.Coefficients.FlagStarRows

