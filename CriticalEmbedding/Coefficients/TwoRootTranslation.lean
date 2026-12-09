import CriticalEmbedding.Coefficients.ExceptionalParameterDerivatives

/-! A smooth family of test translations of dimension at most n+5 can
avoid two distinct roots at one slow point. The roots use a common actual
sphere coefficient and their own angular held fibers. -/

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

private local instance twoRootTranslationCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
  (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

variable (x : M) (pulse : Icc lo hi) {k : ℕ} (coord : (Fin k → ℝ) ≃L[ℝ] NormalCoefficientParameters n)
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

local notation "Compression" => fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin)
  (code := code) seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse

def fixedSlowRoot (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f)
    (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ)
    (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) (lo hi ε δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (x : M) (pulse : Icc lo hi) (a : NormalCoefficientParameters n)
    (u : (Fin (n/20) → ℝ) × normalSpace (I := Iₘ) f x) : Prop :=
  ∀ Q : (nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
    (code := code) b x D raw z m ρ θ d ds δ C ε (extChartAt Iₘ x x,u.1,pulse.val)).ker,
    inner ℝ u.2 (fixedSlowCompression (n := n) (M := M) (pos := pos) (Nmin := Nmin)
    (code := code) seed x D raw z m ρ sf θ d ds b lo hi ε δ C pulse a u.1 Q)=0

/-- The equation used in the implicit function theorem vanishes on every
actual root on a neighborhood of the nominated frame. -/
theorem fixedSlowRoot.frame_zero (a : Par) (v : Ang) (l : Nrm x) (fr : Fin (2*n-1) → Host → StressCoordinateModel n)
    (ker : let y : Host := (extChartAt Iₘ x x,v,pulse.val)
      Submodule.span ℝ (range fun i => fr i y)=(nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n)
        (pos := pos) (Nmin := Nmin) (code := code) b x D raw z m ρ θ d ds δ C ε y).ker)
    (root : fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a (v,l)) :
    let y : Host := (extChartAt Iₘ x x,v,pulse.val)
    fixedMarkProfile seed x a (fun i => (frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i y).toLinearMap) l
      (integerEnergyValue z.oldRows (fun j => (v j : Real.Angle)))=0 := by
  intro y
  funext j
  let u : Frm := Pi.single j (1:ℝ)
  let q : StressCoordinateModel n := ∑ i,u i • fr i y
  have mem : q ∈ (nativeIntegerHeldChart (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) b x D raw z m ρ θ d ds δ C ε y).ker := by
    rw [← ker]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have hz := root ⟨q,mem⟩
  change inner ℝ l (Compression a v ⟨q,mem⟩)=0 at hz
  rw [fixedSlowCompression_apply,inner_sum] at hz
  let coefficient (i : OldLine n) := chartOptionalRow (I := Iₘ) D raw z sf ds b x i y q
  let column (i : OldLine n) : Nrm x :=
    seed.parameterNormal x (a i) (integerEnergyValue z.oldRows (fun j => (v j : Real.Angle)) i)
  have scalar : (∑ i, coefficient i * inner ℝ l (column i))=0 := calc
    _ = ∑ i, inner ℝ l (coefficient i • column i) :=
      Finset.sum_congr rfl fun i _ => (real_inner_smul_right l (column i) (coefficient i)).symm
    _ = 0 := hz
  have reading (i : OldLine n) : frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i y u = coefficient i :=
    rowInFrame_apply fr (chartOptionalRow (I := Iₘ) D raw z sf ds b x i) y u
  simp only [fixedMarkProfile,dualEntries_apply,scalarIncidenceVariation_apply]
  change (∑ i : OldLine n, frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i y u * inner ℝ l (column i)) = (0 : ℝ)
  simpa only [reading] using scalar

def distinctRootMarks (u v : Ang×Nrm x) : Prop :=
  u.2 ≠ 0 ∧ v.2∉Submodule.span ℝ {u.2}

def sharedRootMarks (u v : Ang×Nrm x) : Prop :=
  u.2≠0 ∧ v.2=u.2 ∧ (fun j => (u.1 j : Real.Angle))≠(fun j => (v.1 j : Real.Angle))

private theorem translated_mark_profile_smooth (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (R : OldLine n → Ang → Frm →L[ℝ] ℝ) (U : Set Ang) (hR : ∀ i, ContDiffOn ℝ ∞ (R i) U)
    (off : X → Par) (mark : X → Ang × Nrm x) (hoff : ContDiff ℝ ∞ off) (hm : ContDiff ℝ ∞ mark) :
    ContDiffOn ℝ ∞ (fun t : (Fin k → ℝ) × X =>
      fixedMarkProfile seed x (coord t.1 + off t.2) (fun i => (R i (mark t.2).1).toLinearMap)
        (mark t.2).2 (integerEnergyValue A (fun j => ((mark t.2).1 j : Real.Angle))))
      {t | (mark t.2).1 ∈ U} := by
  let base (t : (Fin k → ℝ) × X) := (t.1 + coord.symm (off t.2), mark t.2)
  have hb : ContDiff ℝ ∞ base :=
    (contDiff_fst.add (coord.symm.contDiff.comp (hoff.comp contDiff_snd))).prodMk (hm.comp contDiff_snd)
  have maps : MapsTo base {t | (mark t.2).1 ∈ U} (univ ×ˢ (U ×ˢ univ)) :=
    fun t ht => ⟨mem_univ _,ht,mem_univ _⟩
  apply ((fixedSlowEquation_smooth seed x coord A R U hR).comp hb.contDiffOn maps).congr
  intro t _
  funext j
  simp only [Function.comp_apply,fixedSlowEquation,base,map_add,coord.apply_symm_apply,
    fixedMarkProfile,dualEntries_apply,scalarIncidenceVariation_apply,ContinuousLinearMap.coe_coe] <;> rfl

private theorem two_mark_translation_rank (A : Matrix (OldLine n) (Fin (n/20)) ℤ)
    (tests : ElectedOldRowTests n A) (a : Par)
    (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range) (u v : Ang × Nrm x)
    (row₀ row₁ : OldLine n → Module.Dual ℝ Frm)
    (detect₀ : ∀ w : Frm,(∀ i,row₀ i w=0) → w=0) (detect₁ : ∀ w : Frm,(∀ i,row₁ i w=0) → w=0)
    (small : ∀ S : Finset (OldLine n),S.card=7*n/5 → 2*(n/20)+8 < Module.finrank ℝ (markedRowSpan row₁ S))
    (shared : Bool) (mode : if shared then sharedRootMarks x u v else distinctRootMarks x u v)
    (p : ℕ) (cost : p < if shared then 2*n-1+2*(n/20)+9 else 2*(2*n-1)) :
    let F (l : Nrm x) := seed.movedReading a x row₀ l (integerEnergyValue A (fun j => (u.1 j : Real.Angle)))
    let G (l : Nrm x) := seed.movedReading a x row₁ l (integerEnergyValue A (fun j => (v.1 j : Real.Angle)))
    p < Module.finrank ℝ ((F u.2).prod (G v.2)).range := by
  intro F G
  have both := moved_two_readings (n := n) (M := M) (f := f) seed a x rank A tests
    (fun j => (u.1 j : Real.Angle)) (fun j => (v.1 j : Real.Angle)) row₀ row₁ detect₀ detect₁ small
  cases shared with
  | false =>
    obtain ⟨hl,hm⟩ := mode
    have onto : Surjective ((F u.2).prod (G v.2)) := both.1 u.2 v.2 hl hm
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_prod,Subspace.dual_finrank_eq,Module.finrank_fin_fun]
    simpa only [Bool.false_eq_true,if_false,two_mul] using cost
  | true =>
    obtain ⟨hl,same,ne⟩ := mode
    have h : 2*n-1+2*(n/20)+8 < Module.finrank ℝ ((F u.2).prod (G u.2)).range := both.2 ne u.2 hl
    rw [show v.2=u.2 from same]
    simp at cost
    omega

include g in
theorem twoRoot_translation_projection_null (hn : 100≤n) (r κ : ℝ)
    (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (shared : Bool) (off : X → Par) (mark₀ mark₁ : X → Ang × Nrm x)
    (hoff : ContDiff ℝ ∞ off) (hm₀ : ContDiff ℝ ∞ mark₀) (hm₁ : ContDiff ℝ ∞ mark₁)
    (cost : Module.finrank ℝ X < if shared then 2*n-1+2*(n/20)+9 else 2*(2*n-1)) :
    let root := fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
    let R : Set ((Fin k → ℝ) × X) := {s | let a := coord s.1+off s.2
      a∈Metric.closedBall (0 : Par) r ∧
      (if shared then sharedRootMarks x (mark₀ s.2) (mark₁ s.2) else distinctRootMarks x (mark₀ s.2) (mark₁ s.2)) ∧
      root a (mark₀ s.2) ∧ root a (mark₁ s.2)}
    volume (Prod.fst '' R) = 0 := by
  intro root R
  apply GlobalEmbedding.Paper.avoidance_image_null_of_locally_null volume R Prod.fst
  intro s hs
  obtain ⟨ha,mode,h₀,h₁⟩ := hs
  let a : NormalCoefficientParameters n := coord s.1+off s.2
  let y (v : Ang) : Host := (extChartAt Iₘ x x,v,pulse.val)
  let y₀ := mark₀ s.2
  let y₁ := mark₁ s.2
  let h := mem_extChartAt_source (I := Iₘ) x
  obtain ⟨U₀,ho₀,hy₀,_,fr₀,_,ker₀,hr₀,_,span₀,_⟩ := frames x x h y₀.1 pulse
  obtain ⟨U₁,ho₁,hy₁,_,fr₁,_,ker₁,hr₁,_,span₁,_,_,small⟩ := frames x x h y₁.1 pulse
  let rj (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (i : OldLine n) (v : Ang) : Frm →L[ℝ] ℝ :=
    frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i (y v)
  let eqn (s : (Fin k → ℝ)×X) (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (m : X → Ang×Nrm x) : Frm :=
    fixedMarkProfile seed x (coord s.1+off s.2) (fun i => (rj fr i (m s.2).1).toLinearMap)
      (m s.2).2 (integerEnergyValue z.oldRows (fun j => ((m s.2).1 j : Real.Angle)))
  let joint (s : (Fin k → ℝ)×X) : Frm × Frm := (eqn s fr₀ mark₀,eqn s fr₁ mark₁)
  let O (U : Set Host) (m : X → Ang×Nrm x) : Set ((Fin k → ℝ)×X) := {s | y (m s.2).1∈U}
  have cy : ContDiff ℝ ∞ y := contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
  have op (U : Set Host) (ho : IsOpen U) (m : X → Ang×Nrm x) (hm : ContDiff ℝ ∞ m) :
      IsOpen (O U m) := ho.preimage (cy.continuous.comp (continuous_fst.comp (hm.continuous.comp continuous_snd)))
  let W := O U₀ mark₀ ∩ O U₁ mark₁
  have hW : IsOpen W := (op U₀ ho₀ mark₀ hm₀).inter (op U₁ ho₁ mark₁ hm₁)
  have hsW : s∈W := ⟨hy₀,hy₁⟩
  have smooth (U : Set Host) (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (m : X → Ang×Nrm x)
      (hm : ContDiff ℝ ∞ m) (hr : ∀ i,ContDiffOn ℝ ∞ (frameOptionalRow (I := Iₘ) D raw z sf ds b x fr i) U) :
      ContDiffOn ℝ ∞ (fun s => eqn s fr m) (O U m) :=
    translated_mark_profile_smooth seed x coord z.oldRows (rj fr) (y ⁻¹' U)
      (fun i => (hr i).comp cy.contDiffOn (fun _ h => h)) off m hoff hm
  have hj : ContDiffOn ℝ ∞ joint W :=
    ((smooth U₀ fr₀ mark₀ hm₀ hr₀).mono inter_subset_left).prodMk ((smooth U₁ fr₁ mark₁ hm₁ hr₁).mono inter_subset_right)
  have zeros (t) (hw : t∈W) (hr : t∈R) : joint t=0 :=
    Prod.ext (fixedSlowRoot.frame_zero (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse _ _ _ fr₀
      (ker₀ _ hw.1).2 hr.2.2.1)
      (fixedSlowRoot.frame_zero (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
        seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse _ _ _ fr₁ (ker₁ _ hw.2).2 hr.2.2.2)
  let row₀ (i : OldLine n) : Module.Dual ℝ Frm := (rj fr₀ i y₀.1).toLinearMap
  let row₁ (i : OldLine n) : Module.Dual ℝ Frm := (rj fr₁ i y₁.1).toLinearMap
  let ζ₀ := fun j => (y₀.1 j : Real.Angle)
  let ζ₁ := fun j => (y₁.1 j : Real.Angle)
  let F (l : Nrm x) := seed.movedReading a x row₀ l (integerEnergyValue z.oldRows ζ₀)
  let G (l : Nrm x) := seed.movedReading a x row₁ l (integerEnergyValue z.oldRows ζ₁)
  let L : Par →ₗ[ℝ] Module.Dual ℝ Frm × Module.Dual ℝ Frm := (F y₀.2).prod (G y₁.2)
  have pay (u : Par) := (affine_profile_ray seed x coord s.1 (off s.2) u row₀ y₀.2 (integerEnergyValue z.oldRows ζ₀)).prodMk
    (affine_profile_ray seed x coord s.1 (off s.2) u row₁ y₁.2 (integerEnergyValue z.oldRows ζ₁))
  have lead := affine_joint_profile_rank (n := n) coord s joint ((hj.contDiffAt (hW.mem_nhds hsW)).differentiableAt (by simp)) L pay
  have count : (31*n+9)/10≤(Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ,OldLine,Fintype.card_sum,Fintype.card_fin]
    omega
  have lower : Module.finrank ℝ X < Module.finrank ℝ L.range :=
    two_mark_translation_rank (n := n) (M := M) (f := f) seed x z.oldRows z.primeTests a (rank _ ha) y₀ y₁ row₀ row₁
      (fun w hw => detect_of_span row₀ Finset.univ (span₀ _ count) w (fun i => hw i.val))
      (fun w hw => detect_of_span row₁ Finset.univ (span₁ _ count) w (fun i => hw i.val)) small shared mode _ cost
  have dim : Module.finrank ℝ ((Fin k → ℝ)×X) < k+Module.finrank ℝ (fderiv ℝ joint s).toLinearMap.range := by
    rw [Module.finrank_prod,Module.finrank_fin_fun]
    exact Nat.add_lt_add_left (lower.trans_le lead) k
  obtain ⟨N,hN,hsN,_,null⟩ := GlobalEmbedding.Paper.avoidance_euclidean_local_projection_null hW hj contDiff_fst.contDiffOn hsW
    (zeros s hsW ⟨ha,mode,h₀,h₁⟩) dim
  refine ⟨N∩W,hN.inter hW,⟨hsN,hsW⟩,measure_mono_null ?_ null⟩
  rintro _ ⟨t,⟨hr,ht⟩,rfl⟩
  exact ⟨t,⟨ht.1,zeros t ht.2 hr⟩,rfl⟩

include g in
theorem finiteTest_twoRoot_null (hn : 100≤n) (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (test : X → Par) (smooth : ContDiff ℝ ∞ test) (dim : Module.finrank ℝ X ≤ n+5) :
    let root := fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
    ∀ᵐ p : Fin k → ℝ,∀ t : X,let a := coord p+test t
      a∈Metric.closedBall (0 : Par) r → ∀ u v : Ang×Nrm x,
        root a u → root a v → ¬distinctRootMarks x u v ∧ ¬sharedRootMarks x u v := by
  intro root
  let A := Ang×Nrm x
  let src₁ := X × (A×A)
  let src₂ := X × ((Ang×Ang)×Nrm x)
  have hnrm : Module.finrank ℝ (Nrm x)=n-1 := referenceHorizontalNormal_finrank (I := Iₘ) f (by simp [CriticalEmbedding.E]) x hiRef
  have cost₁ : Module.finrank ℝ src₁ < 2*(2*n-1) := by
    simp only [src₁,A,Module.finrank_prod,Module.finrank_fin_fun,hnrm]
    omega
  have cost₂ : Module.finrank ℝ src₂ < 2*n-1+2*(n/20)+9 := by
    simp only [src₂,Module.finrank_prod,Module.finrank_fin_fun,hnrm]
    omega
  have independent := twoRoot_translation_projection_null (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse coord
    hn r κ rank frames false (fun q : src₁ => test q.1) (fun q => q.2.1) (fun q => q.2.2)
    (smooth.comp contDiff_fst) (contDiff_fst.comp contDiff_snd) (contDiff_snd.comp contDiff_snd) cost₁
  have shared := twoRoot_translation_projection_null (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse coord
    hn r κ rank frames true (fun q : src₂ => test q.1) (fun q => (q.2.1.1,q.2.2)) (fun q => (q.2.1.2,q.2.2))
    (smooth.comp contDiff_fst) ((contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))
    ((contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)) cost₂
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp independent,measure_eq_zero_iff_ae_notMem.mp shared] with p h₁ h₂
  intro t a ha u v hu hv
  constructor
  · intro bad
    exact h₁ ⟨(p,t,u,v),⟨ha,bad,hu,hv⟩,rfl⟩
  · intro bad
    obtain ⟨hl,same,diff⟩ := bad
    apply h₂
    refine ⟨(p,t,(u.1,v.1),u.2),⟨ha,⟨hl,rfl,diff⟩,hu,?_⟩,rfl⟩
    simpa only [← same,Prod.mk.eta] using hv

/-- The root belongs to the projective left normal line, so rescaling a
representative leaves the full kernel equation unchanged. -/
theorem fixedSlowRoot.rescale_left {a : Par} {v : Ang} {l : Nrm x} {c : ℝ} (hc : c≠0) :
    fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a (v,c•l) ↔
      fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
        seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse a (v,l) := by
  have scaled (w : Nrm x) : inner ℝ (c • l) w = c * inner ℝ l w := real_inner_smul_left l w c
  constructor
  · intro h Q
    have hz : c * inner ℝ l (Compression a v Q) = 0 :=
      (scaled (Compression a v Q)).symm.trans (h Q)
    exact (mul_eq_zero.mp hz).resolve_left hc
  · intro h Q
    exact (scaled (Compression a v Q)).trans ((congrArg (fun t : ℝ => c*t) (h Q)).trans (mul_zero c))

include g in
theorem finiteTest_unique_projective_root (hn : 100≤n) (hiRef : Injective (mfderiv Iₘ 𝓘(ℝ,ReferenceAmbient n) f x))
    (r κ : ℝ) (rank : ∀ a∈Metric.closedBall (0 : Par) r,∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (frames : NativeOptionalFramesOn (I := Iₘ) (M := M) (n := n) (pos := pos) (Nmin := Nmin)
      (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (test : X → Par) (smooth : ContDiff ℝ ∞ test) (dim : Module.finrank ℝ X ≤ n+5) :
    let root := fixedSlowRoot (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse
    ∀ᵐ p : Fin k → ℝ,∀ t : X,let a := coord p+test t
      a∈Metric.closedBall (0 : Par) r → ∀ u v : Ang×Nrm x,
        u.2≠0 → v.2≠0 → root a u → root a v →
        (fun j => (u.1 j : Real.Angle))=(fun j => (v.1 j : Real.Angle)) ∧
          Submodule.span ℝ {u.2}=Submodule.span ℝ {v.2} := by
  intro root
  filter_upwards [finiteTest_twoRoot_null (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    seed D raw z m ρ sf θ d ds b g lo hi ε δ C x pulse coord
    hn hiRef r κ rank frames test smooth dim] with p hp
  intro t a ha u v hu hv h₀ h₁
  have vu : v.2∈Submodule.span ℝ {u.2} := by
    by_contra bad
    exact (hp t ha u v h₀ h₁).1 ⟨hu,bad⟩
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp vu
  have cn : c≠0 := by
    rintro rfl
    exact hv (by simpa using hc.symm)
  have h₁' : root a (v.1,u.2) :=
    (fixedSlowRoot.rescale_left (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
      seed D raw z m ρ sf θ d ds b lo hi ε δ C x pulse cn).mp
      (by simpa only [hc,Prod.mk.eta] using h₁)
  constructor
  · by_contra diff
    exact (hp t ha u (v.1,u.2) h₀ h₁').2 ⟨hu,rfl,diff⟩
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      intro y hy
      obtain rfl : y=u.2 := Set.mem_singleton_iff.mp hy
      apply Submodule.mem_span_singleton.mpr
      exact ⟨c⁻¹,by rw [← hc,smul_smul,inv_mul_cancel₀ cn,one_smul]⟩
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr vu)

#print axioms finiteTest_unique_projective_root
#print axioms finiteTest_twoRoot_null
end CriticalEmbedding.Coefficients.FlagStarRows

