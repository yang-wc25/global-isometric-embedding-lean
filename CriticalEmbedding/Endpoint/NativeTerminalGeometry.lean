import CriticalEmbedding.Endpoint.NativePaymentValidity
import CriticalEmbedding.Installation.TangentLift

/-!
# The normal displacement and tangent lift of the same native chart

The full terminal primitive, including every signed strong column,
takes values in the transported normal of the actual post-pulse map.
The tangent inverse reads that map's own derivative. Positive reserves
in the original TB07 preterminal chart give the injectivity needed at
every point where the terminal estimates are observed.
-/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace CriticalEmbedding.Endpoint

open Set Function Filter Manifold Bundle GlobalEmbedding.Paper GlobalEmbedding.NormalPolar
open Installation Installation.FiniteInstallationFamily Installation.TerminalMetricBudget
open Installation.FiniteStageMetricBudget (prefixRatio totalRatio)
open Installation.TerminalMetricBudget.InstalledPacket Installation.TerminalShapeBudget
open Installation.NativeAccelerationJets Installation.NativeCircleJets Installation.FirstJetClass
open Convergence Convergence.Smoothing CriticalEmbedding.NewBatch09
open scoped Classical BigOperators ContDiff Topology InnerProductSpace

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "IM" n:arg => 𝓘(ℝ,EuclideanSpace ℝ (Fin n))

section Lift

variable {n N d : ℕ} {Reg Lab Donor Copy : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]

/-- Store the right inverse of the derivative of the nominated old map
at the material argument of this same window. Its entry does not refer
to any previously purchased or independently placed inverse. -/
def withNativeTangentLift (w : Window Reg Lab Donor Copy n d N) :
    Window Reg Lab Donor Copy n d N :=
  {w with lift:=fun x => freeGramRightInverse (fderiv ℝ w.old (undoTerminalPoint w x))}

theorem withNativeTangentLift_actual (w : Window Reg Lab Donor Copy n d N) :
    let v := withNativeTangentLift w
    ∀ y (ξ : StrongDual ℝ (Eu n)),
      v.lift (v.point y) ((InnerProductSpace.toDual ℝ (Eu n)).symm ξ)=dualTangentLift (fderiv ℝ v.old y) ξ := by
  intro v y ξ
  change freeGramRightInverse (fderiv ℝ w.old (undoTerminalPoint w (w.point y))) _=_
  simp only [undoTerminalPoint_left,dualTangentLift,v,withNativeTangentLift]

/-- Restoring the tangent inverse leaves all occurrence prices indexed
by precisely the original scheme. In particular the normal output and
the signed donor scalar of every name are unchanged. -/
theorem withNativeTangentLift_normal (w : Window Reg Lab Donor Copy n d N) :
    let v := withNativeTangentLift w
    v.normal=w.normal ∧ v.b=w.b ∧ v.main=w.main ∧ v.plan=w.plan ∧
    v.donorColumn=w.donorColumn ∧ v.donorStrength=w.donorStrength ∧ v.old=w.old :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Lift

section Normal

variable {n N m : ℕ} {Reg Ord Res Ax Mode Site Donor Copy : Type*}
  [Fintype Reg] [Fintype Donor] [Fintype Copy]
  {W : EuclideanSpace ℝ (Fin n) → Type*}
  [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]

/-- Both projectors of the actual installed packet map into the
subspace carrying its full split reader. The two harmonic orders and
all subsequent linear combinations can be arbitrary. -/
theorem carriedMain_transport_mem (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N) (receive : Ax → Fin (m+1))
    (x : Eu n) (S : Submodule ℝ (Eu N)) (placed : ∀ z, L x z∈S)
    (i : Label data) (v : Eu N) :
    (carriedMainPacket T data L receive).transport i x v∈S := by
  cases i with
  | inl r =>
    change terminalWeakReader (L x) ((terminalWeakReader (L x)).toContinuousLinearMap.adjoint v)∈S
    exact placed _
  | inr a =>
    change (inner ℝ (terminalNamedAxis (L x) (receive a.1)) v) • terminalNamedAxis (L x) (receive a.1) ∈ S
    exact S.smul_mem _ (placed _)

/-- The full installed primitive and the strong remainder use the same
normal subspace at this material point. No disjointness or sign
assumption on the paid occurrences is used. -/
theorem carriedTerminalWindow_normal_mem (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (L : ∀ x, WithLp 2 (Eu (m+1) × W x) →ₗᵢ[ℝ] Eu N)
    (receive : Ax → Fin (m+1)) (pay : Donor → Fin m) (phase strength : Fin (m+1) → Eu n → ℝ)
    (physical : Eu n → Eu N) (initial : Window Reg (Label data) Donor Copy n N N)
    (y : Eu n) (S : Submodule ℝ (Eu N)) (placed : ∀ z, L (initial.point y) z∈S) :
    let w := carriedTerminalWindow T data L receive pay phase strength physical initial
    w.normal y∈S := by
  intro w
  apply S.add_mem
  · change (∑ i : Label data, w.main.mask i (w.point y) • w.main.transport i (w.point y) _)∈S
    apply S.sum_mem
    intro i _
    exact S.smul_mem _ (carriedMain_transport_mem T data L receive (w.point y) S placed i _)
  · apply S.smul_mem
    change (∑ j : Donor, w.b j y • w.donorColumn j y)∈S
    apply S.sum_mem
    intro j _
    exact S.smul_mem _ (placed _)

end Normal

section Chart

variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]

/-- The differential and its normal at an actual physical coordinate
are determined by the installed chart map. This uses the two-sided
chart identity only on the open set supplied by the finite family. -/
theorem inChart_final_differential (st : State M N) (loc : State (Eu n) N)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (opened : IsOpen U) (inside : U⊆e.target) (read : st.InChart loc e U)
    (reg : ContDiffOn ℝ ∞ loc.F U) (x : Eu n) (hx : x∈U) :
    ContDiffAt ℝ ∞ (st.F ∘ (e.symm : Eu n → M)) x ∧
    fderiv ℝ (st.F ∘ (e.symm : Eu n → M)) x=fderiv ℝ loc.F x ∧
    normalSpace (I:=IM n) st.F (e.symm x) = Installation.PolarGap.firstJetNormal (fderiv ℝ loc.F x) := by
  have localRead := read.map_eq.eventuallyEq_of_mem (opened.mem_nhds hx)
  have coord : ContDiffAt ℝ ∞ (st.F ∘ (e.symm : Eu n → M)) x :=
    (reg.contDiffAt (opened.mem_nhds hx)).congr_of_eventuallyEq localRead
  have hs := e.map_target (inside hx)
  have hit := e.right_inv (inside hx)
  have smooth : ContMDiffAt (IM n) 𝓘(ℝ,Eu N) ∞ (st.F ∘ (e.symm : Eu n → M)) (e (e.symm x)) :=
    hit.symm ▸ coord.contMDiffAt
  have md : MDifferentiableAt (IM n) 𝓘(ℝ,Eu N) st.F (e.symm x) := by
    apply ((smooth.comp _ (contMDiffAt_of_mem_maximalAtlas he hs)).mdifferentiableAt (by simp)).congr_of_eventuallyEq
    filter_upwards [e.open_source.mem_nhds hs] with u hu
    simp only [Function.comp_apply,e.left_inv hu]
  refine ⟨coord,localRead.fderiv_eq,?_⟩
  rw [← chart_firstJetNormal_eq st.F e he x (inside hx) md,localRead.fderiv_eq]

/-- Use the true lower singular-value reserve at the last chart stage,
and transfer it through the terminal rescaling. An old immersion proof
is not required as a separate input at native coordinates. -/
theorem inChart_final_native_jet (st : State M N) (loc : State (Eu n) N)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (opened : IsOpen U) (inside : U⊆e.target) (read : st.InChart loc e U)
    (reg : ContDiffOn ℝ ∞ loc.F U) (B a : ℝ) (ha : 0<a)
    (lower : ∀ x∈U, fderiv ℝ loc.F x∈firstJets B a)
    (center : Eu n) (s : Installation.TerminalMetricBudget.Scale) (y : Eu n) (hy : center+(s:ℝ) • y∈U) :
    let old := nativePosition (st.F ∘ (e.symm : Eu n → M)) center s
    Injective (fderiv ℝ old y) ∧
      normalSpace (I:=IM n) st.F (e.symm (center+(s:ℝ) • y))=(LinearMap.range (fderiv ℝ old y).toLinearMap)ᗮ := by
  intro old
  let x := center+(s:ℝ) • y
  obtain ⟨coord,jet,normal⟩ := inChart_final_differential st loc e he U opened inside read reg x hy
  have same : fderiv ℝ old y=fderiv ℝ loc.F x :=
    (nativePosition_fderiv _ center s y (coord.differentiableAt (by simp))).trans jet
  rw [same]
  exact ⟨UniformPolar.injective_of_lower _ a ha (lower x hy).2,normal⟩

end Chart

section Family

variable {n d m k : ℕ} {M Reg Ord Res Ax Mode Site Donor Copy : Type*}
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  [Fintype Reg] [Fintype Donor] [Fintype Copy]

private theorem reserve_positive (B a : ℝ) (ha : 0<a) (j : ℕ) :
    0<(ordinaryReserves B a j).2 := by
  induction j with
  | zero => exact ha
  | succ j ih => exact half_pos ih

/-- Every vector of the genuinely realized split is normal to the last
map, independently of whether a particular old weak selector vanishes.
Here all directions in the horizontal factor are already in the normal
of the reference map by their fiber type. -/
theorem realizedTerminalSplit_mem (data : Recipe M m k)
    (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff (IM n) 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff (IM n) 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hw : ∀ i x, data.weight i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (weight : ∀ i x, |data.weight i x|≤1)
    (unit : ∀ i x, data.weight i x≠0 → inner ℝ (weak i x) (weak i x)=1)
    (r : Fin m → Installation.FiniteInstallationFamily.Scale) (μ : Fin m → ℝ)
    (rp : Installation.FiniteInstallationFamily.Scale) (up : ℝ) :
    let cols := actualGraphColumns data P u b δ hi door weak hw
    let F := Reference.referenceGraph u b δ
    let st := realize (n:=n) data cols F r μ rp up
    ∀ (doors : ∀ j ≤ m, ProjectionDoor (n:=n) (st j).F (st (j+1)).F) x z,
      realizedTerminalSplit data P u b δ hu hb hi door weak hw weight unit r μ rp up doors x z ∈
        normalSpace (I:=IM n) (st (m+1)).F x := by
  intro cols F st doors x z
  let valid := actualGraphColumns_valid data P u b δ hu hb hi door weak hw weight unit
  let carried := realize_carries data cols F r μ rp up valid doors (m+1)
  let seed := terminalGraphSeed P u b δ hu hb hi door x z
  exact carried.mem x seed.val seed.property

/-- Three geometric validity fields and the actual donor-column bounds,
on the stage returned by the finite history. The only differential
estimates read here are its chart identity, smooth post-pulse map and
the lower first-jet reserve already produced in that chart. -/
theorem realizedTerminalWindow_geometry (data : Recipe M m k)
    (P u : M → Eu d) (b : M → Eu (m+1)) (δ : ℝ)
    (hu : ContMDiff (IM n) 𝓘(ℝ,Eu d) ∞ u) (hb : ContMDiff (IM n) 𝓘(ℝ,Eu (m+1)) ∞ b)
    (hi : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,Eu d) u x))
    (door : ProjectionDoor (n:=n) P u) (weak : Fin k → M → Eu d)
    (hw : ∀ i x, data.weight i x≠0 → weak i x∈normalSpace (I:=IM n) P x)
    (weight : ∀ i x, |data.weight i x|≤1)
    (unit : ∀ i x, data.weight i x≠0 → inner ℝ (weak i x) (weak i x)=1)
    (r : Fin m → Installation.FiniteInstallationFamily.Scale) (μ : Fin m → ℝ)
    (rp : Installation.FiniteInstallationFamily.Scale) (up : ℝ)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (opened : IsOpen U) (inside : U⊆e.target)
    (localState : State (Eu n) (d+(m+1))) (B a : ℝ) (ha : 0<a)
    (reg : ContDiffOn ℝ ∞ localState.F U)
    (first : ∀ x∈U, fderiv ℝ localState.F x∈firstJets (ordinaryReserves B a (m+1)).1 (ordinaryReserves B a (m+1)).2)
    (T : TerminalFourierData Reg Res Mode (Eu n) (fun x => normalSpace (I:=IM n) P (e.symm x)))
    (four : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n)) (receive : Ax → Fin (m+1)) (pay : Donor → Fin m)
    (initial : Window Reg (Label four) Donor Copy n (d+(m+1)) (d+(m+1))) (onChart : MapsTo initial.point initial.domain U) :
    let cols := actualGraphColumns data P u b δ hi door weak hw
    let F := Reference.referenceGraph u b δ
    let st := realize (n:=n) data cols F r μ rp up
    ∀ (doors : ∀ j ≤ m, ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
      (st (m+1)).InChart localState e U →
      let post := st (m+1)
      let inv := (e.symm : Eu n → M)
      let L := fun x : Eu n => realizedTerminalSplit data P u b δ hu hb hi door weak hw weight unit r μ rp up doors (inv x)
      let w := withNativeTangentLift (carriedTerminalWindow T four L receive pay (terminalHistoryPhase data inv)
        (terminalHistoryStrength data cols (st m) rp inv) (post.F ∘ inv) initial)
      (∀ y∈w.domain, ∀ ξ : StrongDual ℝ (Eu n),
        w.lift (w.point y) ((InnerProductSpace.toDual ℝ (Eu n)).symm ξ)=dualTangentLift (fderiv ℝ w.old y) ξ) ∧
      (∀ y∈w.domain, Injective (fderiv ℝ w.old y)) ∧
      (∀ y∈w.domain, w.normal y∈(LinearMap.range (fderiv ℝ w.old y).toLinearMap)ᗮ) ∧
      (∀ j y, ‖w.donorColumn j y‖=1) ∧
      (∀ j y, w.donorColumn j y=post.read (cols.measured (pay j)) (inv (w.point y))) := by
  intro cols F st doors read post inv L w
  let bare := carriedTerminalWindow T four L receive pay (terminalHistoryPhase data inv)
    (terminalHistoryStrength data cols (st m) rp inv) (post.F ∘ inv) initial
  have jet (y : Eu n) (hy : y∈w.domain) :=
    inChart_final_native_jet post localState e he U opened inside read reg _ _ (reserve_positive B a ha (m+1))
      first initial.center initial.scale y (onChart hy)
  refine ⟨fun y _ ξ => withNativeTangentLift_actual bare y ξ,fun y hy => (jet y hy).1,?_,?_,?_⟩
  · intro y hy
    let H := normalSpace (I:=IM n) post.F (inv (w.point y))
    have normal := carriedTerminalWindow_normal_mem T four L receive pay (terminalHistoryPhase data inv)
      (terminalHistoryStrength data cols (st m) rp inv) (post.F ∘ inv) initial y H
      (realizedTerminalSplit_mem data P u b δ hu hb hi door weak hw weight unit r μ rp up doors (inv (w.point y)))
    exact (jet y hy).2 ▸ normal
  · intro j y
    exact terminalNamedAxis_norm (L (w.point y)) (pay j).castSucc
  · intro j y
    change realizedTerminalSplit data P u b δ hu hb hi door weak hw weight unit r μ rp up doors (inv (w.point y))
      (WithLp.toLp 2 ((EuclideanSpace.basisFun (Fin (m+1)) ℝ) (pay j).castSucc,0))=_
    rw [realizedTerminalSplit_apply,map_zero,add_zero,graphVerticalReader_basis] <;> rfl

end Family

section Prices

variable {J n N d : ℕ} {Reg Lab Donor Copy M : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy]
  [TopologicalSpace M] [ChartedSpace (Eu n) M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]

/-- The inverse material-coordinate assignment used by the tangent
reader is also a right inverse, on the entire coordinate domain. -/
theorem point_undoTerminalPoint (w : Window Reg Lab Donor Copy n d N) (x : Eu n) :
    w.point (undoTerminalPoint w x)=x := by
  change w.center+(w.scale:ℝ) • ((w.scale:ℝ)⁻¹ • (x-w.center))=x
  rw [smul_smul,mul_inv_cancel₀ w.scale.property.ne',one_smul]
  abel

/-- Pull the two old-map fields in Window.Valid directly from the final
post-pulse chart budget. The terminal width is bounded by the preceding
width and the resulting jet bound retains the recorded C of that
finite installation. -/
theorem native_window_old_prices (w : Window Reg Lab Donor Copy n d N) (st : State M N) (loc : State (Eu n) N)
    (e : OpenPartialHomeomorph M (Eu n)) (he : e∈IsManifold.maximalAtlas (IM n) ∞ M)
    (U : Set (Eu n)) (opened : IsOpen U) (inside : U⊆e.target) (read : st.InChart loc e U)
    (reg : ContDiffOn ℝ ∞ loc.F U) (nativeOpen : IsOpen w.domain) (observed : w.observations⊆w.domain)
    (points : MapsTo w.point w.domain U) (prev : Installation.FiniteInstallationFamily.Scale)
    (small : (w.scale:ℝ)≤prev) (C : ℝ) (hC : 0≤C)
    (paid : WeightedJetBound (J+2) prev U (fderiv ℝ loc.F) C) :
    let physical := st.F ∘ (e.symm : Eu n → M)
    let v := withNativeTangentLift {w with old:=nativePosition physical w.center w.scale,oldPrice:=C}
    ContDiffOn ℝ 2 v.old v.domain ∧
      JetBudget J Installation.DonorGramJets.nativeScale v.domain v.observations (fderiv ℝ v.old) v.oldPrice ∧
      ∀ x∈U, v.lift x=freeGramRightInverse (fderiv ℝ loc.F x) := by
  intro physical v
  have fSmooth : ContDiffOn ℝ ∞ physical U := reg.congr (fun _ hx => read.map_eq hx)
  have localJet (x : Eu n) (hx : x∈U) : fderiv ℝ physical x=fderiv ℝ loc.F x :=
    (read.map_eq.eventuallyEq_of_mem (opened.mem_nhds hx)).fderiv_eq
  have pulled (y : Eu n) (hy : w.point y∈U) : fderiv ℝ v.old y=fderiv ℝ loc.F (w.point y) :=
    (nativePosition_fderiv physical w.center w.scale y
      ((fSmooth.contDiffAt (opened.mem_nhds hy)).differentiableAt (by simp))).trans (localJet _ hy)
  have affine : ContDiff ℝ ∞ w.point := contDiff_const.add (contDiff_id.const_smul _)
  refine ⟨?_,?_,?_⟩
  · have composed : ContDiffOn ℝ ∞ (physical ∘ w.point) w.domain :=
      fSmooth.comp affine.contDiffOn points
    change ContDiffOn ℝ 2 (fun y => (w.scale:ℝ)⁻¹ • (physical (w.point y)-physical w.center)) w.domain
    exact ((composed.sub contDiffOn_const).const_smul _).of_le (by simp)
  · have hreg : ContDiffOn ℝ ∞ (fderiv ℝ loc.F) U := reg.fderiv_of_isOpen opened (by simp)
    have budget : JetBudget J prev U (w.point '' w.observations) (fderiv ℝ loc.F) C := by
      refine ⟨hreg.of_le (by simp),hC,?_⟩
      intro j hj x hx
      obtain ⟨y,hy,rfl⟩ := hx
      exact paid.2 j (by omega) _ (points (observed hy))
    have native := lastPhysicalBudget_native w U prev small points (fderiv ℝ loc.F) C budget
    have same : EqOn (fderiv ℝ v.old) (fderiv ℝ loc.F ∘ w.point) w.domain :=
      fun y hy => pulled y (points hy)
    refine ⟨native.1.congr (fun _ hy => same hy),native.2.1,?_⟩
    intro j hj y hy
    rw [((same.eventuallyEq_of_mem (nativeOpen.mem_nhds (observed hy))).iteratedFDeriv ℝ j).eq_of_nhds]
    exact native.2.2 j hj y hy
  · intro x hx
    let z := undoTerminalPoint w x
    have hit : w.point z=x := point_undoTerminalPoint w x
    have here : w.point z∈U := hit.symm ▸ hx
    have same : fderiv ℝ v.old z=fderiv ℝ loc.F x := (pulled z here).trans (congrArg (fderiv ℝ loc.F) hit)
    exact congrArg freeGramRightInverse same

/-- The entire tangent transport has a paid positive previous-width
budget on the same chart. This price uses the real lower singular-value
reserve and the old derivative budget. It precedes the choice of a
particular covector field in the terminal funding plan. -/
theorem actual_lift_material_price (physical : Eu n → Eu N) (U : Set (Eu n)) (opened : IsOpen U)
    (smooth : ContDiffOn ℝ ∞ physical U) (B a bill : ℝ) (ha : 0<a) (hb : 0≤bill)
    (lower : ∀ x∈U, fderiv ℝ physical x∈firstJets B a)
    (prev : Installation.FiniteInstallationFamily.Scale)
    (jets : WeightedJetBound J prev U (fderiv ℝ physical) bill) :
    let A := fun z => freeGramRightInverse (fderiv ℝ physical z)
    let price := 2^J*bill*GlobalEmbedding.Continuation.slowInverseMajorant (a^2)⁻¹ (2^J*bill^2) J
    ContDiffOn ℝ ∞ A U ∧ WeightedJetBound J prev U A price := by
  intro A price
  have reserve (x : Eu n) (hx : x∈U) (v : Eu n) : a^2*‖v‖^2≤‖fderiv ℝ physical x v‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg ha.le (norm_nonneg _)) ((lower x hx).2 v) _
  obtain ⟨regular,bounds⟩ := GlobalEmbedding.Continuation.actual_freeGramRightInverse_slow_jets
    (fderiv ℝ physical) U opened (smooth.fderiv_of_isOpen opened (by simp))
    J prev (a^2) bill prev.property (sq_pos_of_pos ha) hb reserve jets.2
  have positive : 0 ≤ price := mul_nonneg (mul_nonneg (by positivity) hb)
    (GlobalEmbedding.Continuation.slowInverseMajorant_nonneg (by positivity) (by positivity) J)
  exact ⟨regular,positive,bounds⟩

end Prices

section OriginalData

open Coefficients Coefficients.Continuation Coefficients.FlagStarRows Coefficients.NativeStress
open Coefficients.DenseFundedCharacters Coefficients.DenseRewrittenFunding
open Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup Incidence.SharpBaseline
open Incidence.FundedInventory Incidence.FundedGraph Incidence.FundedBaseline Incidence.PhysicalRegister
open Installation.ElectedHarmonics Stress Matrix MeasureTheory Incidence.DetectorElection
open scoped AtlasParameterInstances

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (Eu n) M]
  [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M] [CompactSpace M]
  {pos : 0<n} («D» : NativeInventory 𝓘(ℝ,EuclideanSpace ℝ (Fin n)) M n pos) {Nmin : Fin 2 → ℕ}
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Ax" => Fin («D».beforePulse+1)

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

/-- The same native inventory satisfies the two integer inputs of the
H2 preterminal theorem and determines its critical ambient dimension.
No choice of material scale or number of charts occurs here. -/
theorem absolute_native_family_room (hn : absoluteTerminalPaymentThreshold≤n) :
    7≤n ∧ «D».beforePulse+1=(n-2)*(n-1)/2 ∧ (2*n-1)+(«D».beforePulse+1)=criticalDim n := by
  have dim := absoluteTerminalPayment_dimensions hn
  have large := dim.source
  refine ⟨by omega,?_,?_⟩
  · exact «D».heldCount.trans (by simpa [Nat.sub_sub,Nat.mul_comm] using Nat.choose_two_right (n-1))
  · rw [«D».heldCount,fundedSlots_eq_vertical]
    exact dim.exactTarget

/-- The four-part datum preceding the fit of the ordinary and pulse
amplitudes already satisfies the original H2 smoothness and separation
entry. Its unit amplitudes and ratios are precisely the fields
overwritten by the fitted family. The phases, masks, cuts and code
are the real material data of the fixed integer election. -/
theorem native_four_part_family_entry {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E:=Eu n) f)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (f₀ : «D».Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ (Eu n))
    (g : ContMDiffRiemannianMetric (IM n) ∞ (Eu n) (TangentSpace (IM n) : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (d ds : Site → M → ℝ)
    (regular : (∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (sf i)) ∧ (∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (ds i)) ∧
      ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (d s))
    (lo hi δ ε : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (cand : NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lo hi C code z m) :
    let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let row (x : M) (i : Ax) := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
    let Φ := solvedScalarFamily (nativeMeasuring «D») ds row ε
    let T := nativeFourierTable «D» raw z seed (id : M → M)
    let H := nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code (fun _ => 1) 1 1
      (fun _ _ => 1) (fun _ => 1) (fun _ => 1)
    ContMDiff (IM n) 𝓘(ℝ,Ax → ℝ) ∞ Φ →
      H.ordinary=Finset.univ ∧ T.RowSeparation H ∧ T.install H=H ∧ (T.install H).Smooth (n:=n) := by
  intro raw row Φ T H smooth
  obtain ⟨sep,fixed,_⟩ := NativeFourierCandidate.reference_fourier_mean «D» z seed 35 f₀ t b g ρ sf θ sw d ds lo hi
    C code m cand ε δ (fun _ => 1) 1 1 (fun _ _ => 1) (fun _ => 1) (fun _ => 1)
  have hr (j : «D».Inputs) : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (raw j) :=
    (hf j).add (finiteJetField_contMDiff «D».atlas («D».jetCoordinates t) j)
  have phase (i : Ax) : ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (fun x => Φ x i) :=
    (ContinuousLinearMap.proj i : (Ax → ℝ) →L[ℝ] ℝ).contMDiff.comp smooth
  refine ⟨rfl,sep,fixed,?_⟩
  rw [fixed]
  exact ⟨fun _ _ => contMDiff_const,fun i _ => phase i.castSucc,contMDiff_const,contMDiff_const,
    phase (Fin.last «D».beforePulse),fun j _ => installedOptionalMask_smooth «D» sf ds regular.1 regular.2.1 j,
    fun _ _ => contMDiff_const,fun j _ => installedOptionalScalar_smooth «D» raw z hr j,
    fun _ _ s _ => regular.2.2 s,fun _ _ => linearMaterialPotential_smooth _ _ (fun _ => hr _),
    fun _ _ => linearMaterialPotential_smooth _ _ (fun _ => hr _)⟩

private theorem reciprocal_recipe_bound (w C : ℝ) (lo : 0≤w) (hi : w≤1) (hC : 1≤C) :
    |(1-w+w/C)⁻¹|≤C := by
  have cp : 0<C := zero_lt_one.trans_le hC
  have h : 0<1-w+w/C := by
    by_cases edge : w=1
    · rw [edge,sub_self,zero_add]
      exact one_div_pos.mpr cp
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne hi edge)) (div_nonneg lo cp.le)
  rw [abs_of_pos (inv_pos.mpr h),inv_eq_one_div]
  apply (div_le_iff₀ h).mpr
  calc
    1 ≤ 1+(C-1)*(1-w) := le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hi))
    _ = C*(1-w+w/C) := by field_simp [cp.ne'] <;> ring

/-- Supply the complete fitted-recipe and local waveform inputs at
the reference chosen by H2. The four actual unit directions are the
ones read from that reference's normal seed. The physically fitted
ordinary amplitude is bounded even when several inner sites share a
target. This supplies the input before the ordinary widths are bought. -/
theorem native_four_part_recipe_inputs {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E:=Eu n) f)
    (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds σ : Site → M → ℝ)
    (reg : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (σ s) ∧ range (σ s)⊆Icc 0 1)
    (ε δ strength : ℝ) (hs : 1≤strength)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ) :
    let H := nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code (fun _ => 1) 1 1
      (fun _ _ => 1) (fun _ => 1) (fun _ => 1)
    ∃ (weight : Fin 4 → M → ℝ) (v : Fin 4 → M → ReferenceAmbient n),
      let recipe := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
      let ell (i : Fin «D».beforePulse) := donorFraction σ upperSiteLabel i.castSucc
      recipe.phase=H.ordinaryPhase ∧ recipe.pulsePhase=H.pulsePhase ∧
      (∀ i x, ell i x ∈ Icc (0:ℝ) 1) ∧ (∀ i x, recipe.amplitude i x=(1-ell i x+ell i x/strength)⁻¹) ∧
      (∀ i x, |recipe.amplitude i x|≤strength) ∧ (∀ x, recipe.pulseAmplitude x=1) ∧
      (∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (recipe.amplitude i)) ∧
      (∀ j, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (recipe.weight j)) ∧
      (∀ j, ContMDiff (IM n) 𝓘(ℝ,ReferenceAmbient n) ∞ (fun x => recipe.weight j x • v j x)) ∧
      (∀ j x, recipe.weight j x≠0 → v j x∈normalSpace (I:=IM n) f x) ∧
      (∀ j x, |recipe.weight j x|≤1) ∧
      (∀ j x, recipe.weight j x≠0 → inner ℝ (v j x) (v j x)=1) ∧ (∀ x, ∑ j, recipe.weight j x=1) := by
  intro H
  obtain ⟨weight,v,weightSmooth,bounds,total,normal,unit,weighted⟩ := referencePulse_materials seed
  refine ⟨weight,v,?_⟩
  intro recipe ell
  have rangeEll (i : Fin «D».beforePulse) (x : M) : ell i x ∈ Icc (0:ℝ) 1 :=
    donorFraction_range σ (fun s => (reg s).2) upperSiteLabel i.castSucc x
  exact ⟨rfl,rfl,rangeEll,fun _ _ => rfl,
    fun i x => reciprocal_recipe_bound _ strength (rangeEll i x).1 (rangeEll i x).2 hs,fun _ => rfl,
    fun i => physicalDonorWeight_smooth σ (fun s => (reg s).1) (fun s => (reg s).2) upperSiteLabel
      (zero_lt_one.trans_le hs) i.castSucc,weightSmooth,weighted,fun j x _ => normal j x,
    fun j x => (bounds j x).2,unit,total⟩

private abbrev fittedHistoryBalance {steps : ℕ} {Reg Res Axis Mode Label₀ : Type*}
    {W : M → Type*} [Fintype Reg] [∀ x, NormedAddCommGroup (W x)] [∀ x, InnerProductSpace ℝ (W x)]
    (T : TerminalFourierData Reg Res Mode M W)
    (H : SlowDebit.FourPartData (Fin steps) Res Axis Mode Label₀ M)
    (g : Reference.Draft.Metric n M) (Dmax : ℝ) (recipe : Recipe M steps 4)
    (f : M → ReferenceAmbient n) (v : Fin 4 → M → ReferenceAmbient n)
    (hv : ∀ j x, recipe.weight j x≠0 → v j x∈normalSpace (I:=IM n) f x) : Prop :=
  ∀ (ratios : Fin (steps+1) → ℝ) (τ : ℝ), (∀ i, 0<ratios i ∧ ratios i≤1) → 0<τ → τ≤1 →
  let energy := fun x => referencePulseEnergy (n:=n) recipe f v hv x (2*Real.pi)
  let actual : SlowDebit.FourPartData (Fin steps) Res Axis Mode Label₀ M := {H with
    ordinaryWeight := recipe.amplitude
    pulseAmplitude := recipe.pulseAmplitude
    pulseEnergy := energy
    ordinaryRatio := fun i => prefixRatio ratios i.castSucc
    pulseRatio := prefixRatio ratios (Fin.last steps)
    terminalRatio := totalRatio τ ratios}
  ∀ A : ℝ, Phase1.IsSmoothSymmetricTensor ((T.install actual).family (n:=n) A) ∧
    (∀ x u, |(T.install actual).family A x u u|≤Dmax*A^2*g.inner x u u) ∧
    ∀ (r₀ : FiniteInstallationFamily.Scale) (r : Fin steps → FiniteInstallationFamily.Scale)
      (s sTerm : FiniteInstallationFamily.Scale),
      (∀ i, (r i:ℝ)=(r₀:ℝ)*prefixRatio ratios i.castSucc) →
      (s:ℝ)=(r₀:ℝ)*prefixRatio ratios (Fin.last steps) →
      (sTerm:ℝ)=(r₀:ℝ)*totalRatio τ ratios →
      let L := A/(r₀:ℝ)
      let μ (i : Fin steps) := L*(r i:ℝ)
      let up := L*(s:ℝ)
      (∀ i, μ i=A*actual.ordinaryRatio i) ∧ up=A*actual.pulseRatio ∧ L*(sTerm:ℝ)=A*actual.terminalRatio ∧
      ∀ (bank : InitialColumns M (criticalDim n) steps 4) (F : M → Eu (criticalDim n)),
        bank.Valid (n:=n) recipe F →
        (∀ j ≤ steps, ProjectionDoor (n:=n) (historyMap (n:=n) recipe bank F r μ s up j)
          (historyMap (n:=n) recipe bank F r μ s up (j+1))) →
        (∀ x, PulseCompanion.energy (2*Real.pi) (fun t => pulseK recipe bank (start F) (x,t))=energy x) →
        let maps := historyMap (n:=n) recipe bank F r μ s up
        let hd := historyDebit (n:=n) recipe bank F r μ s up
        let slope := historySlope μ up
        let μTerm := L*(sTerm:ℝ)
        ∀ x (u w : TangentSpace (IM n) x),
          let terminal := formalTrigMean (T.residualGram actual A x u w) +
            ∑ i∈actual.axes, formalTrigMean (T.masterGram actual A i x u w)
          (T.install actual).family A x u w - (∑ j∈Finset.range (steps+1), hd j x u w)=terminal ∧
          (0<A → originalResidual g (maps (steps+1)) x u w/μTerm^2 =
            (originalResidual g F x u w-(T.install actual).family A x u w+terminal)/μTerm^2 -
              ∑ j∈Finset.range (steps+1), (slope j/μTerm)^2 *
                ActualMetricHistory.stageError maps hd slope j x u w)

/-- Apply the actual fitted four-part estimate to the source data of
the election. The single positive cost is chosen before all later
ratios and histories. The terminal contribution keeps both tangent
slots, the original finite register and the actual pulse energy of the
same carried recursion. -/
theorem native_installed_four_part_debit {f : M → ReferenceAmbient n} (seed : UnitReferenceSeed (E:=Eu n) f)
    (smoothF : ContMDiff (IM n) 𝓘(ℝ,ReferenceAmbient n) ∞ f)
    (injF : ∀ x, Injective (mfderiv (IM n) 𝓘(ℝ,ReferenceAmbient n) f x))
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (f₀ : «D».Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters «D».atlas «D».Inputs)) → ℝ)
    (b : Module.Basis (Fin n) ℝ (Eu n))
    (g : ContMDiffRiemannianMetric (IM n) ∞ (Eu n) (TangentSpace (IM n) : M → Type _))
    (ρ sf : OldLine n → M → ℝ) (θ sw : Fin 2 → M → ℝ) (d ds σ : Site → M → ℝ)
    (regular : (∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (sf i)) ∧ (∀ i, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (ds i)) ∧
      ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (d s))
    (regσ : ∀ s, ContMDiff (IM n) 𝓘(ℝ,ℝ) ∞ (σ s) ∧ range (σ s)⊆Icc 0 1)
    (lo hi δ ε strength : ℝ) (hs : 1≤strength)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
    (cand : NativeFourierCandidate «D» 35 f₀ t b g ρ sf θ sw d ds lo hi C code z m) :
    let raw := affineGlobalField «D».atlas f₀ («D».jetCoordinates t)
    let row (x : M) (i : Ax) := restoredScalarList pos (fundedTorusAxis n) z m «D».name ρ θ raw i x
    let Φ := solvedScalarFamily (nativeMeasuring «D») ds row ε
    let T := nativeFourierTable «D» raw z seed (id : M → M)
    let H := nativeSlowDebit «D» raw z m ρ sf θ d ds ε δ C code (fun _ => 1) 1 1
      (fun _ _ => 1) (fun _ => 1) (fun _ => 1)
    ContMDiff (IM n) 𝓘(ℝ,Ax → ℝ) ∞ Φ →
    ∃ Dmax > (0 : ℝ), ∃ (weight : Fin 4 → M → ℝ) (v : Fin 4 → M → ReferenceAmbient n),
      let recipe := innerPulseRecipe «D» raw z m ρ θ ds σ ε strength weight
      ∃ hv : ∀ j x, recipe.weight j x≠0 → v j x∈normalSpace (I:=IM n) f x,
        fittedHistoryBalance T H g Dmax recipe f v hv := by
  intro raw row Φ T H solved
  obtain ⟨full,sep,_,hH⟩ := native_four_part_family_entry «D» seed z m f₀ hf t b g ρ sf θ sw d ds
    regular lo hi δ ε C code cand solved
  obtain ⟨Dmax,hmax,fit⟩ := exists_installed_four_part_debit 4 T H g full sep hH strength (zero_le_one.trans hs)
  obtain ⟨weight,v,inputs⟩ :=
    native_four_part_recipe_inputs «D» seed raw z m ρ sf θ d ds σ regσ ε δ strength hs C code
  refine ⟨Dmax,hmax,weight,v,?_⟩
  intro recipe
  obtain ⟨ph,pp,_,_,cost,pulse,ampReg,wReg,wvReg,hv,wb,unit,_⟩ := inputs
  refine ⟨hv,?_⟩
  unfold fittedHistoryBalance
  intro ratios τ ht hτ small energy actual A
  have budget := fit ratios τ ht hτ small recipe f v hv ph pp smoothF injF wReg wvReg wb unit ampReg
    contMDiff_const cost (fun x => by rw [pulse x,abs_one]; exact hs) A
  refine ⟨budget.1,budget.2.1,?_⟩
  intro r₀ r s sTerm ordR pulseR termR L μ up
  have sizes := budget.2.2 r₀ r s sTerm ordR pulseR termR
  refine ⟨sizes.1,sizes.2.1,sizes.2.2.1,?_⟩
  intro bank F valid doors energyRead maps hd slope μTerm x u w terminal
  have payment := sizes.2.2.2 bank F valid doors energyRead x u w
  refine ⟨payment,?_⟩
  intro positive
  have hL : 0<L := div_pos positive r₀.property
  have startEq : maps 0=F := congrArg State.F (realize_zero (n:=n) recipe bank F r μ s up)
  have balance := history_original_balance (n:=n) recipe bank F r μ s up g μTerm (mul_pos hL sTerm.property)
    (fun i => mul_pos hL (r i).property) (mul_pos hL s.property) x u w
  change originalResidual g (maps («D».beforePulse+1)) x u w/μTerm^2 =
    (originalResidual g (maps 0) x u w-∑ j∈Finset.range («D».beforePulse+1), hd j x u w)/μTerm^2 -
      ∑ j∈Finset.range («D».beforePulse+1), (slope j/μTerm)^2 * ActualMetricHistory.stageError maps hd slope j x u w at balance
  change (T.install actual).family A x u w - (∑ j∈Finset.range («D».beforePulse+1), hd j x u w)=terminal at payment
  rw [startEq] at balance
  rw [balance, ← payment, sub_add_sub_cancel]

end OriginalData

end CriticalEmbedding.Endpoint
