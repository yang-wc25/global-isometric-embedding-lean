import CriticalEmbedding.Coefficients.NativeOriginalCubicColumns
import CriticalEmbedding.Coefficients.NativeRawSchurGroupContinuation
import CriticalEmbedding.Coefficients.NativeWeakGroupPersistence
import CriticalEmbedding.Coefficients.NativeCubicGroupPersistence

/-! The complete weak evaluations and masked cubic columns of a single
continued group family. The actual reading arrays determine the smaller
window, so membership persists along fixed zeroth-value fibers. -/

noncomputable section
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Module Function Filter MeasureTheory GlobalEmbedding.Paper
open CriticalEmbedding.SignedPencils CriticalEmbedding.SignedPencils.P03 SignedPencilScratch
open scoped Classical ContDiff BigOperators InnerProductSpace MeasureTheory Topology

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open GlobalEmbedding.Paper.SymmetricSquareNorms
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle


open SmallEndpoint Stress NativeStress Equatorial GlobalPolynomialEndpoint GlobalPolynomialEndpoint.UniformEndpoint
  AngularPolynomial HeldHomotopy KernelTransport FrozenNormal ProbeRetraction EnlargedEndpoint PolynomialEndpoint
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.MasterGroup
  Incidence.PhysicalRegister Incidence.FundedInventory Incidence.FundedGraph
  Incidence.FundedBaseline Incidence.BaselineBlocks Incidence.SharpBaseline Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding FundedInertia Installation Installation.ElectedHarmonics
  Installation.MasterSeparationWindow Continuation
open scoped AtlasParameterInstances

private local instance compactAngle : CompactSpace Real.Angle := by
  letI : Fact (0<2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance

private theorem open_spanning_families {J Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] :
    IsOpen {z : J → Y | Submodule.span ℝ (range z)=⊤} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨U,op,here,_,support⟩ := spanning_columns_neighborhood z (univ:Set (J → Y)) isOpen_univ
    (mem_univ _) id (fun j => (continuous_apply j).continuousOn) hz
  exact Filter.mem_of_superset (op.mem_nhds here) (fun _ hw => support _ hw)

/-- Keep both finite tests on one open region and expose its exact
membership criterion for transport along fixed-value fibers. -/
private theorem simultaneous_table_window {Z G I J V W : Type*}
    [TopologicalSpace Z] [Fintype I] [Fintype J] [Fintype G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (wk : Z → I → V) (col : Z → G → J → W) {U : Set Z} {center : Z}
    (op : IsOpen U) (point : center ∈ U) (sw : ContinuousOn wk U) (sc : ContinuousOn col U)
    (ind : LinearIndependent ℝ (wk center)) (full : ∀ j, Submodule.span ℝ (range (col center j)) = ⊤) :
    ∃ A : Set Z, IsOpen A ∧ center ∈ A ∧ A ⊆ U ∧
      ∀ w, w ∈ A ↔ w ∈ U ∧ LinearIndependent ℝ (wk w) ∧
        ∀ j, Submodule.span ℝ (range (col w j)) = ⊤ := by
  let independent := {v : I → V | LinearIndependent ℝ v}
  let spanning := {v : G → J → W | ∀ j, Submodule.span ℝ (range (v j)) = ⊤}
  have opened : IsOpen spanning := by
    have eq : spanning = ⋂ j, (fun v : G → J → W => v j) ⁻¹' {c | Submodule.span ℝ (range c) = ⊤} :=
      Set.ext fun v => by simp only [spanning, mem_iInter, mem_preimage, mem_setOf_eq]
    rw [eq]
    exact isOpen_iInter_of_finite fun j => open_spanning_families.preimage (continuous_apply j)
  let A := U ∩ (fun w => (wk w,col w)) ⁻¹' (independent ×ˢ spanning)
  have openA : IsOpen A := (sw.prodMk sc).isOpen_inter_preimage op
    (isOpen_setOfPred_linearIndependent.prod opened)
  exact ⟨A,openA,⟨point,ind,full⟩,inter_subset_left,fun _ => Iff.rfl⟩

private theorem smooth_raw_group_tables {Z G J X : Type*} [Fintype G] [Fintype J]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set Z}
    (mask : Z → J → ℝ) (β : Z → J → X) (right : G → Z → Fin 2 → X)
    (value : Z → G → X → X → Fin 96 → ℝ)
    (sm : ∀ h, ContDiffOn ℝ ∞ (fun w => mask w h) U)
    (s₁ : ∀ j h ν c, ContDiffOn ℝ ∞ (fun w => value w j (β w h) (right j w ν) c) U)
    (s₂ : ∀ j h k, ContDiffOn ℝ ∞ (fun w => value w j (β w h) (β w h) k) U) :
    ContDiffOn ℝ ∞ (fun w j h ν c k => mask w h *
      (value w j (β w h) (right j w ν) c * value w j (β w h) (β w h) k)) U :=
  contDiffOn_pi.mpr fun j => contDiffOn_pi.mpr fun h => contDiffOn_pi.mpr fun ν =>
    contDiffOn_pi.mpr fun c => contDiffOn_pi.mpr fun k => (sm h).mul ((s₁ j h ν c).mul (s₂ j h k))


private theorem table_independent_of_values {I U V J : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (d : Module.Basis I ℝ U) (T : U →ₗ[ℝ] V) (r : J → Module.Dual ℝ V)
    (vals : J → I → ℝ) (eq : ∀ j, weakBasisRead d T (r j) = vals j)
    (ind : LinearIndependent ℝ vals) : LinearIndependent ℝ r := by
  have rows : weakBasisRead d T ∘ r = vals := funext eq
  exact LinearIndependent.of_comp (weakBasisRead d T) (rows.symm ▸ ind)

private theorem table_independent_at_center {I U V J : Type*}
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (d : Module.Basis I ℝ U) (T : U →ₗ[ℝ] V) (onto : Surjective T)
    (r : J → Module.Dual ℝ V) (ind : LinearIndependent ℝ r)
    (vals : J → I → ℝ) (eq : ∀ j, weakBasisRead d T (r j) = vals j) :
    LinearIndependent ℝ vals := by
  let R := weakBasisRead d T
  have ker : LinearMap.ker R = ⊥ := LinearMap.ker_eq_bot.mpr (weakBasisRead_injective d T onto)
  have independent := ind.map' R ker
  have rows : R ∘ r = vals := funext eq
  rw [← rows]
  exact independent

private theorem table_span_at_center {L R J V : Type*} [AddCommGroup V] [Module ℝ V]
    (table : L → R → J → V) {l l' : L} {r r' : R} (hl : l = l') (hr : r = r')
    (full : Submodule.span ℝ (range (table l' r')) = ⊤) :
    Submodule.span ℝ (range (table l r)) = ⊤ := by
  rw [hl,hr]
  exact full

private theorem smooth_table_pairs {Z X Y K : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {U : Set Z} (pair : Y →L[ℝ] K →L[ℝ] ℝ) {A : Z → X →L[ℝ] X →L[ℝ] Y}
    (sm : ContDiffOn ℝ ∞ A U) {y z : Z → X} {l : Z → K}
    (sy : ContDiffOn ℝ ∞ y U) (sz : ContDiffOn ℝ ∞ z U) (sl : ContDiffOn ℝ ∞ l U) :
    ContDiffOn ℝ ∞ (fun w => pair (A w (y w) (z w)) (l w)) U :=
  (pair.contDiff.comp_contDiffOn ((sm.clm_apply sy).clm_apply sz)).clm_apply sl

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
private theorem smooth_table_weak {Z X Y I J : Type*} [Fintype I] [Fintype J]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set Z}
    (basis : I → Y) {A : Z → Y →L[ℝ] X →L[ℝ] X →L[ℝ] ℝ} (sm : ContDiffOn ℝ ∞ A U)
    (u v : J → Z → X) (su : ∀ j, ContDiffOn ℝ ∞ (u j) U) (sv : ∀ j, ContDiffOn ℝ ∞ (v j) U) :
    ContDiffOn ℝ ∞ (fun w j h => A w (basis h) (u j w) (v j w)) U :=
  contDiffOn_pi.mpr fun j => contDiffOn_pi.mpr fun h =>
    ((sm.clm_apply (contDiffOn_const (c := basis h))).clm_apply (su j)).clm_apply (sv j)

/- Keep the table in coefficient space until the single readback below.
No topology on the algebraic kernel is required. -/
private def rawRows {X Y K J : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (pair : Y →L[ℝ] K →L[ℝ] ℝ) (A : X →L[ℝ] X →L[ℝ] Y)
    (β : J → X) (mask : J → ℝ) (l : Fin 96 → K) (r : Fin 2 → X) :
    J → Fin 2 → Fin 96 → Fin 96 → ℝ :=
  fun h ν c k => mask h * (pair (A (β h) (r ν)) (l c) * pair (A (β h) (β h)) (l k))

private theorem rawRows_read {X E J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup E] [Module ℝ E] (S : Type*) [AddCommGroup S] [Module ℝ S]
    [FiniteDimensional ℝ S] (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) (T : W →ₗ[ℝ] E)
    (e : S → T.ker) (A : X →L[ℝ] X →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ S))
    (read : ∀ u v Q, (cubicKernelCoordinatesEquiv (Module.Dual ℝ S)).symm (A u v) Q =
      pencilAt W T u v (e Q))
    (β : J → X) (mask : J → ℝ) (l : Fin 96 → CubicKernelCoordinates S) (r : Fin 2 → X) :
    rawRows (coefficientPair S) A β mask l r =
      fun h => mask h • markedCubicColumn
        (fun i => kernelForm W T (e ((cubicKernelCoordinatesEquiv S).symm (l i)))) r (β h) := by
  have value (u v : X) (i : Fin 96) : coefficientPair S (A u v) (l i) =
      kernelForm W T (e ((cubicKernelCoordinatesEquiv S).symm (l i))) u v :=
    (coefficientPair_apply S (A u v) (l i)).trans (read u v ((cubicKernelCoordinatesEquiv S).symm (l i)))
  funext h ν c k
  exact congrArg (fun t : ℝ => mask h * t)
    (congrArg₂ (fun x y : ℝ => x*y) (value (β h) (r ν) c) (value (β h) (β h) k))

private theorem rawRows_smooth {Z X Y K G J : Type*} [Fintype G] [Fintype J]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {O : Set Z} {U : Set (Z × K)} (adm : ∀ w ∈ U, w.1 ∈ O)
    (pair : Y →L[ℝ] K →L[ℝ] ℝ) {A : Z → X →L[ℝ] X →L[ℝ] Y}
    (sA : ContDiffOn ℝ ∞ A O) (β : Z → J → X) (mask : Z → J → ℝ)
    (sb : ∀ h, ContDiffOn ℝ ∞ (fun w => β w h) O)
    (sm : ∀ h, ContDiffOn ℝ ∞ (fun w => mask w h) O)
    (l : G → Z × K → Fin 96 → K) (r : G → Z × K → Fin 2 → X)
    (sl : ∀ j i, ContDiffOn ℝ ∞ (fun w => l j w i) U)
    (sr : ∀ j i, ContDiffOn ℝ ∞ (fun w => r j w i) U) :
    ContDiffOn ℝ ∞ (fun (w : Z × K) j => rawRows pair (A w.1) (β w.1) (mask w.1) (l j w) (r j w)) U :=
  smooth_raw_group_tables (Z := Z × K) (U := U) (fun w => mask w.1) (fun w => β w.1) r
    (fun w j x y i => pair (A w.1 x y) (l j w i))
    (fun h => (sm h).comp contDiffOn_fst adm)
    (fun j h ν c => smooth_table_pairs pair (sA.comp contDiffOn_fst adm)
      ((sb h).comp contDiffOn_fst adm) (sr j ν) (sl j c))
    (fun j h k => smooth_table_pairs pair (sA.comp contDiffOn_fst adm)
      ((sb h).comp contDiffOn_fst adm) ((sb h).comp contDiffOn_fst adm) (sl j k))

/- Use the two actual arrays throughout. The coefficient field is only
read back on the source, but both arrays agree at every stress coordinate
over two admitted points with the same zeroth readings. -/
private theorem rawRows_intro {P X K G B Op V T : Type*}
    (O : Set (P × X)) (U : Set ((P × X) × K)) (same : P → P → X → Prop)
    (u : G → (P × X) × K → B) (r : G → (P × X) × K → Fin 2 → B)
    (l : G → (P × X) × K → Fin 96 → K)
    (A : P × X → Op) (weak : P → X → B → B → V)
    (row : P → X → Op → (Fin 96 → K) → (Fin 2 → B) → T)
    (native : ∀ p x, (p,x) ∈ O → (Fin 96 → K) → (Fin 2 → B) → T)
    (weakOK : (((P × X) × K) → G × Fin 2 → V) → Prop)
    (colOK : (((P × X) × K) → G → T) → Prop)
    (sw : weakOK (fun w i => weak w.1.1 w.1.2 (u i.1 w) (r i.1 w i.2)))
    (sc : colOK (fun w j => row w.1.1 w.1.2 (A w.1) (l j w) (r j w)))
    (read : ∀ p x (hx : (p,x) ∈ O), ∀ a b, row p x (A (p,x)) a b = native p x hx a b)
    (base : ∀ p p' x, weak p x = weak p' x ∧ row p x = row p' x)
    (keepA : ∀ p p' x, (p,x) ∈ O → (p',x) ∈ O → same p p' x → A (p,x) = A (p',x))
    (fixed : ∀ p p' x, (p,x) ∈ O → (p',x) ∈ O → same p p' x →
      ∀ v, let w := ((p,x),v); let w' := ((p',x),v); (w ∈ U ↔ w' ∈ U) ∧ ∀ j, u j w = u j w' ∧ r j w = r j w' ∧ l j w = l j w') :
    ∃ (wk : ((P × X) × K) → G × Fin 2 → V) (col : ((P × X) × K) → G → T),
      weakOK wk ∧ colOK col ∧
      (∀ w ∈ U, ∀ i, wk w i = weak w.1.1 w.1.2 (u i.1 w) (r i.1 w i.2)) ∧
      (∀ w (_hw : w ∈ U) (hx : w.1 ∈ O) j, col w j = native w.1.1 w.1.2 hx (l j w) (r j w)) ∧
      ∀ p p' x, (p,x) ∈ O → (p',x) ∈ O → same p p' x →
        ∀ v, wk ((p,x),v) = wk ((p',x),v) ∧ col ((p,x),v) = col ((p',x),v) := by
  let wk (w : (P × X) × K) (i : G × Fin 2) := weak w.1.1 w.1.2 (u i.1 w) (r i.1 w i.2)
  let col (w : (P × X) × K) (j : G) := row w.1.1 w.1.2 (A w.1) (l j w) (r j w)
  refine ⟨wk,col,sw,sc,fun _ _ _ => rfl,fun w _ hx j => read w.1.1 w.1.2 hx (l j w) (r j w),?_⟩
  intro p p' x hp hp' h v
  have eq := (fixed p p' x hp hp' h v).2
  constructor
  · funext i
    change weak p x (u i.1 ((p,x),v)) (r i.1 ((p,x),v) i.2) =
      weak p' x (u i.1 ((p',x),v)) (r i.1 ((p',x),v) i.2)
    rw [(base p p' x).1,(eq i.1).1,(eq i.1).2.1]
  · funext j
    change row p x (A (p,x)) (l j ((p,x),v)) (r j ((p,x),v)) =
      row p' x (A (p',x)) (l j ((p',x),v)) (r j ((p',x),v))
    rw [(base p p' x).2,keepA p p' x hp hp' h,(eq j).2.2,(eq j).2.1]

/- Prove smoothness and invariance before specializing the coordinate
spaces to a compression. The two rows are still defined on the entire
product, even when the smoothness domain is smaller. -/
set_option synthInstance.maxHeartbeats 100000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 700000 in
private theorem rawRows_assemble {P X K G B Y H I J : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fintype I] [Fintype J] [Fintype G]
    (O : Set (P × X)) (U : Set ((P × X) × K)) (same : P → P → X → Prop)
    (u : G → (P × X) × K → B) (r : G → (P × X) × K → Fin 2 → B)
    (l : G → (P × X) × K → Fin 96 → K)
    (A : P × X → B →L[ℝ] B →L[ℝ] Y) (pair : Y →L[ℝ] K →L[ℝ] ℝ)
    (basis : I → H) (op : P × X → H →L[ℝ] B →L[ℝ] B →L[ℝ] ℝ)
    (β : P × X → J → B) (mask : P × X → J → ℝ)
    (native : ∀ p x, (p,x) ∈ O → (Fin 96 → K) → (Fin 2 → B) → J → Fin 2 → Fin 96 → Fin 96 → ℝ)
    (adm : ∀ w ∈ U,w.1 ∈ O)
    (smooth : ∀ j,ContDiffOn ℝ ∞ (u j) U ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) U) ∧
      ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) U)
    (inputs : ContDiffOn ℝ ∞ op O ∧ (∀ h,ContDiffOn ℝ ∞ (fun w => β w h) O) ∧
      ∀ h,ContDiffOn ℝ ∞ (fun w => mask w h) O)
    (base : ∀ p p' x, op (p,x) = op (p',x) ∧ β (p,x) = β (p',x) ∧ mask (p,x) = mask (p',x))
    (regular : ContDiffOn ℝ ∞ A O)
    (read : ∀ p x (hx : (p,x) ∈ O), ∀ a b,
      rawRows pair (A (p,x)) (β (p,x)) (mask (p,x)) a b = native p x hx a b)
    (keepA : ∀ p p' x, (p,x) ∈ O → (p',x) ∈ O → same p p' x → A (p,x) = A (p',x))
    (fixed : ∀ p p' x, (p,x) ∈ O → (p',x) ∈ O → same p p' x →
      ∀ v, let w := ((p,x),v); let w' := ((p',x),v); (w ∈ U ↔ w' ∈ U) ∧
        ∀ j, u j w = u j w' ∧ r j w = r j w' ∧ l j w = l j w') :
    ∃ (wk : ((P × X) × K) → G × Fin 2 → I → ℝ)
      (col : ((P × X) × K) → G → J → Fin 2 → Fin 96 → Fin 96 → ℝ),
      ContDiffOn ℝ ∞ wk U ∧ ContDiffOn ℝ ∞ col U ∧
      (∀ w ∈ U, ∀ i, wk w i = fun h => op w.1 (basis h) (u i.1 w) (r i.1 w i.2)) ∧
      (∀ w (_hw : w ∈ U) (hx : w.1 ∈ O) j, col w j = native w.1.1 w.1.2 hx (l j w) (r j w)) ∧
      ∀ p p' x, (p,x) ∈ O → (p',x) ∈ O → same p p' x →
        ∀ v, wk ((p,x),v) = wk ((p',x),v) ∧ col ((p,x),v) = col ((p',x),v) := by
  let weak := fun (p : P) (x : X) (v t : B) (h : I) => op (p,x) (basis h) v t
  let row := fun (p : P) (x : X) (L : B →L[ℝ] B →L[ℝ] Y) =>
    rawRows pair L (β (p,x)) (mask (p,x))
  have stable (p p' : P) (x : X) : weak p x = weak p' x ∧ row p x = row p' x := by
    obtain ⟨ho,hb,hm⟩ := base p p' x
    dsimp only [weak,row]
    rw [ho,hb,hm]
    exact ⟨rfl,rfl⟩
  have sw := smooth_table_weak (Z:=(P × X) × K) (U:=U) basis (inputs.1.comp contDiffOn_fst adm)
    (fun i : G × Fin 2 => u i.1) (fun i w => r i.1 w i.2)
    (fun i => (smooth i.1).1) (fun i => (smooth i.1).2.1 i.2)
  have sc := rawRows_smooth adm pair regular β mask inputs.2.1 inputs.2.2 l r
    (fun j => (smooth j).2.2) (fun j => (smooth j).2.1)
  exact rawRows_intro O U same u r l A weak row native
    (fun t => ContDiffOn ℝ ∞ t U) (fun t => ContDiffOn ℝ ∞ t U)
    sw sc read stable keepA fixed

/- Factor the two certificates before specializing the spaces. In particular,
the normed structures on iterated operator spaces are inferred with free
variables. The array law mentions neither the dual coordinates nor the
operator witnessing the held readings. -/
section RawTableCertificates
variable {P X K B Y H I J : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [Fintype I] [Fintype J]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
private def rawInputData (E₁ : Type*) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (O : Set (P × X)) (β : P × X → J → B) (mask : P × X → J → ℝ)
    (weak : P → X → B → B → I → ℝ) : Prop :=
  ∃ (basis : I → E₁) (op : P × X → E₁ →L[ℝ] B →L[ℝ] B →L[ℝ] ℝ),
    (ContDiffOn ℝ ∞ op O ∧ (∀ h,ContDiffOn ℝ ∞ (fun w => β w h) O) ∧
      ∀ h,ContDiffOn ℝ ∞ (fun w => mask w h) O) ∧
    (∀ p p' x, op (p,x) = op (p',x) ∧ β (p,x) = β (p',x) ∧ mask (p,x) = mask (p',x)) ∧
    weak = fun p x u v h => op (p,x) (basis h) u v

-- The zeroth-order arrays use the chart coordinate alone. Construct their
-- constancy before specializing to the held graph or its velocity space.
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem rawInputsOnChart (O : Set (P × X))
    (basis : I → H) (op : X → H →L[ℝ] B →L[ℝ] B →L[ℝ] ℝ)
    (β : X → J → B) (mask : X → J → ℝ)
    (smooth : ContDiffOn ℝ ∞ (fun w => op w.2) O ∧
      (∀ h, ContDiffOn ℝ ∞ (fun w => β w.2 h) O) ∧
      ∀ h, ContDiffOn ℝ ∞ (fun w => mask w.2 h) O) :
    rawInputData H O (fun w => β w.2) (fun w => mask w.2)
      (fun _ x u v h => op x (basis h) u v) :=
  ⟨basis,fun w => op w.2,smooth,fun _ _ _ => ⟨rfl,rfl,rfl⟩,rfl⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
private def rawFieldData (O : Set (P × X)) (same : P → P → X → Prop)
    (pair : Y →L[ℝ] K →L[ℝ] ℝ) (β : P × X → J → B) (mask : P × X → J → ℝ)
    (native : ∀ p x, (p,x) ∈ O → (Fin 96 → K) → (Fin 2 → B) → J → Fin 2 → Fin 96 → Fin 96 → ℝ) : Prop :=
  ∃ A : P × X → B →L[ℝ] B →L[ℝ] Y,
    ContDiffOn ℝ ∞ A O ∧
    (∀ p x (hx : (p,x) ∈ O), ∀ a b,
      rawRows pair (A (p,x)) (β (p,x)) (mask (p,x)) a b = native p x hx a b) ∧
    ∀ p p' x, (p,x) ∈ O → (p',x) ∈ O → same p p' x → A (p,x) = A (p',x)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
private def rawArrayLaw (G : Type*) [Fintype G] (O : Set (P × X)) (same : P → P → X → Prop)
    (weak : P → X → B → B → I → ℝ)
    (native : ∀ p x, (p,x) ∈ O → (Fin 96 → K) → (Fin 2 → B) → J → Fin 2 → Fin 96 → Fin 96 → ℝ) : Prop :=
  ∀ (U : Set ((P × X) × K)) (u : G → (P × X) × K → B) (r : G → (P × X) × K → Fin 2 → B)
    (l : G → (P × X) × K → Fin 96 → K),
    (∀ w ∈ U,w.1 ∈ O) →
    (∀ p p' x, (p,x) ∈ O → (p',x) ∈ O → same p p' x →
      ∀ v, let w := ((p,x),v); let w' := ((p',x),v); (w ∈ U ↔ w' ∈ U) ∧
        ∀ j, u j w = u j w' ∧ r j w = r j w' ∧ l j w = l j w') →
    (∀ j,ContDiffOn ℝ ∞ (u j) U ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) U) ∧
      ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) U) →
    ∃ (wk : ((P × X) × K) → G × Fin 2 → I → ℝ)
      (col : ((P × X) × K) → G → J → Fin 2 → Fin 96 → Fin 96 → ℝ),
      ContDiffOn ℝ ∞ wk U ∧ ContDiffOn ℝ ∞ col U ∧
      (∀ w ∈ U, ∀ i, wk w i = weak w.1.1 w.1.2 (u i.1 w) (r i.1 w i.2)) ∧
      (∀ w (_hw : w ∈ U) (hx : w.1 ∈ O) j, col w j = native w.1.1 w.1.2 hx (l j w) (r j w)) ∧
      ∀ p p' x, (p,x) ∈ O → (p',x) ∈ O → same p p' x →
        ∀ v, wk ((p,x),v) = wk ((p',x),v) ∧ col ((p,x),v) = col ((p',x),v)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
private theorem rawRows_fromField (G : Type*) [Fintype G]
    {O : Set (P × X)} {same : P → P → X → Prop}
    {pair : Y →L[ℝ] K →L[ℝ] ℝ} {β : P × X → J → B} {mask : P × X → J → ℝ}
    {weak : P → X → B → B → I → ℝ}
    {native : ∀ p x, (p,x) ∈ O → (Fin 96 → K) → (Fin 2 → B) → J → Fin 2 → Fin 96 → Fin 96 → ℝ}
    (data : rawInputData H O β mask weak) (cert : rawFieldData O same pair β mask native) :
    rawArrayLaw G O same weak native := by
  unfold rawInputData at data
  unfold rawFieldData at cert
  unfold rawArrayLaw
  obtain ⟨basis,op,inputs,base,eq⟩ := data
  subst weak
  obtain ⟨A,regular,read,keep⟩ := cert
  intro U u r l adm fixed smooth
  exact rawRows_assemble O U same u r l A pair basis op β mask native
    adm smooth inputs base regular read keep fixed

end RawTableCertificates

private theorem rawWindow_transport {Z V T : Type*} {U W : Set Z}
    {wk : Z → V} {col : Z → T} {good : V → Prop} {full : T → Prop}
    (test : ∀ w, w ∈ W ↔ w ∈ U ∧ good (wk w) ∧ full (col w))
    {x y : Z} (ad : x ∈ U ↔ y ∈ U) (we : wk x = wk y) (ce : col x = col y) :
    x ∈ W ↔ y ∈ W := by
  rw [test x,test y,ad,we,ce]

private theorem rawWindow_keepRows {Z V T : Type*} {U W : Set Z}
    (wk : Z → V) (col : Z → T) (good : V → Prop) (full : T → Prop)
    (test : ∀ w, w ∈ W ↔ w ∈ U ∧ good (wk w) ∧ full (col w))
    (x y : Z) {rows : Prop} (fixed : (x ∈ U ↔ y ∈ U) ∧ rows)
    (eq : wk x = wk y ∧ col x = col y) : (x ∈ W ↔ y ∈ W) ∧ rows :=
  ⟨rawWindow_transport (wk:=wk) (col:=col) (good:=good) (full:=full)
    test fixed.1 eq.1 eq.2, fixed.2⟩

private theorem rawTable_span_of_eq {J V : Type*} [AddCommGroup V] [Module ℝ V]
    {x y : J → V} (eq : x = y) (full : Submodule.span ℝ (range y) = ⊤) :
    Submodule.span ℝ (range x) = ⊤ := eq.symm ▸ full

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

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
section
attribute [local instance] squareSemi squareTopology squareAddMonoid squareNS squareModule
private local instance relClosed {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    IsClosed (symmetricSquareRelations V : Set (V ⊗[ℝ] V)) := Submodule.closed_of_finiteDimensional _
private local instance sqNorm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    NormedAddCommGroup (SymmetricSquare V) := Submodule.Quotient.normedAddCommGroup _
private local instance oldNorm (x : M) : NormedAddCommGroup (Old x) := inferInstanceAs (NormedAddCommGroup (SymmetricSquare Model))
private local instance oldSpace (x : M) : NormedSpace ℝ (Old x) := inferInstanceAs (NormedSpace ℝ (SymmetricSquare Model))
private local instance oldFinite (x : M) : FiniteDimensional ℝ (Old x) := inferInstanceAs (FiniteDimensional ℝ (SymmetricSquare Model))
end
attribute [local instance] oldNorm oldSpace oldFinite

variable (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n)) («D» : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos)
  {Nmin : Fin 2 → ℕ} (raw : «D».Inputs → M → ℝ) (z : NativeInteger n pos Nmin)
  (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n («D».beforePulse+1) → M → ℝ) (ε δ : ℝ)
  (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((«D».beforePulse+1)*colors n) → ℝ)
  {lo hi : ℝ} {f : M → (ReferenceAmbient n)} (seed : UnitReferenceSeed (E := (CriticalEmbedding.E n)) f)
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n) (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))

local notation "Nrm" => normalSpace (I := IM) f
local notation "EC" => EnergyColumnSpace Amb
local notation "Slo" => M × Icc lo hi
local notation "Marks" => PaidMark n M lo hi
local notation "Hold" => originalIntegerHeld (I := IM) (M := M) (n := n) (pos := pos) (Nmin := Nmin) (lo := lo) (hi := hi) (code := code) «D» raw z m ρ θ d ds δ C ε
local notation "KP" => kernelProbe «D» raw z m ρ θ d ds δ C code ε g
local notation "Proj" => heldProjection «D» raw z m ρ θ d ds δ C code ε g
local notation "sol" => terminalSolvedScalars «D» raw z m ρ θ ds ε
local notation "Read" => ambientRead «D» raw z sf ds
local notation:max "Endp" ε':arg => UniformEndpoint b «D» raw z sf ds seed m ρ θ d δ C code ε' (lo := lo) (hi := hi)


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

local notation:max "HomTo" T:arg => (fun x : M => Old x →L[ℝ] (Bundle.Trivial M T) x)

local notation "ChartSpace" => (Model × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1))))
local notation "Primitives" => (Fin ((n+1).choose 2) → ℝ)
local notation "Cov" => (Model →L[ℝ] ℝ)
local notation:max "Pressed" ord:arg v:arg => (Hold (sprayMark ord v)).ker
local notation "Patch" => MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f)


local notation "Numerical" => AllCoordinates n pos (RemainingRegister n) (MasterRegister n)
local notation "Site" => RetainedSite n («D».beforePulse+1)
local notation "Runtime" => NativeMainlineGeometry «D» raw z m ρ sf θ d ds b g lo hi δ C code ε
local notation "C05" => OriginalOptionalFloor «D» raw z sf ds m ρ θ d g lo hi δ C code ε


open CriticalEmbedding.SignedPencils
open CriticalEmbedding.SignedPencils.P03
open SignedPencilScratch MeasureTheory
open scoped MeasureTheory
local notation "Parameter" => (Fin (Module.finrank ℝ Raw) → ℝ)
local notation "NormalCoordinates" => (Fin (n-1) → ℝ)

section MaterialPatchProofs
variable {«D» raw z m ρ sf θ d ds ε δ C code}
variable {ord : lo≤hi} {radius : OldLine n → M×ℝ → ℝ} {B : M×ℝ → FourColumnFamily n (ReferenceAmbient n)} {μ : (CriticalEmbedding.E n × (ℝ × (Fin (n/20) → EuclideanSpace ℝ (Fin 1)))) → ((M × Icc (0:ℝ) 1) × Torus (n/20))}
variable (P : MaterialKernelPatch «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B μ)
local notation "Velocities" P:arg => (Label → Nrm (Prod.fst (Prod.fst (μ (Prod.snd (MaterialKernelPatch.center P))))))
local notation:max "Point" P:arg => (ChartSpace×Velocities P)
local notation "BaseOp" P:arg => (MaterialKernelPatch.compression P (MaterialKernelPatch.center P))
local notation "ModelKer" P:arg => LinearMap.ker (ContinuousLinearMap.toLinearMap (BaseOp P))
local notation:max "Split" P:arg => supportedRankKernelCoordinates (BaseOp P)
local notation "Slots" => FourCompletionSlots 96 (n-4*96)
local notation:max "Forms" b:arg P:arg s:arg => materialCubicHeld ((P).cubicOperator b s)

private local instance tableGroupFormGroup {X : Type*} [AddCommGroup X] [Module ℝ X]
    (W : Submodule ℝ (LinearMap.BilinForm ℝ X)) : AddCommGroup W := Module.addCommMonoidToAddCommGroup ℝ



local notation "Kmark" s:arg => sprayMark ord (μ (Prod.fst s))
local notation "MC" => materialCompression «D» raw z m ρ sf θ d ds ε δ C code (f := f)

local notation:max "Reg" s:arg => Submodule.span ℝ (Set.range (P.cubicBeta s))
local notation "Dim" => (n-(pencilTestDim 96 n+1))

local notation:max "MarkAt" q:arg x:arg => (x,(P.rawRead (q,x)).2)
local notation:max "AtCompression" q:arg x:arg hx:arg imm:arg =>
  P.cubicCompression b q (MarkAt q x) (P.within_support (materialRawDecode (n := n) q,x) hx) imm
local notation "G" => Fin (n/(17*96))

local notation:max "Zraw" op:arg => ((Parameter×ChartSpace)×CubicKernelCoordinates (op).ker)

local notation "Table" => (Fin 2 → Fin 96 → Fin 96 → ℝ)

/-- Each column pairs two independently continued left stresses with a
single true material label, in the original measured covectors. -/
def MaterialKernelPatch.rawSignedCubic (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (left : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) (right : Fin 2 → Cov) (j : Label) : Table :=
  let s := MarkAt p x
  let e := P.varyingStressEquiv b q a ha p x hx imm
  let enc := cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker
  let Q := fun i => e (enc.symm (left i))
  let C' := AtCompression p x hx imm
  P.cubicMask s j • markedCubicColumn (fun i => kernelForm (Forms b P s) C' (Q i)) right (P.cubicBeta s j)

theorem MaterialKernelPatch.rawSignedCubic_entry (hf : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw i))
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (left : Fin 96 → CubicKernelCoordinates (AtCompression q a ha imm).ker) (right : Fin 2 → Cov)
    (j : Label) (ν : Fin 2) (c h : Fin 96) :
    let s := MarkAt p x
    let hs := P.within_support (materialRawDecode (n := n) p,x) hx
    let e := P.varyingStressEquiv b q a ha p x hx imm
    let Q := fun i => e ((cubicKernelCoordinatesEquiv (AtCompression q a ha imm).ker).symm (left i))
    let Y := fun i => P.heldTensor b s hs (Q i).val
    let cov := terminalCovector (I := IM) «D» raw z (μ x).1.1 (sprayLabel n j)
    P.rawSignedCubic b q a ha p x hx imm left right j ν c h=
      installedOptionalMask «D» sf ds (sprayLabel n j) (μ x).1.1 * originalSquare (I := IM) (μ x).1.1 cov (Y h) *
        cov (originalStressTangent (μ x).1.1 (Y c) (P.cotangentReindex s hs (right ν))) := by
  intro s hs e Q Y cov
  exact P.actual_cubic_column b hf p s hs imm Q right j ν c h

section InputRegularity
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private local instance cubicFormGroup {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedAddCommGroup (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance cubicFormSpace {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    NormedSpace ℝ (OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := X) (F := X →L[ℝ] ℝ)

private local instance cubicOpGroup {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedAddCommGroup (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

private local instance cubicOpSpace {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] : NormedSpace ℝ (W →L[ℝ] OrdinaryBilinearForm X) :=
  ContinuousLinearMap.toNormedSpace (𝕜' := ℝ) (σ₁₂ := RingHom.id ℝ) (E := W) (F := OrdinaryBilinearForm X)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
private theorem MaterialKernelPatch.raw_table_inputs
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let s := fun w : Parameter × ChartSpace => MarkAt w.1 w.2
    ContDiffOn ℝ ∞ (fun w => P.cubicOperator b (s w)) P.rawSource ∧
      (∀ h,ContDiffOn ℝ ∞ (fun w => P.cubicBeta (s w) h) P.rawSource) ∧
      ∀ h,ContDiffOn ℝ ∞ (fun w => P.cubicMask (s w) h) P.rawSource := by
  intro s
  have ms : ContDiffOn ℝ ∞ s P.rawSource :=
    contDiffOn_snd.prodMk P.raw_submersion.2.1.snd
  have ci := P.cubic_inputs b hf hflag hsite
  exact ⟨ci.2.1.comp ms (fun w hw => ci.2.2.2.2 w hw),
    fun h => (ci.2.2.1 h).comp ms (fun w hw => ci.2.2.2.2 w hw),
    fun h => (ci.2.2.2.1 h).comp ms (fun w hw => ci.2.2.2.2 w hw)⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 900000 in
private theorem MaterialKernelPatch.raw_table_read
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource)
    (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t)) :
    let C₀ := AtCompression q a ha imm
    let s := MarkAt p x
    let T := AtCompression p x hx imm
    ∀ (A : Cov →L[ℝ] Cov →L[ℝ] CubicKernelCoordinates (Module.Dual ℝ C₀.ker)),
      (∀ u v Q, (cubicKernelCoordinatesEquiv (Module.Dual ℝ C₀.ker)).symm (A u v) Q =
        pencilAt (Forms b P s) T u v (P.varyingStressEquiv b q a ha p x hx imm Q)) →
      ∀ l r, rawRows (coefficientPair C₀.ker) A (P.cubicBeta s) (P.cubicMask s) l r =
        P.rawSignedCubic b q a ha p x hx imm l r := by
  intro C₀ s T A read l r
  exact rawRows_read C₀.ker (Forms b P s) T (P.varyingStressEquiv b q a ha p x hx imm)
    A read (P.cubicBeta s) (P.cubicMask s) l r

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1800000 in
private theorem MaterialKernelPatch.raw_input_data
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    rawInputData (↥P.domain) P.rawSource
      (fun w => P.cubicBeta (MarkAt w.1 w.2)) (fun w => P.cubicMask (MarkAt w.1 w.2))
      (P.weakBasisValues b) := by
  exact rawInputsOnChart (P:=Parameter) (X:=ChartSpace) (B:=Cov) (H:=↥P.domain)
    (I:=Fin (finrank ℝ P.domain)) (J:=Label) P.rawSource
    (fun h => finBasis ℝ P.domain h)
    (fun x => (materialPencilRead b).comp (P.primitive b x))
    (fun x h => P.beta x h) (fun x h => P.mask x h)
    (P.raw_table_inputs b hf hflag hsite)

/- Eliminate the field certificate while p, x and the left/right
coordinates are still free. The smooth-array argument never needs to
unfold the equation for the kernel of the continued operator. -/
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
private theorem MaterialKernelPatch.raw_table_field
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    rawFieldData (K:=CubicKernelCoordinates C₀.ker) (Y:=CubicKernelCoordinates (Module.Dual ℝ C₀.ker))
      (B:=Cov) (J:=Label) P.rawSource
      (fun p p' x => ∀ i, materialPairRead z (f:=f) ord radius B (μ x) p i 0 =
        materialPairRead z (f:=f) ord radius B (μ x) p' i 0)
      (coefficientPair C₀.ker)
      (fun w => P.cubicBeta (MarkAt w.1 w.2)) (fun w => P.cubicMask (MarkAt w.1 w.2))
      (fun p x hx => P.rawSignedCubic b q a ha p x hx imm) := by
  intro C₀
  unfold rawFieldData
  refine Exists.elim (P.fixed_value_direction_field b width spray q a ha imm hf hflag hsite) ?_
  intro A spec
  have readings := spec.2.2.1
  refine ⟨A,spec.1,?_,spec.2.2.2⟩
  intro p x hx
  refine P.raw_table_read b q a ha p x hx imm (A (p,x)) ?_
  intro v
  exact (readings p x hx v).2

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
private theorem MaterialKernelPatch.raw_array_law
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    rawArrayLaw (K:=CubicKernelCoordinates C₀.ker) (B:=Cov)
      (I:=Fin (finrank ℝ P.domain)) (J:=Label) G P.rawSource
      (fun p p' x => ∀ i, materialPairRead z (f:=f) ord radius B (μ x) p i 0 =
        materialPairRead z (f:=f) ord radius B (μ x) p' i 0)
      (P.weakBasisValues b)
      (fun p x hx => P.rawSignedCubic b q a ha p x hx imm) := by
  intro C₀
  exact rawRows_fromField (H:=↥P.domain) (Y:=CubicKernelCoordinates (Module.Dual ℝ C₀.ker))
    G (P.raw_input_data b hf hflag hsite)
    (P.raw_table_field b width spray q a ha imm hf hflag hsite)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 2500000 in
/-- View the full weak and cubic tables as functions on a single
open rotation, mark and stress neighborhood. All the values are
unchanged when only the remaining raw observations change. -/
theorem MaterialKernelPatch.raw_group_arrays
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Amb) f x))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    ∀ (U : Set (Zraw C₀)) (u : G → Zraw C₀ → Cov) (r : G → Zraw C₀ → Fin 2 → Cov)
      (l : G → Zraw C₀ → Fin 96 → CubicKernelCoordinates C₀.ker),
      (∀ w∈U,w.1∈P.rawSource) → P.fixedValueGroupData U u r l →
      (∀ j,ContDiffOn ℝ ∞ (u j) U ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) U) ∧
        ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) U) →
      ∃ (wk : Zraw C₀ → G×Fin 2 → Fin (finrank ℝ P.domain) → ℝ) (col : Zraw C₀ → G → Label → Table),
        ContDiffOn ℝ ∞ wk U ∧ ContDiffOn ℝ ∞ col U ∧
        (∀ w∈U,∀ i,wk w i=P.weakBasisValues b w.1.1 w.1.2 (u i.1 w) (r i.1 w i.2)) ∧
        (∀ w (hw : w∈U) (hx : w.1∈P.rawSource) j,col w j=P.rawSignedCubic b q a ha w.1.1 w.1.2 hx imm (l j w) (r j w)) ∧
        ∀ p p' x,(p,x)∈P.rawSource → (p',x)∈P.rawSource →
          (∀ i,materialPairRead z (f := f) ord radius B (μ x) p i 0=materialPairRead z (f := f) ord radius B (μ x) p' i 0) →
          ∀ v,wk ((p,x),v)=wk ((p',x),v) ∧ col ((p,x),v)=col ((p',x),v) := by
  exact P.raw_array_law b width spray q a ha imm hf hflag hsite

end InputRegularity

set_option maxHeartbeats 1500000 in
/-- Recover physical independence of the right weak covectors from
their actual values on the full material held basis. -/
private theorem MaterialKernelPatch.rawWeak_from_values
    (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource)
    (p : Parameter) (x : ChartSpace) (hx : (p,x)∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (onto : Surjective (AtCompression q a ha imm)) (u : G → Cov) (r : G → Fin 2 → Cov)
    (right : ∀ j i,r j i∈rightAt (Forms b P (MarkAt p x)) (AtCompression p x hx imm) (u j))
    (ind : LinearIndependent ℝ (fun i : G×Fin 2 => P.weakBasisValues b p x (u i.1) (r i.1 i.2))) :
    let s := MarkAt p x
    let hs := P.within_support (materialRawDecode (n := n) p,x) hx
    ∃ onto' : Surjective (AtCompression p x hx imm),
      let weak := fun i : G×Fin 2 => P.physicalWeakReading b p s hs imm onto' (u i.1) ⟨_,right i.1 i.2⟩
      LinearIndependent ℝ weak ∧ ∀ i (t : (Hold (sprayMark ord (μ x))).ker),
        weak i (MC radius B (materialRawDecode (n := n) p) (sprayMark ord (μ x)) t)=
          packetPolarRow (n := n) (M := M) (μ x).1.1 (P.cotangentReindex s hs (u i.1)) (P.cotangentReindex s hs (r i.1 i.2)) t.val := by
  intro s hs
  let C' := AtCompression p x hx imm
  let W' := Forms b P s
  let ea := P.formEquiv b (MarkAt q a) (P.within_support (materialRawDecode (n := n) q,a) ha)
  let ex := P.formEquiv b s hs
  have onto' := onto_of_same_kernel_dimension (AtCompression q a ha imm) C'
    (ea.symm.trans ex) (P.varyingStressEquiv b q a ha p x hx imm) onto
  let vec (i : G×Fin 2) : rightAt W' C' (u i.1) := ⟨_,right i.1 i.2⟩
  let weakRowAt (i : G×Fin 2) := weakReading W' C' onto' (u i.1) (vec i)
  have factor (i : G×Fin 2) :
      weakBasisRead (finBasis ℝ P.domain) (C'.comp ex.toLinearMap) (weakRowAt i)=P.weakBasisValues b p x (u i.1) (r i.1 i.2) :=
    P.weakBasisValues_read b p x hx imm onto' (u i.1) (vec i)
  have independent := table_independent_of_values (finBasis ℝ P.domain) (C'.comp ex.toLinearMap)
    weakRowAt _ factor ind
  exact ⟨onto',P.physicalWeakReading_independent b p s hs imm onto' (fun i : G×Fin 2 => u i.1) vec
    independent,fun i t => P.physicalWeakReading_apply b p s hs imm onto' (u i.1) (vec i) t⟩

set_option maxHeartbeats 4000000 in
/-- The successful family supplies one open parameter, material and stress
window for all rows. Both numerical arrays, all group frames, and the
window membership are invariant under changes of first readings with
all the zeroth readings fixed. -/
theorem MaterialKernelPatch.raw_signed_tables_window
    (width : lo<hi) (spray : NativePhysicalSprayAt «D» raw z m ρ sf θ d ds ε δ C code (f := f) ord radius B)
    (room : 17*96≤n) (q : Parameter) (a : ChartSpace) (ha : (q,a)∈P.rawSource) (imm : ∀ t,Injective (mfderiv IM 𝓘(ℝ,Amb) f t))
    (hf : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (raw j)) (hflag : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (sf i))
    (hsite : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (ds j)) :
    let C₀ := AtCompression q a ha imm
    let enc := cubicKernelCoordinatesEquiv C₀.ker
    let W₀ := Forms b P (MarkAt q a)
    ∀ (onto : Surjective C₀) (τ : C₀.ker) (sign : ℝ) (plane : Submodule ℝ Cov) (pivot : CubicWitnessPivot Cov ℝ)
      (F : RegularSignedGroupFamily W₀ C₀ onto τ sign plane (Reg (MarkAt q a)) pivot
        (P.cubicBeta (MarkAt q a)) (P.cubicMask (MarkAt q a)) n),
      let center : Zraw C₀ := ((q,a),enc τ)
      ∃ (V : Set (Zraw C₀)) (u : G → Zraw C₀ → Cov) (r : G → Zraw C₀ → Fin 2 → Cov)
        (l : G → Zraw C₀ → Fin 96 → CubicKernelCoordinates C₀.ker)
        (wk : Zraw C₀ → G×Fin 2 → Fin (finrank ℝ P.domain) → ℝ) (col : Zraw C₀ → G → Label → Table),
        IsOpen V ∧ center∈V ∧ P.fixedValueGroupData V u r l ∧
        (∀ j,u j center=(F.mark j).u ∧ (∀ i,r j center i=((F.mark j).rightPair i).val) ∧
          ∀ i,l j center i=enc ((F.mark j).leftVector i)) ∧
        (∀ j,ContDiffOn ℝ ∞ (u j) V ∧ (∀ i,ContDiffOn ℝ ∞ (fun w => r j w i) V) ∧
          ∀ i,ContDiffOn ℝ ∞ (fun w => l j w i) V) ∧ ContDiffOn ℝ ∞ wk V ∧ ContDiffOn ℝ ∞ col V ∧
        (∀ p p' x,(p,x)∈P.rawSource → (p',x)∈P.rawSource →
          (∀ i,materialPairRead z (f := f) ord radius B (μ x) p i 0=materialPairRead z (f := f) ord radius B (μ x) p' i 0) →
          ∀ v,wk ((p,x),v)=wk ((p',x),v) ∧ col ((p,x),v)=col ((p',x),v)) ∧
        ∀ w∈V,∃ hx : w.1∈P.rawSource,
          let p := w.1.1
          let x := w.1.2
          let s := MarkAt p x
          let W' := Forms b P s
          let C' := AtCompression p x hx imm
          let hs := P.within_support (materialRawDecode (n := n) p,x) hx
          P.rawSchurGroupAt b q a ha p x hx imm w.2 sign plane pivot (fun j => u j w) (fun j => r j w) (fun j => l j w) ∧
          LinearIndependent ℝ (wk w) ∧
          (∀ i,wk w i=P.weakBasisValues b p x (u i.1 w) (r i.1 w i.2)) ∧
          (∀ j,Submodule.span ℝ (range (col w j))=⊤ ∧ col w j=P.rawSignedCubic b q a ha p x hx imm (l j w) (r j w)) ∧
          ∃ (onto' : Surjective C') (right : ∀ j i,r j w i∈rightAt W' C' (u j w)),
            let weak := fun i : G×Fin 2 => P.physicalWeakReading b p s hs imm onto' (u i.1 w) ⟨_,right i.1 i.2⟩
            LinearIndependent ℝ weak ∧ ∀ i (t : (Hold (sprayMark ord (μ x))).ker),
              weak i (MC radius B (materialRawDecode (n := n) p) (sprayMark ord (μ x)) t)=
                packetPolarRow (n := n) (M := M) (μ x).1.1 (P.cotangentReindex s hs (u i.1 w)) (P.cotangentReindex s hs (r i.1 w i.2)) t.val := by
  intro C₀ enc W₀ onto τ sign plane pivot F center
  refine Exists.elim (P.raw_signed_group_window b width spray room q a ha imm hf hflag hsite
    onto τ sign plane pivot F) ?_
  intro U hU
  refine Exists.elim hU ?_
  intro u hu
  refine Exists.elim hu ?_
  intro r hr
  refine Exists.elim hr ?_
  intro l data
  have op := data.1
  have point := data.2.1
  have fixed := data.2.2.1
  have init := data.2.2.2.1
  have smooth := data.2.2.2.2.1
  have rows := data.2.2.2.2.2
  have admitted (w : Zraw C₀) (hw : w∈U) : w.1∈P.rawSource := (rows w hw).choose
  refine Exists.elim (P.raw_group_arrays b width spray q a ha imm hf hflag hsite
    U u r l admitted fixed smooth) ?_
  intro wk hW
  refine Exists.elim hW ?_
  intro col arrays
  have sw := arrays.1
  have sc := arrays.2.1
  have weakValues := arrays.2.2.1
  have equalCol := arrays.2.2.2.1
  have keep := arrays.2.2.2.2
  have right (w : Zraw C₀) (hw : w∈U) (j : G) (i : Fin 2) :
      r j w i∈rightAt (Forms b P (MarkAt w.1.1 w.1.2)) (AtCompression w.1.1 w.1.2 (admitted w hw) imm) (u j w) :=
    ((rows w hw).choose_spec.2.2 j).2.2.2.2.1 i
  let ex := P.formEquiv b (MarkAt q a) (P.within_support (materialRawDecode (n := n) q,a) ha)
  let R := weakBasisRead (finBasis ℝ P.domain) (C₀.comp ex.toLinearMap)
  have weakCenter (i : G×Fin 2) : R ((F.mark i.1).reading onto i.2)=wk center i := by
    exact (P.weakBasisValues_read b q a ha imm onto (F.mark i.1).u ((F.mark i.1).rightPair i.2)).trans
      ((weakValues center point i).trans
        (congrArg₂ (P.weakBasisValues b q a) (init i.1).1 ((init i.1).2.1 i.2))).symm
  have atWeak : LinearIndependent ℝ (wk center) :=
    table_independent_at_center (finBasis ℝ P.domain) (C₀.comp ex.toLinearMap)
      (onto.comp ex.surjective) (fun i : G×Fin 2 => (F.mark i.1).reading onto i.2)
      F.weak_independent (wk center) weakCenter
  have atSpan (j : G) : Submodule.span ℝ (range (col center j))=⊤ := by
    refine rawTable_span_of_eq (equalCol center point ha j) ?_
    let s := MarkAt q a
    let e := P.varyingStressEquiv b q a ha q a ha imm
    have left (i : Fin 96) : e (enc.symm (l j center i)) = (F.mark j).leftVector i := by
      exact (congrArg e ((congrArg enc.symm ((init j).2.2 i)).trans
        (enc.symm_apply_apply _))).trans (P.varyingStressEquiv_self b q a ha imm _)
    let table (v : Fin 96 → C₀.ker) (d : Fin 2 → Cov) (h : Label) : Table :=
      P.cubicMask s h • markedCubicColumn (fun i => kernelForm W₀ C₀ (v i)) d (P.cubicBeta s h)
    exact table_span_at_center table (funext left) (funext (init j).2.1) (F.mark j).cubic
  refine Exists.elim (simultaneous_table_window wk col op point
    sw.continuousOn sc.continuousOn atWeak atSpan) ?_
  intro V window
  have vo := window.1
  have centerV := window.2.1
  have sub := window.2.2.1
  have test := window.2.2.2
  refine ⟨V,u,r,l,wk,col,vo,centerV,?_,init,fun j => ⟨((smooth j).1).mono sub,
    fun i => ((smooth j).2.1 i).mono sub,fun i => ((smooth j).2.2 i).mono sub⟩,sw.mono sub,sc.mono sub,keep,?_⟩
  · intro p p' x hp hp' same v c c'
    exact rawWindow_keepRows (U:=U) (W:=V) wk col (fun v => LinearIndependent ℝ v)
      (fun t => ∀ j, Submodule.span ℝ (range (t j)) = ⊤) test c c'
      (fixed p p' x hp hp' same v) (keep p p' x hp hp' same v)
  · intro w hw
    have hwU := sub hw
    let hx := admitted w hwU
    refine ⟨hx,?_⟩
    intro p x s W' C' hs
    have source := (rows w hwU).choose_spec
    have facts := (test w).mp hw
    have ih : LinearIndependent ℝ (wk w) := facts.2.1
    have toWeak : wk w=(fun i : G×Fin 2 => P.weakBasisValues b p x (u i.1 w) (r i.1 w i.2)) :=
      funext (weakValues w hwU)
    refine Exists.elim (P.rawWeak_from_values b q a ha p x hx imm onto (fun j => u j w) (fun j => r j w)
      (right w hwU) (toWeak ▸ ih)) ?_
    intro onto' proof
    exact ⟨source,ih,weakValues w hwU,fun j => ⟨facts.2.2 j,equalCol w hwU hx j⟩,onto',right w hwU,proof⟩

end MaterialPatchProofs

#print axioms MaterialKernelPatch.rawSignedCubic
#print axioms MaterialKernelPatch.rawSignedCubic_entry
#print axioms MaterialKernelPatch.raw_group_arrays
#print axioms MaterialKernelPatch.raw_signed_tables_window

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
