import CriticalEmbedding.Installation.TerminalPerturbedShell
import CriticalEmbedding.Installation.TerminalSampleGauge
import CriticalEmbedding.SignedPencils.P04.NativeSampledStressWindow
import CriticalEmbedding.Endpoint.MeanModeAssembly

/-!
# Physical sampling on an updated normal chart

The template and its measure are fixed in advance. On the pullback of
the parameter window the output isomorphism identifies the physical
pair on the whole guard. The same finite set of owners can be used
on a neighborhood of a base point for both signs of every unit stress.
-/

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Filter MeasureTheory Measure Module
open GlobalEmbedding.Paper GlobalEmbedding.Upgrade CriticalEmbedding.Endpoint
open CriticalEmbedding.NewBatch01 CriticalEmbedding.NewBatch06 CriticalEmbedding.Phase1
open CriticalEmbedding.SignedPencils.P04 CriticalEmbedding.Coefficients.Continuation
open scoped Classical BigOperators ContDiff Topology Matrix.Norms.Elementwise InnerProductSpace

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
local notation "Model" => CriticalEmbedding.E n

/-- At each actual point the physical sample and integration law still
hold. The chosen section is smooth on the full pullback. -/
theorem native_original_physical_window_on_template
    {X P₀ S : Type*} {k : ℕ} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)}
    {F₀ : M→CriticalEmbedding.E (criticalDim n)} {scale : ℝ}
    (upd : NormalMeanChart (n:=n) S k F₀ ep scale)
    (jg : S≃ₗ[ℝ]SymmetricSquare Model)
    (gm:S≃L[ℝ]StrongDual ℝ S) (gmPos:∀ v:S,v≠0→0<gm v v)
    (coords : Module.Basis (Fin n) ℝ Model)
    {C₀:S→L[ℝ]CriticalEmbedding.E k} {D₀:Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k}
    (anchor : NativeCubicCenter 96 jg gm coords C₀ D₀ P₀ P₀ (Fin 96))
    (c : NativeMarkedCell 96 (X×S) P₀ Model S (CriticalEmbedding.E k) (Fin n))
    (opened : IsOpen c.guard)
    (μc : Measure (NativeMarkSource 96 c.d)) (body : Set (NativeMarkSource 96 c.d))
    (prototype : S) (sign radius : ℝ) (below : radius≤c.scale) (tests : Set S)
    (W : Set (X×((S→L[ℝ]CriticalEmbedding.E k)×(Model→L[ℝ]S→L[ℝ]CriticalEmbedding.E k))))
    (openW : IsOpen W)
    (useAt : ∀ w∈W,c.works jg gm coords anchor μc body ((w.1,prototype),w.2) ∧
      ∀ v∈tests,∀ a:ℝ,0≤a → a≤radius → ∀ η∈body,
        radius<c.sampledStress jg anchor.chart ((w.1,prototype),w.2) v sign a η)
    (V:Set Model) (openV:IsOpen V) (onD:V⊆upd.domain)
    (liftY : Model→X) (test : Model→S→L[ℝ]CriticalEmbedding.E k)
    (reg : ContDiffOn ℝ ∞ (fun y:Model=>(liftY y,(test y,fderiv ℝ test y))) V)
    (onto : ∀ y∈V,Surjective (test y))
    (undo : ∀ y∈V,∃ u:CriticalEmbedding.E k≃L[ℝ]CriticalEmbedding.E k,
      (∀ v,upd.row y v=u (test y v)) ∧
      ∀ h v,v∈(test y).ker → fderiv ℝ upd.row y h v=u (fderiv ℝ test y h v))
    (x:Model) (hx:x∈V) (inside:(liftY x,(test x,fderiv ℝ test x))∈W) :
    let par := fun y:Model=>(liftY y,(test y,fderiv ℝ test y))
    let O := V∩par ⁻¹' W
    let rawAt := fun y:Model=>((liftY y,prototype),(test y,fderiv ℝ test y))
    let inc := fun t:Model×NativeMarkSource 96 c.d=>(rawAt t.1,t.2)
    let guard := (Prod.fst ⁻¹' O)∩(inc ⁻¹' c.guard)
    let ξ := fun t=>anchor.chart (1,c.angle (inc t))
    let offset := fun y=>c.sectionPoint (rawAt y)
    IsOpen O ∧ x∈O ∧ O⊆V ∧
    IsOpen guard ∧ (x,offset x)∈guard ∧
    (∀ t∈guard,nativePhysicalPair jg (upd.metric t.1) coords (upd.row t.1) (fderiv ℝ upd.row t.1)
        (ξ t) (c.right (inc t)) (c.left (inc t)) =
      nativePhysicalPair jg (upd.metric t.1) coords (test t.1) (fderiv ℝ test t.1)
        (ξ t) (c.right (inc t)) (c.left (inc t)) ∧
      NativePhysicalSampleAt jg (upd.metric t.1) coords (upd.row t.1) (fderiv ℝ upd.row t.1)
        (ξ t) (c.right (inc t)) (c.left (inc t)) (c.hessian (inc t))) ∧
    NativeFiberSampling μc (fun t=>nativePhysicalRatio jg (upd.metric t.1) coords (upd.row t.1)
      (fderiv ℝ upd.row t.1) (ξ t) (c.right (inc t)) (c.left (inc t)) (c.hessian (inc t)))
      x (offset x) guard body c.scale c.constant c.cutoff ∧
      ContDiffOn ℝ ∞ offset O ∧
      (∀ y∈O,∀ a:ℝ,0<a → a≤radius → MapsTo (fun t=>(y,offset y+a • t)) body guard) ∧
      ∀ y∈O,∀ v∈tests,∀ a:ℝ,0≤a → a≤radius → ∀ t∈body,
        radius<c.sampledStress jg anchor.chart (rawAt y) v sign a t := by
  intro par O rawAt inc guard ξ offset
  have op : IsOpen O := reg.continuousOn.isOpen_inter_preimage openV openW
  have hit : x∈O := ⟨hx,inside⟩
  have sub : O⊆V := inter_subset_left
  have regRaw : ContDiffOn ℝ ∞ rawAt O :=
    ((reg.fst.prodMk contDiffOn_const).prodMk reg.snd).mono sub
  have owner (y:Model) (hy:y∈O) := useAt (par y) hy.2
  obtain ⟨opGuard,atGuard,samples,fee⟩ :=
    CriticalEmbedding.Installation.TerminalSampledShape.native_purchased_cell_on_physical_jet
      jg gm gmPos coords anchor c opened μc body O op x hit rawAt regRaw.continuousOn
      upd.metric (fun y hy=>upd.positive y (onD (sub hy))) (fun y hy=>onto y (sub hy))
      (owner x hit).1 upd.row (fderiv ℝ upd.row) (fun y hy=>undo y (sub hy))
  refine ⟨op,hit,sub,opGuard,atGuard,samples,fee,?_,?_,?_⟩
  · intro y hy
    exact ((owner y hy).1.2.1.comp y (regRaw.contDiffAt (op.mem_nhds hy))).contDiffWithinAt
  · intro y hy a ha small t ht
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,fiber⟩ := (owner y hy).1
    exact ⟨hy,(fiber a ha (small.trans below)).1 ht⟩
  · intro y hy
    exact (owner y hy).2

#print axioms native_original_physical_window_on_template

/-- The original owner balls bound the ray rescaling before any updated map is
chosen. Their fixed stress reserve therefore gives a uniform linear norm floor. -/
theorem native_paired_owner_stress_floor
    {Tag S : Type*} [Fintype Tag] [NormedAddCommGroup S] [NormedSpace ℝ S]
    (prototype : Tag→Bool→S) (radius : Bool→ℝ) (positive : ∀ b,0<radius b) :
    ∃ ε:ℝ,0<ε ∧ ∀ (t:Tag) (v:S),v≠0 → ∀ m:ℝ,0<m →
      (∀ b,‖m • v-prototype t b‖<radius b) →
      ∀ (b:Bool) (value:ℝ),radius b<m*value → ε*‖v‖<value := by
  classical
  let C : ℝ := 1+∑ t:Tag,∑ b:Bool,(radius b+‖prototype t b‖)
  have term (t:Tag) (b:Bool) : 0≤radius b+‖prototype t b‖ :=
    add_nonneg (positive b).le (norm_nonneg _)
  have hC : 0<C := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun t _=>Finset.sum_nonneg fun b _=>term t b)
  have bound (t:Tag) (b:Bool) : radius b+‖prototype t b‖≤C := calc
    _ ≤ ∑ c:Bool,(radius c+‖prototype t c‖) :=
      Finset.single_le_sum (fun c _=>term t c) (Finset.mem_univ b)
    _ ≤ ∑ u:Tag,∑ c:Bool,(radius c+‖prototype u c‖) :=
      Finset.single_le_sum (fun u _=>Finset.sum_nonneg fun c _=>term u c) (Finset.mem_univ t)
    _ ≤ C := le_add_of_nonneg_left zero_le_one
  have lower (b:Bool) : min (radius false) (radius true)≤radius b := by
    cases b with
    | false => exact min_le_left _ _
    | true => exact min_le_right _ _
  refine ⟨min (radius false) (radius true)/C,div_pos (lt_min (positive false) (positive true)) hC,?_⟩
  intro t v nv m hm inside b value measured
  have scaled : m*‖v‖≤C := calc
    _ = ‖m • v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hm]
    _ = ‖(m • v-prototype t b)+prototype t b‖ := by rw [sub_add_cancel]
    _ ≤ ‖m • v-prototype t b‖+‖prototype t b‖ := norm_add_le _ _
    _ ≤ radius b+‖prototype t b‖ := add_le_add (inside b).le le_rfl
    _ ≤ C := bound t b
  have valuePos : 0<value := pos_of_mul_pos_right ((positive b).trans measured) hm.le
  have total : min (radius false) (radius true)*‖v‖<C*value := calc
    _ ≤ radius b*‖v‖ := mul_le_mul_of_nonneg_right (lower b) (norm_nonneg v)
    _ < (m*value)*‖v‖ := mul_lt_mul_of_pos_right measured (norm_pos_iff.mpr nv)
    _ = (m*‖v‖)*value := by ring
    _ ≤ C*value := mul_le_mul_of_nonneg_right scaled valuePos.le
  rw [show (min (radius false) (radius true)/C)*‖v‖=
    (min (radius false) (radius true)*‖v‖)/C by ring]
  exact (div_lt_iff₀ hC).mpr (total.trans_eq (mul_comm C value))

#print axioms native_paired_owner_stress_floor

/-- A strict row-dimension gap guarantees a nonempty finite menu.
Both owner balls from a selected tag are used on the same window. -/
theorem native_finite_paired_owner_windows
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    {k : ℕ} {F₀ : M→CriticalEmbedding.E (criticalDim n)}
    {ep : OpenPartialHomeomorph M (CriticalEmbedding.E n)} {amp : ℝ}
    (N : NormalMeanChart (n:=n) S k F₀ ep amp) (V : Set Model) (openV : IsOpen V)
    (inside : V⊆N.domain) (x:Model) (hx:x∈V)
    (strict : Module.finrank ℝ (CriticalEmbedding.E k) < Module.finrank ℝ S) :
    let At := {v:S // v∈(N.row x).ker ∧ N.metric x v v=1}
    ∀ (room : At→Bool→Set Model) (anchor : At→Bool→S) (radius : At→Bool→ℝ),
      (∀ u b,IsOpen (room u b)) → (∀ u b,x∈room u b) →
      (∀ (u : At) b,‖(u:S)-anchor u b‖<radius u b) →
      let both := fun u:At => room u false ∩ room u true
      ∃ (I : Finset {u:At // x∈both u}) (O : Set Model),
        I.Nonempty ∧ IsOpen O ∧ x∈O ∧ O⊆V ∧
        (∀ l:↥I,∀ b:Bool,O⊆room l.val.val b) ∧
        ∀ y∈O,∀ v:S,v∈(N.row y).ker → N.metric y v v=1 →
          ∃ l:↥I,∀ b:Bool,‖v-anchor l.val.val b‖<radius l.val.val b := by
  classical
  intro At room anchor radius opened contains atStress both
  obtain ⟨d,hd,ballIn⟩ := Metric.isOpen_iff.mp openV x hx
  let K := Metric.closedBall x (d/2)
  have subK : K⊆V := (Metric.closedBall_subset_ball (half_lt_self hd)).trans ballIn
  have subD := subK.trans inside
  have xK : x∈K := Metric.mem_closedBall_self (half_pos hd).le
  let energy := fun z:(↥K)×S => N.metric z.1.val z.2 z.2
  have mc : Continuous (fun y:↥K => (N.metric y.val).toContinuousLinearMap) :=
    continuousOn_iff_continuous_restrict.mp (N.metricSmooth.continuousOn.mono subD)
  have ce : Continuous energy := ((mc.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have scale (a:Model) (v:S) (t:ℝ) :
      N.metric a (t • v) (t • v)=t*t*N.metric a v v := by
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_assoc]
  let graph := {z:Model×S | ∃ hy:z.1∈K,energy (⟨z.1,hy⟩,z.2)=1 ∧ N.row z.1 z.2=0}
  have compact : IsCompact graph := (CriticalEmbedding.Installation.TerminalSampledShape.native_compact_unit_kernel_graph
    (N.metric x) (N.positive x (inside hx)) K (isCompact_closedBall _ _) N.row
    (N.rowSmooth.continuousOn.mono subD) (fun y hy => N.onto y (subD hy)) energy ce
    (fun y v hv => N.positive y.val (subD y.property) v hv)
    (fun y v t => scale y.val v t)).1
  let stresses := fun u:At => Metric.ball (anchor u false) (radius u false) ∩
    Metric.ball (anchor u true) (radius u true)
  let patch := fun u:At => both u ×ˢ stresses u
  have hit (z:Model×S) (hz:z∈graph) (eq:z.1=x) : ∃ u:At,x∈both u ∧ z∈patch u := by
    rcases z with ⟨y,v⟩
    change y=x at eq
    subst y
    obtain ⟨_,hu,ker⟩ := hz
    let u : At := ⟨v,ker,hu⟩
    have bothAt : x∈both u := ⟨contains u false,contains u true⟩
    refine ⟨u,bothAt,bothAt,?_,?_⟩
    · simpa only [Metric.mem_ball,dist_eq_norm] using atStress u false
    · simpa only [Metric.mem_ball,dist_eq_norm] using atStress u true
  obtain ⟨I,O₀,op₀,at₀,localAt,cover⟩ := native_common_menu_window_of_compact_tests
    compact x both (fun u=>(opened u false).inter (opened u true)) patch
    (fun u=>((opened u false).inter (opened u true)).prod (Metric.isOpen_ball.inter Metric.isOpen_ball)) hit
  let gap := Module.finrank ℝ S - Module.finrank ℝ (CriticalEmbedding.E k)
  have dim : Module.finrank ℝ S = Module.finrank ℝ (CriticalEmbedding.E k) + gap := by
    dsimp only [gap]
    omega
  have hn : 0 < gap := Nat.sub_pos_of_lt strict
  obtain ⟨v,hk,hu⟩ := native_actual_unit_kernel_nonempty (n:=gap) (N.row x) (N.onto x (inside hx)) dim hn
    (fun v=>N.metric x v v) (N.positive x (inside hx)) (scale x)
  have gx : (x,v)∈graph := ⟨xK,hu,hk⟩
  obtain ⟨u₀,_⟩ := cover (x,v) gx at₀
  refine ⟨I,O₀∩Metric.ball x (d/2),⟨u₀.val,u₀.property⟩,op₀.inter Metric.isOpen_ball,
    ⟨at₀,Metric.mem_ball_self (half_pos hd)⟩,fun _ hy => subK (Metric.ball_subset_closedBall hy.2),?_,?_⟩
  · intro l b y hy
    cases b with
    | false => exact (localAt l hy.1).1
    | true => exact (localAt l hy.1).2
  · intro y hy v ker hu
    have gy : (y,v)∈graph := ⟨Metric.ball_subset_closedBall hy.2,hu,ker⟩
    obtain ⟨l,hl⟩ := cover (y,v) gy hy.1
    refine ⟨l,?_⟩
    intro b
    cases b with
    | false => simpa only [Metric.mem_ball,dist_eq_norm] using hl.2.1
    | true => simpa only [Metric.mem_ball,dist_eq_norm] using hl.2.2

#print axioms native_finite_paired_owner_windows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
