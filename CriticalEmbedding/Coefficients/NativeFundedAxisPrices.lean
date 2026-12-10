import CriticalEmbedding.Coefficients.NativeFundedPolarChartCover
import CriticalEmbedding.Coefficients.NativeFundedPostFrame

/-! Budgets on the physical collars of a complete normal frame.
The cutoff bill is independent of the horizontal placement. A single
pulse price and amplitude ceiling work for every selected polar room. -/

noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
open Set Filter Manifold Function GlobalEmbedding.Paper
open scoped Classical ContDiff Topology BigOperators InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.FiniteInstallationFamily Installation.PolarGap Installation.NativeAccelerationJets
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Installation.DonorGramJets
  Installation.PulseStageMetricBudget Convergence Convergence.Smoothing

variable {n N q m k J : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E N
local notation "IM" => 𝓘(ℝ,X)

private theorem restrictWeighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : ℕ} {s : FiniteInstallationFamily.Scale} {O V : Set X} {f : X→E} {B : ℝ}
    (h : WeightedJetBound J s O f B) (sub : V⊆O) : WeightedJetBound J s V f B :=
  ⟨h.1,fun j hj x hx => h.2 j hj x (sub hx)⟩

private theorem restrictBudget {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : ℕ} {s : FiniteInstallationFamily.Scale} {O V : Set X} {f : X→E} {B : ℝ}
    (h : JetBudget J s O O f B) (sub : V⊆O) : JetBudget J s V V f B :=
  ⟨h.1.mono sub,restrictWeighted h.2 sub⟩

/-- Every component of an actual prefix start restricts on a smaller
open frame patch, including the initial second fundamental form. -/
theorem ordinary_start_in_room {E : Type*} {cd : Recipe X m k} {cb : InitialColumns X N m k}
    {extra : E→X→Y} {F : X→Y} {O V : Set X} {base : FiniteInstallationFamily.Scale} {L B a R err : ℝ}
    (h : OrdinaryStart J cd cb extra F O base L B a R err) (sub : V⊆O) :
    OrdinaryStart J cd cb extra F V base L B a R err := by
  exact ⟨h.smooth.mono sub,fun x hx => h.first x (sub hx),restrictWeighted h.raw sub,
    fun i => ⟨(h.material i).1.mono sub,restrictWeighted (h.material i).2.1 sub,
      fun x hx => (h.material i).2.2 x (sub hx)⟩,
    fun i j x hx => h.units i j x (sub hx),fun i x hx => h.pair i x (sub hx),
    fun x hx => h.spare x (sub hx),
    fun i => ⟨(h.amplitude i).1.mono sub,restrictWeighted (h.amplitude i).2 sub⟩,
    fun i => restrictWeighted (h.phase i) sub,restrictBudget h.shape sub⟩

/-- The final ordinary prefix in each normal patch is still the
original prefix with its initial error and its prescribed scale. -/
theorem ordinary_prefix_in_room {E : Type*} {cd : Recipe X m k} {cb : InitialColumns X N m k}
    {extra : E→X→Y} {F : X→Y} {O V : ℕ→Set X} {base : FiniteInstallationFamily.Scale} {width : Fin m→FiniteInstallationFamily.Scale}
    {L B a err price : ℝ} {j : ℕ} (h : OrdinaryPrefixBound J j cd cb extra F O base width L B a err price)
    (sub : V j⊆O j) :
    OrdinaryPrefixBound J j cd cb extra F V base width L B a err price := by
  exact ⟨h.smooth.mono sub,fun x hx => h.first x (sub hx),restrictWeighted h.raw sub,
    fun i => ⟨(h.materials i).1.mono sub,restrictWeighted (h.materials i).2.1 sub,
      fun x hx => (h.materials i).2.2 x (sub hx)⟩,
    fun i j x hx => h.inner i j x (sub hx),restrictBudget h.shape sub,
    fun i eq => restrictBudget (h.stage i eq) sub,fun i eq x hx => h.gap i eq x (sub hx)⟩

/-- The restricted pulse chart reads the same two maps and the same
polar operator. Its reciprocal derivative gap is the original one. -/
theorem prefix_readings_in_room {d : Recipe M m k} {b : InitialColumns M N m k} {F : M→Y}
    {e : OpenPartialHomeomorph M X} {O V : Set X} {width : Fin m→FiniteInstallationFamily.Scale} {p : FiniteInstallationFamily.Scale}
    {height : Fin m→ℝ} {u L B a col cap : ℝ}
    (h : PrefixChartReadings d b F e O J width p height u L B a col cap) (sub : V⊆O) :
    PrefixChartReadings d b F e V J width p height u L B a col cap :=
  ⟨cut_prefix_chart h.before sub,cut_prefix_chart h.after sub,h.old_smooth.mono sub,
    h.post_smooth.mono sub,restrictBudget h.shape sub,restrictWeighted h.first_bound sub,
    fun x hx => h.derivative_gap x (sub hx),fun x hx => h.floor x (sub hx),
    fun i => ⟨(h.materials i).1.mono sub,restrictWeighted (h.materials i).2.1 sub,
      fun x hx => (h.materials i).2.2 x (sub hx)⟩⟩

section Rooms
variable {«ι» A : Type*} [Fintype «ι»] [T2Space M] [CompactSpace M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  {atlas : BufferedScalarAtlas «ι» n M} {U : PrefixChartCollars atlas m} {P : A→Set M}
  (C : FundedPolarChartCover atlas U P)

local notation "center" a:arg => atlas.chart (C.chart a) a
local notation "room" a:arg => Metric.ball (center a) (C.radius a/4)
local notation "collars" a:arg => (fun j : ℕ => Metric.ball (center a) (FundedPolarChartCover.collarRadius (C.radius a) j))
local notation "steps" a:arg => (fun j : Fin m => Metric.closedBall (center a)
  (FundedPolarChartCover.collarRadius (C.radius a) (Fin.val j+1)))
local notation "fundedChartAt" a:arg => (atlas.chart (C.chart a))
local notation "fundedInvAt" a:arg => (OpenPartialHomeomorph.symm (fundedChartAt a) : X→M)

/-- For each finite family of smooth material fractions, two units
pay every requested jet in every physical pulse room once its last
radius is below one fixed allowance. -/
theorem FundedPolarChartCover.cutoff_price {I : Type*} [Fintype I] (J : ℕ)
    (cut : I→M→ℝ) (smooth : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (cut i))
    (range : ∀ i x,|cut i x|≤1) :
    ∃ bound> (0:ℝ),bound≤1 ∧ ∀ p : FiniteInstallationFamily.Scale,(p:ℝ)≤bound →
      ∀ a i (S : Set X),S⊆room a →
        JetBudget J p (room a) S (cut i ∘ fundedInvAt a) 2 := by
  let f := fun (ij : «ι»×I) => cut ij.2 ∘ ((atlas.chart ij.1).symm : X→M)
  have sm (ij : «ι»×I) : ContDiffOn ℝ ∞ (f ij) (atlas.chart ij.1).target :=
    ((smooth ij.2).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart ij.1))).contDiffOn
  obtain ⟨limit,positive,one,buy⟩ := exists_initial_material_width J 1 1 zero_le_one zero_lt_one
    (fun ij : «ι»×I => U.initial ij.1) (fun ij => (atlas.chart ij.1).target)
    (fun ij => U.initial_compact ij.1) (fun ij => (atlas.chart ij.1).open_target)
    (fun ij => U.initial_target ij.1) f sm
    (fun ij x _ => (Real.norm_eq_abs _).trans_le (range ij.2 _))
  refine ⟨limit,positive,one,?_⟩
  intro p hp a i S included
  have sub : room a ⊆ U.patch (C.chart a) := by
    intro y hy
    have short : C.radius a/4≤C.radius a := by linarith [C.positive a]
    exact (C.supported a y (Metric.ball_subset_closedBall (Metric.ball_subset_ball short hy))).1
  have src := (sub.trans (U.patch_subset_domain (C.chart a) (Nat.zero_le m))).trans (U.starts_inside _)
  have z := ((buy p hp (C.chart a,i)).1).2
  refine ⟨((sm (C.chart a,i)).mono (sub.trans (U.patch_target _))).of_le (by simp),?_,?_⟩
  · norm_num
  · intro j hj x hx
    exact (z.2 j hj x (src (included hx))).trans (show (1:ℝ) + 1 ≤ 2 by norm_num)

private theorem finite_frame_prices {B : Type*} (labels : Finset B) (fee top : B→ℝ)
    (positive : ∀ a,0<top a) :
    ∃ bill>(0:ℝ),∃ cap>(0:ℝ),∀ a∈labels,fee a≤bill ∧ cap≤top a := by
  classical
  induction labels using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,1,zero_lt_one,by simp⟩
  | @insert a labels outside ih =>
    obtain ⟨b,hb,c,hc,all⟩ := ih
    refine ⟨max b (fee a),hb.trans_le (le_max_left _ _),min c (top a),lt_min hc (positive a),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · exact ⟨le_max_right _ _,min_le_right _ _⟩
    · exact ⟨(all j old).1.trans (le_max_left _ _),(min_le_left _ _).trans (all j old).2⟩

private theorem narrower_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X→E} {I G : ℕ} {s p : FiniteInstallationFamily.Scale} {O V : Set X} {R : ℝ}
    (h : WeightedJetBound G s O f R) (grade : I≤G) (width : (p:ℝ)≤s) (sub : V⊆O) :
    WeightedJetBound I p V f R :=
  ⟨h.1, fun j hj x hx =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.property.le width j) (norm_nonneg _)).trans
      (h.2 j (hj.trans grade) x (sub hx))⟩

private theorem fitted_previous_le (base : FiniteInstallationFamily.Scale) (width : Fin m→FiniteInstallationFamily.Scale)
    (down : ∀ i : Fin m,(width i:ℝ)≤previousWidth base width i.val) {j : ℕ} (hj : j≤m) :
    (previousWidth base width j:ℝ)≤base := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    let i : Fin m := ⟨j,by omega⟩
    rw [show j+1=i.val+1 from rfl,previousWidth_succ]
    exact (down i).trans (ih (by omega))

private theorem collar_sub_patch (a : M) (j : ℕ) : (collars a) j⊆U.patch (C.chart a) := by
  obtain ⟨_,_,_,_,_,_,all,_,inside,supported⟩ := C.stage_collars a
  exact fun x hx => (supported x (inside (all j hx))).1

/-- Initial width for every actual basis of the selected compact
normal rooms. Only the horizontal response has already been chosen
at this step. The pulse budget and its amplitude cap can be fixed earlier. -/
theorem FundedPolarChartCover.axis_initial_width {d : Recipe M m k}
    {F : M→Y} {b : InitialColumns M N m k}
    (S : ∀ a x : M,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) F x)
    (smoothF : ContMDiff IM 𝓘(ℝ,Y) ∞ F)
    (smooth : ∀ a i,ContMDiffOn IM 𝓘(ℝ,Y) ∞
      (fun x => (S a x ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val) (P (C.frame a)))
    (J : ℕ) :
    ∃ limit> (0:ℝ),∀ base : FiniteInstallationFamily.Scale,(base:ℝ)≤limit → ∀ a∈C.centers,
      let e := fundedChartAt a
      let d₀ := d.inChart e
      let b₀ := b.inChart e
      let F₀ := F ∘ (e.symm : X→M)
      let weak := fun (j : Fin k) y => d₀.weight j y • b₀.weak j y
      let axes := fun (i : Fin q) y => (S a (e.symm y) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val
      ∀ (L B low R err : ℝ),2≤R →
      OrdinaryStart J d₀ b₀ weak F₀ ((collars a) 0) base L B low R err →
      ∀ i,ContDiffOn ℝ ∞ (axes i) ((collars a) 0) ∧
        WeightedJetBound (ordinaryGrade J m 0) base ((collars a) 0) (axes i) (max R 2) ∧
        ∀ y∈(collars a) 0,axes i y∈firstJetNormal (fderiv ℝ F₀ y) := by
  classical
  have single (a : M) :=
    let e := fundedChartAt a
    let c := center a
    let r := C.radius a
    let roomData := (C.stage_collars a).2.2.2.2.2.2.2
    let support := roomData.2.2
    NativeStress.complete_seed_start_window (Z:=Fin k) (J:=J) d b F (S a) e
      (atlas.smoothChart _) (Metric.closedBall c (3*r/4)) (Metric.ball c r) roomData.1
      Metric.isOpen_ball roomData.2.1 (fun x hx => U.patch_target _ (support x hx).1)
      (P (C.frame a)) (fun x hx => (support x hx).2.2) (smooth a) smoothF
  choose limit positive unit pay using single
  obtain ⟨_,_,floor,hfloor,all⟩ := finite_frame_prices C.centers (fun _ => 0) limit positive
  refine ⟨floor,hfloor,?_⟩
  intro base hbase a mem e d₀ b₀ F₀ weak axes L B low R err reserve h
  obtain ⟨opened,_,_,_,_,_,small,_⟩ := C.stage_collars a
  have raw := (pay a base (hbase.trans (all a mem).2) ((collars a) 0) (opened 0) (small 0)
    weak R B low L err reserve h).2
  simpa only [max_eq_left reserve] using raw

/-- One fee and one amplitude ceiling for the actual read of every
complete basis. The original prefix start, pulse and charge belong to
one critical-coordinate run. All charts use the same late widths. -/
theorem FundedPolarChartCover.axis_pulse_prices {q : ℕ} (J : ℕ)
    (φ : Fin m→M→ℝ) (ψ : M→ℝ) (regular : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (φ j))
    (regularPulse : ContMDiff IM 𝓘(ℝ,ℝ) ∞ ψ)
    (B low R column : ℝ) (hl : 0<low) (hR : 2≤R) (hc : 0≤column) :
    ∃ price>(0:ℝ),∃ maxA>(0:ℝ),∀ (d : Recipe M m k) (b : InitialColumns M (criticalDim n) m k) (F : M→CriticalEmbedding.E (criticalDim n)),
      d.phase=φ → d.pulsePhase=ψ → b.Valid (n:=n) d F →
      ∀ (S : ∀ a x : M,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) F x)
        (base : FiniteInstallationFamily.Scale) (width : Fin m→FiniteInstallationFamily.Scale) (p : FiniteInstallationFamily.Scale) (amplitude err stage cap : ℝ),
      let L := amplitude/(base:ℝ)
      let height := fun i => L*(width i:ℝ)
      (base:ℝ)≤1 → 0<amplitude → amplitude≤maxA →
      (∀ i,(width i:ℝ)≤previousWidth base width i.val) → (p:ℝ)≤previousWidth base width m →
      PrefixInitialData U d b F J amplitude base B low R err →
      (∀ i,let e := atlas.chart i
        let cd := d.inChart e
        let cb := b.inChart e
        OrdinaryPrefixBound J m cd cb (fun j x => cd.weight j x • cb.weak j x)
          (F ∘ (e.symm : X→M)) (U.domain i) base width L B low err stage) →
      (∀ i,PrefixChartReadings d b F (atlas.chart i) (U.patch i) J width p height (L*(p:ℝ)) L B low column cap) →
      ∀ a∈C.centers,let e := fundedChartAt a
        let cd := d.inChart e
        let cb := b.inChart e
        let initial := F ∘ (e.symm : X→M)
        let axis := fun (i : Fin q) y => (S a (e.symm y) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val
        let prior := ordinaryPrefix (n:=n) cd cb initial width height m
        let post := pulseStep (n:=n) cd cb prior p (L*(p:ℝ))
        (∀ i,ContDiffOn ℝ ∞ (axis i) ((collars a) 0) ∧
          WeightedJetBound (ordinaryGrade J m 0) base ((collars a) 0) (axis i) (max R 2) ∧
          ∀ x∈(collars a) 0,axis i x∈firstJetNormal (fderiv ℝ initial x)) →
        ∀ i,ContDiffOn ℝ ∞ (post.read (axis i)) (room a) ∧
          WeightedJetBound J p (room a) (post.read (axis i)) price := by
  classical
  have localPrice (a : M) :=
    let stages := C.stage_collars a
    let pulseData := stages.2.2.2.2
    let e := fundedChartAt a
    have atlasSmooth := contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart (C.chart a))
    have inChart (j : ℕ) := (collar_sub_patch C a j).trans (U.patch_target _)
    paid_complete_frame_readings (M:=M) (n:=n) (p:=criticalDim n) (q:=q) (k:=k) J (fun i => φ i ∘ (e.symm : X→M))
      (ψ ∘ (e.symm : X→M)) (collars a) (steps a) stages.1 stages.2.1 stages.2.2.1 stages.2.2.2.1
      (fun i => ((regular i).comp_contMDiffOn atlasSmooth).contDiffOn.mono (inChart 0))
      (Metric.closedBall (center a) (C.radius a/4)) pulseData.1 pulseData.2.1
      ((regularPulse.comp_contMDiffOn atlasSmooth).contDiffOn.mono (inChart m)) B low R column hl
      (le_trans (by norm_num : (0:ℝ)≤2) hR) hc
  choose fee feePos ceiling maxPos buy using localPrice
  obtain ⟨bill,hbill,limit,hlimit,bounds⟩ := finite_frame_prices C.centers fee ceiling maxPos
  refine ⟨bill,hbill,limit,hlimit,?_⟩
  intro d b F hd hp valid S base width p amplitude err stage cap L height hb hA small down pDown init prBound reads
    a mem e cd cb initial axis prior post axes i
  let Ω := collars a
  let O := room a
  have Osub : O⊆U.patch (C.chart a) := by
    intro x hx
    exact (C.supported a x (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (show C.radius a/4≤C.radius a by linarith [C.positive a]) hx))).1
  have sub (j : ℕ) (h : j≤m) := (collar_sub_patch C a j).trans (U.patch_subset_domain (C.chart a) h)
  have start := ordinary_start_in_room (init (C.chart a)).1 (sub 0 (Nat.zero_le _))
  have before := ordinary_prefix_in_room (V:=Ω) (prBound (C.chart a)) (sub m le_rfl)
  have after := prefix_readings_in_room (reads (C.chart a)) Osub
  have roomIn := Osub.trans (U.patch_subset_domain (C.chart a) (Nat.zero_le m))
  have W := (init (C.chart a)).2
  have wsub := (collar_sub_patch C a m).trans (U.patch_subset_domain (C.chart a) (Nat.zero_le m))
  have oldWidth := fitted_previous_le base width down (le_refl m)
  have value := buy a d b F e (congrArg (fun t : Fin m→M→ℝ => fun j => t j ∘ (e.symm : X→M)) hd)
    (congrArg (fun v : M→ℝ => v ∘ (e.symm : X→M)) hp) valid (S a) base width p amplitude err stage cap O
    hb hA (small.trans (bounds a mem).2) down pDown Metric.isOpen_ball Metric.ball_subset_closedBall
    start axes
    (fun j => ⟨(W.1 j).1.mono wsub,narrower_weighted (W.1 j).2 (by omega) oldWidth roomIn⟩)
    (W.2.1.mono wsub) (narrower_weighted W.2.2.1 (by omega) oldWidth roomIn) before after i
  exact ⟨value.1,⟨value.2.1.trans (bounds a mem).1,fun j hj y hy =>
    (value.2.2 j hj y hy).trans (bounds a mem).1⟩⟩

end Rooms
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
