import CriticalEmbedding.Coefficients.RelativeChartAvoidance
import CriticalEmbedding.Coefficients.EnergyChartCovers
import Mathlib.Topology.Homotopy.Basic

/-! Compact tests in a target covered by different, possibly nonlinear
incidence charts. A finite sequence of supported perturbations preserves
the same boundary and the chart conditions needed by later steps. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial

open Set Function Filter Module Manifold
open scoped Classical Topology ContDiff

variable {X W Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [TopologicalSpace Y]

/-- Uniform coordinate room for the inverse chart and an arbitrary open
constraint on the graph of a compact family. -/
private theorem graph_chart_tube {A L : Type*} [TopologicalSpace A] [TopologicalSpace L] [CompactSpace L]
    (e : OpenPartialHomeomorph Y W) (p : C(L,A)) (g : C(L,Y)) (hin : ∀ t,g t∈e.source)
    (T : Set (A×Y)) (op : IsOpen T) (valid : ∀ t,(p t,g t)∈T) :
    ∃ r>0,∀ t : L,∀ v : W,‖v‖<r → e (g t)+v∈e.target ∧ (p t,e.symm (e (g t)+v))∈T := by
  let read (q : W×L) := e (g q.2)+q.1
  have cg : Continuous (fun t : L => e (g t)) :=
    e.continuousOn.comp_continuous g.continuous hin
  have cr : Continuous read := (cg.comp continuous_snd).add continuous_fst
  let U : Set (W×L) := {q | read q∈e.target ∧ (p q.2,e.symm (read q))∈T}
  have openU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro q h
    have invAt : ContinuousAt (fun z : W×L => e.symm (read z)) q :=
      (e.symm.continuousAt h.1).comp cr.continuousAt
    have pairAt : ContinuousAt (fun z : W×L => (p z.2,e.symm (read z))) q :=
      (p.continuous.comp continuous_snd).continuousAt.prodMk invAt
    have inChart : ∀ᶠ z in 𝓝 q, read z ∈ e.target :=
      cr.continuousAt (e.open_target.mem_nhds h.1)
    have inGraph : ∀ᶠ z in 𝓝 q, (p z.2,e.symm (read z)) ∈ T :=
      pairAt (op.mem_nhds h.2)
    exact inChart.and inGraph
  have all : ({0}:Set W)×ˢ(univ:Set L)⊆U := by
    rintro ⟨v,t⟩ ⟨hz,_⟩
    have z : v=0 := hz
    subst v
    have eq : read (0,t)=e (g t) := add_zero _
    change read (0,t)∈e.target ∧ (p t,e.symm (read (0,t)))∈T
    rw [eq,e.left_inv (hin t)]
    exact ⟨e.map_source (hin t),valid t⟩
  obtain ⟨V,G,openV,_,atZero,atAll,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0:W))) isCompact_univ openU all
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (openV.mem_nhds (atZero (mem_singleton _)))
  refine ⟨r,hr,?_⟩
  intro t v hv
  have mem : v ∈ V := ball (show v ∈ Metric.ball (0 : W) r by
    simpa only [Metric.mem_ball,dist_zero_right] using hv)
  exact sub (show (v,t) ∈ V ×ˢ G from ⟨mem,atAll (mem_univ t)⟩)

private theorem chart_good_open (e : OpenPartialHomeomorph Y W) (S : Set Y) (closed : IsClosed S) :
    IsOpen (e.target \ {y | y∈e.target ∧ e.symm y∈S}) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  have hn : e.symm y∉S := fun h => hy.2 ⟨hy.1,h⟩
  have inside : ∀ᶠ v in 𝓝 y, v ∈ e.target := e.open_target.mem_nhds hy.1
  have outside : ∀ᶠ v in 𝓝 y, e.symm v ∉ S :=
    (e.symm.continuousAt hy.1) (closed.isOpen_compl.mem_nhds hn)
  filter_upwards [inside,outside] with v hv hs
  exact ⟨hv,fun h => hs h.2⟩

/-- A local change in a chosen chart fixes the full prescribed boundary,
cleans the entire unit plateau, and respects any open graph constraint
regardless of the moduli of continuity of the coordinate changes. -/
theorem supported_chart_avoidance {b : ℕ} (K : Set X) (S : Set Y) (closed : IsClosed S)
    (source : smoothImagesIn K univ (fun d => d<b))
    (e : OpenPartialHomeomorph Y W)
    (cover : smoothImagesIn {v | v∈e.target ∧ e.symm v∈S} e.target (fun d => d+b≤Module.finrank ℝ W))
    (L : Set X) (hL : IsCompact L) (sub : L⊆K) (U : Set X) (hU : IsOpen U) (inside : K∩U⊆L)
    (χ : X → unitInterval) (cχ : Continuous χ) (supp : tsupport χ⊆U)
    (B : Set K) (hB : IsClosed B) (g : C(K,Y)) (hin : ∀ x : L,g ⟨x.val,sub x.property⟩∈e.source)
    (clean : ∀ x∈B,g x∉S) (T : Set (K×Y)) (op : IsOpen T) (valid : ∀ x,(x,g x)∈T) :
    ∃ g' : C(K,Y),Nonempty (g.HomotopyRel g' B) ∧ (∀ x,(x,g' x)∈T) ∧
      ∀ x : K,χ x.val=1 → g' x∉S := by
  let incl : C(L,K) := ⟨fun x => ⟨x.val,sub x.property⟩,continuous_subtype_val.subtype_mk _⟩
  letI : CompactSpace L := isCompact_iff_compactSpace.mp hL
  let f : L → W := fun z => e (g (incl z))
  have cf : Continuous f := e.continuousOn.comp_continuous (g.comp incl).continuous hin
  let bad := {y : W | y∈e.target ∧ e.symm y∈S}
  let pin := incl ⁻¹' B
  have hpin : IsCompact pin := (hB.preimage incl.continuous).isCompact
  have inG : MapsTo f pin (e.target \ bad) := by
    intro z hz
    refine ⟨e.map_source (hin z),fun h => clean (incl z) hz ?_⟩
    have src : g (incl z) ∈ e.source := hin z
    have hit : e.symm (e (g (incl z))) ∈ S := h.2
    rw [e.left_inv src] at hit
    exact hit
  obtain ⟨r,hr,allow⟩ := graph_chart_tube e incl (g.comp incl) hin T op (fun x => valid (incl x))
  obtain ⟨H,hnear,cH,_,nearB,start,held,stay,done⟩ := cover.relative_compact_test e.open_target
    (chart_good_open e S closed) L hL (source.mono sub (Subset.rfl) (fun _ h => h))
    pin hpin f cf (fun z => e.map_source (hin z)) inG r hr
  let localMove (q : unitInterval×L) := e.symm (H (q.1*χ q.2.val,q.2))
  have splitTime : Continuous (fun q : unitInterval×L => (q.1*χ q.2.val,q.2)) :=
    (continuous_fst.mul (cχ.comp (continuous_subtype_val.comp continuous_snd))).prodMk continuous_snd
  have cMove : Continuous localMove := e.symm.continuousOn.comp_continuous (cH.comp splitTime)
    (fun q => (stay _ q.2).1)
  have initial (t : unitInterval) (x : L) (eq : t*χ x.val=0) : localMove (t,x)=g (incl x) := by
    change e.symm (H (t*χ x.val,x))=_
    rw [eq,start]
    exact e.left_inv (hin x)
  let run (q : unitInterval×K) : Y := if h : q.2.val∈L then localMove (q.1,⟨q.2.val,h⟩) else g q.2
  have active (t : unitInterval) (x : K) (hx : x.val∈L) : run (t,x)=localMove (t,⟨x.val,hx⟩) := dif_pos hx
  have unchanged (t : unitInterval) (x : K) (zero : χ x.val=0) : run (t,x)=g x := by
    by_cases hx : x.val∈L
    · exact (active t x hx).trans (initial t ⟨_,hx⟩ (by rw [zero,mul_zero]))
    · exact dif_neg hx
  let area : Set (unitInterval×K) := {q | q.2.val∈U}
  have positionCont : Continuous (fun q : unitInterval×K => q.2.val) :=
    (continuous_subtype_val : Continuous (Subtype.val : K → X)).comp continuous_snd
  have openArea : IsOpen area := hU.preimage positionCont
  have areaIn (q : area) : q.val.2.val∈L := inside ⟨q.val.2.property,q.property⟩
  have cIn : ContinuousOn run area := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let enter : area → unitInterval×L := fun q => (q.val.1,⟨q.val.2.val,areaIn q⟩)
    have ce : Continuous enter := (continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
    have eq : area.domRestrict run=localMove ∘ enter := funext fun q => active q.val.1 q.val.2 (areaIn q)
    rw [eq]
    exact cMove.comp ce
  have cRun : Continuous run := by
    apply continuous_iff_continuousAt.mpr
    intro q
    by_cases live : q.2.val∈U
    · exact cIn.continuousAt (openArea.mem_nhds live)
    have out : q.2.val∉tsupport χ := fun h => live (supp h)
    have nearOut : ∀ᶠ v : unitInterval×K in 𝓝 q, v.2.val ∉ tsupport χ :=
      positionCont.continuousAt ((isClosed_tsupport χ).isOpen_compl.mem_nhds out)
    apply (g.continuous.comp continuous_snd).continuousAt.congr_of_eventuallyEq
    filter_upwards [nearOut] with v hv
    exact unchanged v.1 v.2 (by by_contra h; exact hv (subset_tsupport χ h))
  let last : C(K,Y) := ⟨fun x => run (1,x),cRun.comp (continuous_const.prodMk continuous_id)⟩
  have atZero (x : K) : run (0,x)=g x := by
    by_cases hx : x.val∈L
    · exact (active 0 x hx).trans (initial 0 ⟨_,hx⟩ (zero_mul _))
    · exact dif_neg hx
  have onB (t : unitInterval) (x : K) (hx : x∈B) : run (t,x)=g x := by
    by_cases mem : x.val∈L
    · rw [active _ _ mem]
      let y : L := ⟨x.val,mem⟩
      change e.symm (H (t*χ y.val,y))=_
      rw [held _ _ (nearB (show y∈pin from hx))]
      exact e.left_inv (hin y)
    · exact dif_neg mem
  refine ⟨last,⟨{
    toContinuousMap := ⟨run,cRun⟩
    map_zero_left := atZero
    map_one_left := fun _ => rfl
    prop' := onB }⟩,?_,?_⟩
  · intro x
    change (x,run (1,x)) ∈ T
    by_cases h : x.val∈L
    · let y : L := ⟨x.val,h⟩
      let t := (1:unitInterval)*χ y.val
      have room := (allow y (H (t,y)-f y) (stay t y).2).2
      have eq : e ((g.comp incl) y)+(H (t,y)-f y)=H (t,y) := by dsimp [f]; abel
      rw [eq] at room
      rw [active 1 x h]
      exact room
    · rw [show run (1,x) = g x from dif_neg h]
      exact valid x
  · intro x one
    have nz : χ x.val ≠ 0 := one.trans_ne one_ne_zero
    have inU : x.val∈U := supp (subset_tsupport χ nz)
    have inL := inside ⟨x.property,inU⟩
    let y : L := ⟨x.val,inL⟩
    change run (1,x)∉S
    rw [active _ _ inL]
    change e.symm (H (1*χ x.val,y))∉S
    rw [one,one_mul]
    exact fun h => done y ⟨(stay 1 y).1,h⟩

/-- The model dimension can vary between charts. -/
def locallyCoveredBad (Y : Type*) [TopologicalSpace Y] (S : Set Y) (b : ℕ) : Prop :=
  ∀ y : Y,∃ (k : ℕ) (e : OpenPartialHomeomorph Y (Fin k → ℝ)),y∈e.source ∧
    smoothImagesIn {v | v∈e.target ∧ e.symm v∈S} e.target (fun d => d+b≤k)

/-- Change from an arbitrary finite-dimensional real chart model to its
actual coordinate vector space. -/
theorem local_cover_in_coordinates {S : Set Y} {b : ℕ} (y : Y) (e : OpenPartialHomeomorph Y W)
    (hy : y∈e.source)
    (cover : smoothImagesIn {v | v∈e.target ∧ e.symm v∈S} e.target (fun d => d+b≤Module.finrank ℝ W)) :
    ∃ (k : ℕ) (chart : OpenPartialHomeomorph Y (Fin k → ℝ)),y∈chart.source ∧
      smoothImagesIn {v | v∈chart.target ∧ chart.symm v∈S} chart.target (fun d => d+b≤k) := by
  let k := Module.finrank ℝ W
  let c : W ≃L[ℝ] (Fin k → ℝ) := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let a := e.trans c.toHomeomorph.toOpenPartialHomeomorph
  have source : y∈a.source := ⟨hy,mem_univ _⟩
  have u := cover.local_image isOpen_univ c c.contDiff.contDiffOn
  refine ⟨k,a,source,u.mono ?_ ?_ (fun _ h => h)⟩
  · rintro v ⟨ht,hs⟩
    have ht' : c.symm v∈e.target := ht.2
    exact ⟨c.symm v,⟨⟨ht',hs⟩,mem_univ _⟩,c.apply_symm_apply v⟩
  · rintro _ ⟨w,⟨h,_⟩,rfl⟩
    refine ⟨mem_univ _,?_⟩
    change c.symm (c w) ∈ e.target
    rw [c.symm_apply_apply]
    exact h

/-- Finite chart surgery on a compact test. The source can be a compact
subset of a higher-dimensional vector space with its own countable
low-dimensional cover. An arbitrary closed prescribed trace is fixed at
every time. The final map can meet any given open constraint on its graph. -/
theorem relative_manifold_avoidance {b : ℕ} (K : Set X) (compact : IsCompact K)
    (source : smoothImagesIn K univ (fun d => d<b)) (S : Set Y) (closed : IsClosed S)
    (charts : locallyCoveredBad Y S b) (B : Set K) (hB : IsClosed B) (f : C(K,Y))
    (clean : ∀ x∈B,f x∉S) (T : Set (K×Y)) (op : IsOpen T) (inside : ∀ x,(x,f x)∈T) :
    ∃ g : C(K,Y),Nonempty (f.HomotopyRel g B) ∧ (∀ x,(x,g x)∈T) ∧ ∀ x,g x∉S := by
  classical
  letI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  choose dim e point cover using fun x : K => charts (f x)
  have hnear (x : K) : ∃ r>0,Metric.ball x (3*r)⊆f ⁻¹' (e x).source := by
    obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp ((e x).open_source.preimage f.continuous |>.mem_nhds (point x))
    exact ⟨s/3,by linarith,by simpa only [show 3*(s/3)=s by ring] using sub⟩
  choose r pos valid using hnear
  let small (x : K) := Metric.ball x.val (r x)
  let mid (x : K) := Metric.ball x.val (2*r x)
  let core (x : K) := K∩Metric.closedBall x.val (r x)
  let patch (x : K) := K∩Metric.closedBall x.val (2*r x)
  have openMid (x : K) : IsOpen (mid x) := Metric.isOpen_ball
  have closedCore (x : K) : IsClosed (core x) := compact.isClosed.inter Metric.isClosed_closedBall
  have compactCore (x : K) : IsCompact (core x) := compact.inter_right Metric.isClosed_closedBall
  have compactPatch (x : K) : IsCompact (patch x) := compact.inter_right Metric.isClosed_closedBall
  have coverK : K⊆⋃ x : K,small x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (pos _)⟩
  obtain ⟨menu,hits⟩ := compact.elim_finite_subcover small (fun _ => Metric.isOpen_ball) coverK
  obtain ⟨lib,_,cLib,elect⟩ := Continuation.existsCountableSmoothCutoffLibrary (M := X) 𝓘(ℝ,X)
  have get (j : menu) := elect (core j.val) (mid j.val) (compactCore _) (openMid _) (by
    intro x hx
    change dist x j.val.val<2*r j.val
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx.2) (by linarith [pos j.val]))
  choose w hw plateau support using get
  let χ (j : menu) (x : X) : unitInterval := ⟨w j x,(cLib _ (hw j)).2.1 (mem_range_self _)⟩
  have cχ (j : menu) : Continuous (χ j) := (cLib _ (hw j)).1.continuous.subtype_mk _
  have onCore (j : menu) (x : X) (hx : x∈core j.val) : χ j x=1 :=
    Subtype.ext (show w j x = 1 from interior_subset (s := {y : X | w j y = 1}) (plateau j hx))
  have subSupp (j : menu) : tsupport (χ j)⊆mid j.val := by
    have eq : Function.support (χ j)=Function.support (w j) := by
      ext x
      change (χ j x≠0) ↔ w j x≠0
      exact not_congr ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
    exact (show closure (Function.support (χ j))⊆mid j.val by rw [eq]; exact support j)
  let allowed (j : menu) : Set (K×Y) := {q | q.1.val∉patch j.val} ∪ {q | q.2∈(e j.val).source}
  have domainCont : Continuous (fun q : K×Y => q.1.val) :=
    (continuous_subtype_val : Continuous (Subtype.val : K → X)).comp continuous_fst
  have openA (j : menu) : IsOpen (allowed j) :=
    ((compactPatch j.val).isClosed.isOpen_compl.preimage domainCont).union
      ((e j.val).open_source.preimage continuous_snd)
  let area := T ∩ ⋂ j : menu,allowed j
  have openArea : IsOpen area := op.inter (isOpen_iInter_of_finite openA)
  have start (x : K) : (x,f x)∈area := by
    refine ⟨inside x,mem_iInter.mpr fun j => ?_⟩
    by_cases h : x.val∈patch j.val
    · right
      apply valid j.val
      change dist x.val j.val.val<3*r j.val
      exact lt_of_le_of_lt (Metric.mem_closedBall.mp h.2) (by linarith [pos j.val])
    · exact Or.inl h
  let cleanSet (j : menu) : Set (K×Y) := {q | q.1.val∉core j.val} ∪ {q | q.2∉S}
  have openC (j : menu) : IsOpen (cleanSet j) :=
    ((closedCore j.val).isOpen_compl.preimage domainCont).union (closed.isOpen_compl.preimage continuous_snd)
  have step (a : Finset menu) : ∃ g : C(K,Y),Nonempty (f.HomotopyRel g B) ∧
      (∀ x,(x,g x)∈area) ∧ ∀ j∈a,∀ x : K,x.val∈core j.val → g x∉S := by
    induction a using Finset.induction_on with
    | empty => exact ⟨f,⟨.refl f B⟩,start,by simp⟩
    | @insert j a hj ih =>
      obtain ⟨g,⟨hom⟩,live,old⟩ := ih
      let V := area∩⋂ i : a,cleanSet i.val
      have oV : IsOpen V := openArea.inter (isOpen_iInter_of_finite (fun i : a => openC i.val))
      have inV (x : K) : (x,g x)∈V := by
        refine ⟨live x,mem_iInter.mpr fun i => ?_⟩
        by_cases h : x.val∈core i.val.val
        · exact Or.inr (old i.val i.property x h)
        · exact Or.inl h
      have chartLive (x : patch j.val) : g ⟨x.val,x.property.1⟩∈(e j.val).source := by
        have allowedHere : x.val ∉ patch j.val ∨ g ⟨x.val,x.property.1⟩ ∈ (e j.val).source :=
          mem_iInter.mp (live ⟨x.val,x.property.1⟩).2 j
        exact allowedHere.resolve_left (fun h => h x.property)
      have fixedClean (x : K) (hx : x∈B) : g x∉S := by
        rw [← hom.fst_eq_snd hx]
        exact clean x hx
      obtain ⟨g',⟨move⟩,stays,new⟩ := supported_chart_avoidance K S closed source (e j.val)
        (by simpa only [Module.finrank_fin_fun] using cover j.val) (patch j.val) (compactPatch _) inter_subset_left
        (mid j.val) (openMid _) (fun _ h => ⟨h.1,Metric.ball_subset_closedBall h.2⟩) (χ j) (cχ j) (subSupp j)
        B hB g chartLive fixedClean V oV inV
      refine ⟨g',⟨hom.trans move⟩,fun x => (stays x).1,?_⟩
      intro i hi x hx
      rcases Finset.mem_insert.mp hi with rfl | previous
      · exact new x (onCore _ _ hx)
      · have oldCore : x.val ∉ core i.val ∨ g' x ∉ S :=
          mem_iInter.mp (stays x).2 ⟨i,previous⟩
        exact oldCore.resolve_left (fun h => h hx)
  obtain ⟨g,hom,live,done⟩ := step Finset.univ
  refine ⟨g,hom,fun x => (live x).1,fun x => ?_⟩
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hits x.property)
  exact done ⟨j,hj⟩ (Finset.mem_univ _) x ⟨x.property,Metric.ball_subset_closedBall hx⟩

#print axioms supported_chart_avoidance
#print axioms relative_manifold_avoidance

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
