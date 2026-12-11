import CriticalEmbedding.Coefficients.RelativeManifoldAvoidance
import CriticalEmbedding.Coefficients.NativeSingularBoundaryFillings
import CriticalEmbedding.Coefficients.SingularChartAvoidance

/-! Homotopy extension on a genuine singular simplex in an arbitrary
target. Radial projection from above the prism fixes its entire base
and every lateral face. In particular an already chosen face track is
retained throughout the extension. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.ColorCarrier.SingularCone
open Function Set Convexity
open scoped Classical Topology BigOperators

variable {d : ℕ}
private abbrev «D» (d : ℕ) := Dom (d+1)
private abbrev Prism (d : ℕ) := unitInterval×«D» d

def prismShell (d : ℕ) : Set (Prism d) := {p | p.1=0 ∨ ∃ j,p.2.weights j=0}

private def minWt (x : «D» d) : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j => x.weights j)

private theorem minWt_cont : Continuous (minWt (d := d)) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty (fun i _ => StdSimplex.continuous_weights_apply ℝ i)

private theorem minWt_at (x : «D» d) : ∃ j,minWt x=x.weights j := by
  obtain ⟨j,_,h⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty (fun j => x.weights j)
  exact ⟨j,h⟩

private theorem minWt_le (x : «D» d) (j : Fin (d+1)) : minWt x≤x.weights j :=
  Finset.inf'_le _ (Finset.mem_univ j)

private theorem minWt_nn (x : «D» d) : 0≤minWt x := by
  obtain ⟨i,hi⟩ := minWt_at x
  rw [hi]
  exact x.weights_nonneg i

private def den (p : Prism d) := max (1-(p.1:ℝ)/2) (1-(d+1:ℝ)*minWt p.2)

private theorem den_cont : Continuous (den (d := d)) :=
  (continuous_const.sub ((continuous_subtype_val.comp continuous_fst).div_const 2)).max
    (continuous_const.sub (continuous_const.mul (minWt_cont.comp continuous_snd)))

private theorem den_pos (p : Prism d) : 0<den p :=
  lt_of_lt_of_le (by linarith [p.1.property.2] : 0<1-(p.1:ℝ)/2) (le_max_left _ _)

private theorem den_le_one (p : Prism d) : den p≤1 := max_le (by linarith [p.1.property.1])
  (sub_le_self _ (mul_nonneg (by positivity) (minWt_nn p.2)))

private def timeEnd (p : Prism d) : unitInterval := ⟨(2*den p-2+(p.1:ℝ))/den p,by
  have low : 1-(p.1:ℝ)/2≤den p := le_max_left _ _
  constructor
  · exact div_nonneg (by linarith) (den_pos p).le
  · apply (div_le_iff₀ (den_pos p)).mpr
    linarith [den_le_one p,p.1.property.2]⟩

private def weightsEnd (p : Prism d) (i : Fin (d+1)) : ℝ :=
  (p.2.weights i+(den p-1)/(d+1:ℝ))/den p

private def pointEnd (p : Prism d) : «D» d :=
  simplexOf (weightsEnd p) (fun i => by
    have A : 1-(d+1:ℝ)*minWt p.2≤den p := le_max_right _ _
    have h : 0<(d+1:ℝ) := by positivity
    apply div_nonneg _ (den_pos p).le
    have bound : -minWt p.2≤(den p-1)/(d+1:ℝ) := (le_div_iff₀ h).mpr (by linarith)
    linarith [minWt_le p.2 i]) (by
    unfold weightsEnd
    rw [←Finset.sum_div,Finset.sum_add_distrib,p.2.total_of_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_add,Nat.cast_one]
    have h : (d+1:ℝ)≠0 := by positivity
    field_simp [h,(den_pos p).ne'] <;> ring)

private theorem pointEnd_weight (p : Prism d) (i : Fin (d+1)) :
    (pointEnd p).weights i = weightsEnd p i := by
  simp [pointEnd,simplexOf]

private theorem timeEnd_cont : Continuous (timeEnd (d := d)) :=
  ((((continuous_const.mul den_cont).sub continuous_const).add (continuous_subtype_val.comp continuous_fst)).div
    den_cont (fun p => (den_pos p).ne')).subtype_mk (fun p : Prism d => (timeEnd p).property)

private theorem pointEnd_cont : Continuous (pointEnd (d := d)) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (d+1))).isInducing.continuous_iff.mpr
  apply continuous_pi
  intro i
  simp only [Function.comp_apply,pointEnd,simplexOf_apply,weightsEnd]
  exact ((((StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd).add
      ((den_cont.sub continuous_const).div_const (d+1:ℝ))).div den_cont (fun p => (den_pos p).ne'))

private theorem ends_in_shell (p : Prism d) : (timeEnd p,pointEnd p)∈prismShell d := by
  by_cases first : 1-(d+1:ℝ)*minWt p.2≤1-(p.1:ℝ)/2
  · left
    apply Subtype.ext
    change (2*den p-2+(p.1:ℝ))/den p=0
    apply (div_eq_zero_iff).mpr
    left
    rw [den,max_eq_left first]
    ring
  · right
    obtain ⟨i,hi⟩ := minWt_at p.2
    refine ⟨i,?_⟩
    change (pointEnd p).weights i=0
    rw [pointEnd_weight,weightsEnd,den,max_eq_right (le_of_not_ge first),hi]
    have h : (d+1:ℝ)≠0 := by positivity
    have hzero : p.2.weights i+(1-(d+1:ℝ)*p.2.weights i-1)/(d+1:ℝ)=0 := by field_simp [h] <;> ring
    rw [hzero,zero_div]

private theorem den_eq_one (p : Prism d) (hp : p∈prismShell d) : den p=1 := by
  apply le_antisymm (den_le_one p)
  change 1≤max (1-(p.1:ℝ)/2) (1-(d+1:ℝ)*minWt p.2)
  obtain h | ⟨i,hi⟩ := hp
  · have hx : (p.1:ℝ)=0 := congrArg Subtype.val h
    rw [hx,zero_div,sub_zero]
    exact le_max_left _ _
  · have hzero : minWt p.2=0 := le_antisymm (hi ▸ minWt_le p.2 i) (minWt_nn _)
    rw [hzero,mul_zero,sub_zero]
    exact le_max_right _ _

/-- An explicit retraction of the whole prism onto its base and sides;
it fixes a boundary point even when several simplex weights vanish. -/
def prismRetraction (d : ℕ) : C(Prism d,prismShell d) :=
  ⟨fun p => ⟨(timeEnd p,pointEnd p),ends_in_shell p⟩,(timeEnd_cont.prodMk pointEnd_cont).subtype_mk ends_in_shell⟩

theorem prismRetraction_fixed (p : prismShell d) : prismRetraction d p.val=p := by
  have h := den_eq_one p.val p.property
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change (2*den p.val-2+(p.val.1:ℝ))/den p.val=(p.val.1:ℝ)
    rw [h]; ring
  · apply StdSimplex.ext
    ext i
    change (pointEnd p.val).weights i=p.val.2.weights i
    rw [pointEnd_weight]
    simp [weightsEnd,h]

variable {Y : Type*} [TopologicalSpace Y]

/-- Extension of an entire compatible family of moving faces. The
initial simplex may have arbitrary image in the target. -/
theorem extend_simplex_face_tracks (n : ℕ) (f : C(Dom (n+1),Y))
    (move : Fin (n+1) → C(unitInterval×Dom n,Y)) (beg : ∀ i x,move i (0,x)=f (faceMap i x))
    (agree : ∀ (t : unitInterval) (x : Dom (n+1)) i j (hi : x.weights i=0) (hj : x.weights j=0),
      move i (t,omitZero i x hi)=move j (t,omitZero j x hj)) :
    ∃ H : C(unitInterval×Dom (n+1),Y),(∀ x,H (0,x)=f x) ∧ ∀ t i v,H (t,faceMap i v)=move i (t,v) := by
  let E := prismShell n
  let U : Option (Fin (n+1)) → Set E
    | none => {x | x.val.1=0}
    | some i => {x | x.val.2.weights i=0}
  have closed (i : Option (Fin (n+1))) : IsClosed (U i) := by
    cases i with
    | none => exact isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
    | some i => exact isClosed_eq ((StdSimplex.continuous_weights_apply ℝ i).comp
        (continuous_snd.comp continuous_subtype_val)) continuous_const
  have all (v : E) : ∃ i,v∈U i := by
    obtain h | ⟨i,hi⟩ := v.property
    · exact ⟨none,h⟩
    · exact ⟨some i,hi⟩
  let dropFace (i : Fin (n+1)) (x : U (some i)) := omitZero i x.val.val.2 x.property
  have co (i : Fin (n+1)) : Continuous (dropFace i) := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).isInducing.continuous_iff.mpr
    apply continuous_pi
    intro j
    let incl : U (some i) → Dom (n+1) := fun z => z.val.val.2
    have ci : Continuous incl := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    simp only [Function.comp_apply,dropFace,omitZero_apply]
    exact (StdSimplex.continuous_weights_apply ℝ (i.succAbove j)).comp ci
  let val : (i : Option (Fin (n+1))) → C(U i,Y)
    | none => ⟨fun z => f z.val.val.2,f.continuous.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))⟩
    | some i => ⟨fun z => move i (z.val.val.1,dropFace i z),(move i).continuous.comp
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk (co i))⟩
  have same (v : E) (i j) (hi : v∈U i) (hj : v∈U j) : val i ⟨v,hi⟩=val j ⟨v,hj⟩ := by
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j =>
        change f v.val.2=move j (v.val.1,omitZero j v.val.2 hj)
        rw [show v.val.1=0 from hi,beg,faceMap_omit]
    | some i =>
      cases j with
      | none =>
        change move i (v.val.1,omitZero i v.val.2 hi)=f v.val.2
        rw [show v.val.1=0 from hj,beg,faceMap_omit]
      | some j => exact agree v.val.1 v.val.2 i j hi hj
  obtain ⟨out,keep⟩ := paste_closed U closed all val same
  let H := out.comp (prismRetraction n)
  refine ⟨H,?_,?_⟩
  · intro x
    let p : E := ⟨(0,x),Or.inl rfl⟩
    exact (congrArg out (prismRetraction_fixed p)).trans (keep p none rfl)
  · intro t i x
    let p : E := ⟨(t,faceMap i x),Or.inr ⟨i,faceMap_zero i x⟩⟩
    have here := (congrArg out (prismRetraction_fixed p)).trans (keep p (some i) (faceMap_zero i x))
    change H (t,faceMap i x)=move i (t,omitZero i (faceMap i x) (faceMap_zero i x)) at here
    rw [omit_faceMap] at here
    exact here

/-- The boundary, as a subset of the original bundled singular simplex. -/
def boundarySet (n : ℕ) : Set (Dom (n+1)) := {x | ∃ i,x.weights i=0}

theorem boundarySet_closed (n : ℕ) : IsClosed (boundarySet n) := by
  have eq : boundarySet n=⋃ i : Fin (n+1),{x : Dom (n+1) | x.weights i=0} := by ext x; simp [boundarySet]
  rw [eq]
  exact isClosed_iUnion_of_finite fun i => isClosed_eq (StdSimplex.continuous_weights_apply ℝ i) continuous_const

def SimplexRemoval (S : Set Y) (b : ℕ) : Prop :=
  ∀ n<b,∀ f : C(Dom (n+1),Y),(∀ x∈boundarySet n,f x∉S) →
    ∃ g : C(Dom (n+1),Y),Nonempty (f.HomotopyRel g (boundarySet n)) ∧ ∀ x,g x∉S

/-- Apply removal after the prescribed face homotopies have reached their
endpoints. The common time change on every face is independent of its
name and of the given simplex. -/
theorem extend_to_avoiding_simplex {b : ℕ} {S : Set Y} (remove : SimplexRemoval S b)
    (n : ℕ) (hn : n<b) (f : C(Dom (n+1),Y)) (move : Fin (n+1) → C(unitInterval×Dom n,Y))
    (beg : ∀ i x,move i (0,x)=f (faceMap i x))
    (agree : ∀ t (x : Dom (n+1)) i j (hi : x.weights i=0) (hj : x.weights j=0),
      move i (t,omitZero i x hi)=move j (t,omitZero j x hj))
    (good : ∀ i x,move i (1,x)∉S) :
    ∃ H : C(unitInterval×Dom (n+1),Y),(∀ x,H (0,x)=f x) ∧
      (∀ t i x,H (t,faceMap i x)=move i (firstTime t,x)) ∧ ∀ x,H (1,x)∉S := by
  obtain ⟨G,start,face⟩ := extend_simplex_face_tracks n f move beg agree
  let endG : C(Dom (n+1),Y) := ⟨fun x => G (1,x),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have clean (x : Dom (n+1)) (hx : x∈boundarySet n) : endG x∉S := by
    obtain ⟨i,hi⟩ := hx
    let v := omitZero i x hi
    have h : faceMap i v=x := faceMap_omit _ _ _
    change G (1,x)∉S
    rw [←h,face]
    exact good i v
  obtain ⟨last,⟨changeEnd⟩,lastClean⟩ := remove n hn endG clean
  let swap₀ : C(Dom (n+1)×unitInterval,unitInterval×Dom (n+1)) := ⟨Prod.swap,continuous_swap⟩
  let swap₁ : C(unitInterval×Dom (n+1),Dom (n+1)×unitInterval) := ⟨Prod.swap,continuous_swap⟩
  let left := G.comp swap₀
  let right := changeEnd.toHomotopy.toContinuousMap.comp swap₀
  have meet (x) : left (x,1)=right (x,0) := (changeEnd.apply_zero x).symm
  let H := (stitch left right meet).comp swap₁
  refine ⟨H,fun x => (stitch_zero left right meet x).trans (start x),?_,fun x => ?_⟩
  · intro t i x
    by_cases early : (t:ℝ)≤1/2
    · change (if (t:ℝ)≤1/2 then _ else _)=_
      rw [if_pos early]
      exact face _ i x
    · have one : firstTime t=1 := Subtype.ext (min_eq_left (by linarith [lt_of_not_ge early]))
      change (if (t:ℝ)≤1/2 then _ else _)=_
      rw [if_neg early,one]
      exact (changeEnd.eq_fst _ (show faceMap i x∈boundarySet n from ⟨i,faceMap_zero _ _⟩)).trans (face 1 i x)
  · have same : H (1,x)=last x := (stitch_one left right meet x).trans (changeEnd.apply_one x)
    rw [same]
    exact lastClean x

open FlagStarRows.Equatorial SingularSubdivision

/-- Relative compact removal tested on the actual standard singular
simplices, with the affine dimension given by its independent weights. -/
theorem simplexRemoval_of_chart_cover {b : ℕ} {S : Set Y} (closed : IsClosed S)
    (cover : locallyCoveredBad Y S b) : SimplexRemoval S b := by
  intro n hn f clean
  let e := simplexCoordinateHomeomorph n
  let K := range (coordinates (d := n))
  let B := e '' boundarySet n
  have clB : IsClosed B := e.isClosedMap _ (boundarySet_closed n)
  let F := f.comp (_root_.toContinuousMap e.symm)
  have fixed (x : K) (hx : x∈B) : F x∉S := by
    obtain ⟨v,hv,rfl⟩ := hx
    change f (e.symm (e v))∉S
    rw [e.symm_apply_apply]
    exact clean v hv
  obtain ⟨g,⟨h⟩,_,avoid⟩ := relative_manifold_avoidance K (isCompact_range coordinates_embedding.continuous)
    (bundledSimplexCoordinatesCover n b hn) S closed cover B clB F fixed univ isOpen_univ (fun _ => mem_univ _)
  let back : C(unitInterval×Dom (n+1),Y) := ⟨fun p => h (p.1,e p.2),h.continuous.comp
    (continuous_fst.prodMk (e.continuous.comp continuous_snd))⟩
  refine ⟨g.comp (_root_.toContinuousMap e),⟨{toContinuousMap := back,map_zero_left := ?_,map_one_left := ?_,prop' := ?_}⟩,
    fun x => avoid (e x)⟩
  · intro x
    exact (h.apply_zero (e x)).trans (congrArg f (e.symm_apply_apply x))
  · intro x
    exact h.apply_one (e x)
  · intro t x hx
    exact (h.eq_fst _ (mem_image_of_mem e hx)).trans (congrArg f (e.symm_apply_apply x))

#print axioms prismRetraction_fixed
#print axioms extend_simplex_face_tracks
#print axioms extend_to_avoiding_simplex
#print axioms simplexRemoval_of_chart_cover

end CriticalEmbedding.Coefficients.ColorCarrier.SingularCone
