import CriticalEmbedding.Coefficients.RelativeChartAvoidance
import CriticalEmbedding.Coefficients.SingularSubdivisionRealization
import Mathlib.Topology.TietzeExtension

/-! Relative avoidance on the standard simplex underlying the actual
singular chains. Its dimension is the number of independent weights. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
open Set Function Convexity SingularSubdivision
open scoped Classical Topology ContDiff BigOperators

/-- One free real coordinate for each noninitial vertex. -/
def barycentricAffineCoordinates (d : ℕ) (t : Fin d → ℝ) : Vertex d → ℝ :=
  Fin.cons (1-∑ i,t i) t

theorem barycentricAffineCoordinates_smooth (d : ℕ) : ContDiff ℝ ∞ (barycentricAffineCoordinates d) := by
  apply contDiff_pi.mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_const.sub (ContDiff.sum (s := Finset.univ) (fun j _ => contDiff_apply ℝ _ j))
  · exact contDiff_apply ℝ _ j

theorem barycentricAffineCoordinates_recovers {d : ℕ} (x : Domain d) :
    barycentricAffineCoordinates d (fun i => x.weights i.succ)=coordinates x := by
  funext i
  refine Fin.cases ?_ (fun _ => rfl) i
  change 1 - ∑ j : Fin d, x.weights j.succ = x.weights 0
  have h := x.total_of_fintype
  rw [Fin.sum_univ_succ] at h
  linarith

theorem bundledSimplexCoordinatesCover (d b : ℕ) (dim : d<b) :
    smoothImagesIn (range (coordinates (d := d))) univ (fun j => j<b) := by
  let e : Σ k : ℕ,Set (Fin k → ℝ) × ((Fin k → ℝ) → (Vertex d → ℝ)) :=
    ⟨d,univ,barycentricAffineCoordinates d⟩
  refine ⟨{e},countable_singleton _,?_,?_⟩
  · intro q hq
    obtain rfl : q=e := hq
    exact ⟨dim,isOpen_univ,(barycentricAffineCoordinates_smooth d).contDiffOn,subset_univ _⟩
  · rintro _ ⟨x,rfl⟩
    exact mem_iUnion₂.mpr ⟨e,mem_singleton _,fun i => x.weights i.succ,mem_univ _,barycentricAffineCoordinates_recovers x⟩

def simplexCoordinateHomeomorph (d : ℕ) : Domain d ≃ₜ range (coordinates (d := d)) := by
  let e := Equiv.ofInjective _ (coordinates_embedding (d := d)).injective
  refine { e with
    continuous_toFun := (coordinates_embedding (d := d)).continuous.subtype_mk _
    continuous_invFun := ?_ }
  apply coordinates_embedding.isInducing.continuous_iff.mpr
  have eq : coordinates ∘ e.symm=Subtype.val := funext fun t => congrArg Subtype.val (e.apply_symm_apply t)
  change Continuous (coordinates ∘ e.symm)
  rw [eq]
  exact continuous_subtype_val

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- These are tests on the same bundled simplex used by TopCat.toSSet.
The compact trace can be any union of specified faces. -/
def relativeSimplexAvoidance (S V : Set Y) (b : ℕ) : Prop :=
  ∀ d<b,∀ (B : Set (Domain d)),IsCompact B → ∀ f : C(Domain d,Y),
    (∀ x,f x∈V) → MapsTo f B (V \ S) → ∀ tol>0,
    ∃ (H : C(unitInterval×Domain d,Y)) (W : Set (Domain d)),IsOpen W ∧ B⊆W ∧
      (∀ x,H (0,x)=f x) ∧ (∀ t,∀ x∈W,H (t,x)=f x) ∧
      (∀ t x,H (t,x)∈V ∧ ‖H (t,x)-f x‖<tol) ∧ (∀ x,H (1,x)∉S)

theorem smoothImagesIn.relative_singular_simplex {S T V : Set Y} {b : ℕ}
    (cover : smoothImagesIn S T (fun j => j+b≤Module.finrank ℝ Y))
    (op : IsOpen V) (good : IsOpen (V \ S)) : relativeSimplexAvoidance S V b := by
  intro d hd B hB f inside boundary tol eps
  let K := range (coordinates (d := d))
  let e := simplexCoordinateHomeomorph d
  have compact : IsCompact K := isCompact_range coordinates_embedding.continuous
  obtain ⟨H,W,cont,openW,inc,start,fixed,small,avoid⟩ := cover.relative_compact_test op good K compact
    (bundledSimplexCoordinatesCover d b hd) (e '' B) (hB.image e.continuous) (f ∘ e.symm)
    (f.continuous.comp e.symm.continuous) (fun y => inside (e.symm y)) (by
      rintro _ ⟨x,hx,rfl⟩
      simpa only [comp_apply,e.symm_apply_apply] using boundary hx) tol eps
  let back (q : unitInterval×Domain d) := (q.1,e q.2)
  refine ⟨⟨H ∘ back,cont.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))⟩,e ⁻¹' W,
    openW.preimage e.continuous,fun x hx => inc ⟨x,hx,rfl⟩,?_,?_,?_,?_⟩
  · intro x
    change H (0,e x) = f x
    simpa only [comp_apply,e.symm_apply_apply] using start (e x)
  · intro t x hx
    change H (t,e x) = f x
    simpa only [comp_apply,e.symm_apply_apply] using fixed t (e x) hx
  · intro t x
    change H (t,e x) ∈ V ∧ ‖H (t,e x) - f x‖ < tol
    simpa only [comp_apply,e.symm_apply_apply] using small t (e x)
  · exact fun x => avoid (e x)

/-- If two boundaries agree under a given pair of face maps, their
entire fixed traces agree under those same face maps. This includes
different faces of a single simplex and identifications with a sign. -/
theorem relativeTraces_agree {d e : ℕ} {Q : Type*} (f : Domain d → Y) (g : Domain e → Y)
    (F : unitInterval×Domain d → Y) (G : unitInterval×Domain e → Y)
    (s : Q → Domain d) (t : Q → Domain e) (prescribed : ∀ p,f (s p)=g (t p))
    (fixedF : ∀ τ p,F (τ,s p)=f (s p)) (fixedG : ∀ τ p,G (τ,t p)=g (t p)) :
    ∀ τ p,F (τ,s p)=G (τ,t p) := fun τ p => (fixedF τ p).trans ((prescribed p).trans (fixedG τ p).symm)


private def clipVector (r : ℝ) (v : Y) := (r/max r ‖v‖) • v

private theorem clipVector_continuous {r : ℝ} (hr : 0<r) : Continuous (clipVector (Y := Y) r) :=
  (continuous_const.div (continuous_const.max continuous_norm) (fun _ => (hr.trans_le (le_max_left _ _)).ne')).smul continuous_id

private theorem clipVector_same {r : ℝ} (hr : 0<r) (v : Y) (hv : ‖v‖≤r) : clipVector r v=v := by
  rw [clipVector,max_eq_left hv,div_self hr.ne',one_smul]

private theorem clipVector_bound {r : ℝ} (hr : 0<r) (v : Y) : ‖clipVector r v‖≤r := by
  by_cases h : ‖v‖≤r
  · simpa only [clipVector_same hr v h] using h
  · have pos : 0<‖v‖ := hr.trans (lt_of_not_ge h)
    rw [clipVector,norm_smul,Real.norm_eq_abs,max_eq_right (le_of_lt (lt_of_not_ge h)),
      abs_of_pos (div_pos hr pos),div_mul_cancel₀ _ pos.ne']

/-- Extend the complete live face trajectory, at the original time.
The displacement upstairs is at most twice the bound on the faces. -/
theorem extend_chart_face_tracks {d : ℕ} (B : Set (Domain d)) (closed : IsClosed B)
    (f : C(Domain d,Y)) (F : C(unitInterval×B,Y)) (atZero : ∀ x,F (0,x)=f x.val)
    (r : ℝ) (pos : 0<r) (close : ∀ t x,‖F (t,x)-f x.val‖≤r) :
    ∃ E : C(unitInterval×Domain d,Y),(∀ x,E (0,x)=f x) ∧ (∀ t x,E (t,x.val)=F (t,x)) ∧
      ∀ t x,‖E (t,x)-f x‖≤2*r := by
  let side : Set (unitInterval×Domain d) := Prod.snd ⁻¹' B
  have hSide : IsClosed side := closed.preimage continuous_snd
  let face (q : side) : unitInterval×B := (q.val.1,⟨q.val.2,q.property⟩)
  have cface : Continuous face := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  let k := Module.finrank ℝ Y
  let coord : (Fin k → ℝ) ≃L[ℝ] Y := ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ)
  let diff (p : side) := F (face p)-f p.val.2
  let displacement : C(side,Fin k → ℝ) := ⟨coord.symm ∘ diff,coord.symm.continuous.comp
    ((F.continuous.comp cface).sub (f.continuous.comp (continuous_snd.comp continuous_subtype_val)))⟩
  letI : T2Space (Domain d) := (coordinates_embedding (d := d)).t2Space
  obtain ⟨extension,same⟩ := ContinuousMap.exists_restrict_eq hSide displacement
  let A (p : unitInterval×Domain d) := clipVector r (coord (extension p))
  have cA : Continuous A := (clipVector_continuous pos).comp (coord.continuous.comp extension.continuous)
  have bound (p) : ‖A p‖≤r := clipVector_bound pos _
  have values (t : unitInterval) (x : B) : A (t,x.val)=F (t,x)-f x.val := by
    have sub := DFunLike.congr_fun same (⟨(t,x.val),x.property⟩ : side)
    change extension (t,x.val)=coord.symm (F (t,x)-f x.val) at sub
    change clipVector r (coord (extension (t,x.val)))=_
    rw [sub,coord.apply_symm_apply,clipVector_same pos _ (close _ _)]
  let E (p : unitInterval×Domain d) := f p.2+(A p-A (0,p.2))
  refine ⟨⟨E,(f.continuous.comp continuous_snd).add (cA.sub (cA.comp (continuous_const.prodMk continuous_snd)))⟩,
    fun x => by simp [E],?_,?_⟩
  · intro t x
    change f x.val+(A (t,x.val)-A (0,x.val))=_
    rw [values,values,atZero]
    abel
  · intro t x
    change ‖(f x+(A (t,x)-A (0,x)))-f x‖≤2*r
    rw [add_sub_cancel_left]
    linarith [norm_sub_le (A (t,x)) (A (0,x)),bound (t,x),bound (0,x)]

private theorem compact_simplex_chart_margin {d : ℕ} (f : C(Domain d,Y)) (V : Set Y) (openV : IsOpen V)
    (inside : ∀ x,f x∈V) : ∃ δ>0,∀ x,∀ v : Y,‖v‖<δ → f x+v∈V := by
  let op := openV.preimage ((f.continuous.comp continuous_snd).add continuous_fst :
    Continuous (fun q : Y×Domain d => f q.2+q.1))
  obtain ⟨U,W,openU,_,here,all,works⟩ := generalized_tube_lemma (isCompact_singleton (x := (0:Y)))
    (isCompact_univ : IsCompact (univ : Set (Domain d))) op (by
      rintro ⟨v,x⟩ ⟨hv,_⟩
      have eq : v=0 := hv
      change f x + v ∈ V
      rw [eq,add_zero]
      exact inside x)
  obtain ⟨δ,pos,safe⟩ := Metric.mem_nhds_iff.mp (openU.mem_nhds (here (mem_singleton _)))
  refine ⟨δ,pos,?_⟩
  intro x v hv
  have mem : v ∈ U := safe (show v ∈ Metric.ball (0 : Y) δ by
    simpa only [Metric.mem_ball,dist_zero_right] using hv)
  exact works (show (v,x) ∈ U ×ˢ W from ⟨mem,all (mem_univ x)⟩)

/-- The trace can already be moving on every identified face. It is
extended without changing its parametrization in time. The relative
avoidance perturbation vanishes on those faces, hence the final simplex
agrees at all incidences with every previously elected face trajectory. -/
theorem relativeSimplexAvoidance.extend_moving_faces {S V : Set Y} {b d : ℕ}
    (tests : relativeSimplexAvoidance S V b) (openV : IsOpen V) (dim : d<b)
    (f : C(Domain d,Y)) (inside : ∀ x,f x∈V) (tol : ℝ) (positive : 0<tol) :
    ∃ δ>0,∀ (B : Set (Domain d)),IsClosed B → ∀ F : C(unitInterval×B,Y),
      (∀ x,F (0,x)=f x.val) → (∀ t x,‖F (t,x)-f x.val‖≤δ) → (∀ x,F (1,x)∉S) →
      ∃ H : C(unitInterval×Domain d,Y),(∀ x,H (0,x)=f x) ∧ (∀ t x,H (t,x.val)=F (t,x)) ∧
        (∀ t x,H (t,x)∈V ∧ ‖H (t,x)-f x‖<tol) ∧ (∀ x,H (1,x)∉S) := by
  obtain ⟨η,hη,vMargin⟩ := compact_simplex_chart_margin f V openV inside
  let δ := min tol η/4
  have hδ : 0<δ := div_pos (lt_min positive hη) (by norm_num)
  have safeTol : 3*δ<tol := by dsimp [δ]; linarith [min_le_left tol η,lt_min positive hη]
  have safeV : 3*δ<η := by dsimp [δ]; linarith [min_le_right tol η,lt_min positive hη]
  refine ⟨δ,hδ,?_⟩
  intro B closed F atZero close clean
  obtain ⟨E,initial,onB,move⟩ := extend_chart_face_tracks B closed f F atZero δ hδ close
  let g : C(Domain d,Y) := ⟨fun x => E (1,x),E.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have inV (x : Domain d) : g x∈V := by
    have h := vMargin x (g x-f x) (lt_of_le_of_lt (move 1 x) (by linarith))
    rw [show f x+(g x-f x)=g x by abel] at h
    exact h
  have goodB : MapsTo g B (V \ S) := by
    intro x hx
    refine ⟨inV x,?_⟩
    change E (1,x)∉S
    rw [onB 1 ⟨x,hx⟩]
    exact clean _
  obtain ⟨G,W,_,BW,start,fixed,fee,done⟩ := tests d dim B closed.isCompact g inV goodB δ hδ
  let out (p : unitInterval×Domain d) := E p+(G p-g p.2)
  have cont : Continuous out := E.continuous.add (G.continuous.sub (g.continuous.comp continuous_snd))
  refine ⟨⟨out,cont⟩,?_,?_,?_,?_⟩
  · intro x
    change E (0,x)+(G (0,x)-g x)=f x
    rw [start,sub_self,add_zero,initial]
  · intro t x
    change E (t,x.val)+(G (t,x.val)-g x.val)=F (t,x)
    rw [fixed t x.val (BW x.property),sub_self,add_zero,onB]
  · intro t x
    have eq : out (t,x)-f x=(E (t,x)-f x)+(G (t,x)-g x) := by dsimp [out]; abel
    have bound : ‖out (t,x)-f x‖<3*δ := by
      rw [eq]
      linarith [norm_add_le (E (t,x)-f x) (G (t,x)-g x),move t x,(fee t x).2]
    have land := vMargin x _ (bound.trans safeV)
    have recover : f x+(out (t,x)-f x)=out (t,x) := by abel
    rw [recover] at land
    exact ⟨land,bound.trans safeTol⟩
  · intro x
    have eq : out (1,x)=G (1,x) := by change g x+(G (1,x)-g x)=_; abel
    change out (1,x)∉S
    rw [eq]
    exact done x

#print axioms bundledSimplexCoordinatesCover
#print axioms smoothImagesIn.relative_singular_simplex
#print axioms extend_chart_face_tracks
#print axioms relativeSimplexAvoidance.extend_moving_faces

end CriticalEmbedding.Coefficients.FlagStarRows.Equatorial
