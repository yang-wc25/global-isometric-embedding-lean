import CriticalEmbedding.Coefficients.NativeCubicalRimData

/-! # Filling an ordered cube from the actual based boundary product

The last two nonconstant faces are joined by a representative homotopy
relative to their full boundaries. This fills the terminal folded
boundary. The previous folds give homotopies of boundary maps. A
compact quotient by straight rays transfers the filling back to the
original cube, retaining its prescribed values on every face. -/

noncomputable section
open Set Function
open scoped Classical Topology BigOperators

namespace CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces

open SquareFold

variable {X : Type*} [TopologicalSpace X] {b : X}

def ExtendsRim {n : ℕ} (f : RimMap n X) := ∃ F : C(Cubical n,X), ∀ x : CubeRim n,F x.val=f x

private def mid : Ivl := ⟨1/2,by norm_num⟩

private def cubeRay {n : ℕ} (p : Ivl × CubeRim n) : Cubical n := fun i => mix p.1 (p.2.val i) mid

private theorem ray_cont {n : ℕ} : Continuous (cubeRay (n := n)) := by
  apply continuous_pi
  intro i
  have ev : Continuous (fun p : Ivl × CubeRim n => p.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have ctr : Continuous (fun _ : Ivl × CubeRim n => mid) := continuous_const
  exact continuous_mix.comp' (continuous_fst.prodMk (ev.prodMk ctr))

private theorem rim_closed (n : ℕ) : IsClosed (Cube.boundary (Fin n)) := by
  have eq : Cube.boundary (Fin n)=⋃ i : Fin n, {u : Cubical n | u i=0} ∪ {u : Cubical n | u i=1} := by
    ext u; simp [Cube.boundary]
  rw [eq]
  exact isClosed_iUnion_of_finite fun i => (isClosed_eq (continuous_apply _) continuous_const).union
    (isClosed_eq (continuous_apply _) continuous_const)

private def size {n : ℕ} [Nonempty (Fin n)] (u : Cubical n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => |2*(u i:ℝ)-1|)

private theorem size_le {n : ℕ} [Nonempty (Fin n)] (u : Cubical n) : size u≤1 := by
  apply Finset.sup'_le
  intro i _
  exact abs_le.mpr ⟨by linarith [(u i).property.1],by linarith [(u i).property.2]⟩

private theorem mag_le {n : ℕ} [Nonempty (Fin n)] (u : Cubical n) (i : Fin n) : |2*(u i:ℝ)-1|≤size u :=
  Finset.le_sup' (fun j => |2*(u j:ℝ)-1|) (Finset.mem_univ i)

private theorem size_attained {n : ℕ} [Nonempty (Fin n)] (u : Cubical n) :
    ∃ i : Fin n, size u=|2*(u i:ℝ)-1| := by
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |2*(u i:ℝ)-1|)
  exact ⟨i,eq⟩

private theorem cubeRay_onto (n : ℕ) : Surjective (cubeRay (n := n+1)) := by
  intro u
  let r := size u
  have high : r≤1 := size_le u
  have nn : 0≤r := (abs_nonneg _).trans (mag_le u 0)
  by_cases zero : r=0
  · let w : CubeRim (n+1) := ⟨fun _ => 0,⟨0,Or.inl rfl⟩⟩
    refine ⟨(1,w),?_⟩
    funext i
    apply Subtype.ext
    have z : |2*(u i:ℝ)-1|≤r := mag_le _ _
    rw [zero] at z
    have both := abs_le.mp z
    change ((mix 1 (w.val i) mid):ℝ)=(u i:ℝ)
    rw [mix_one]
    change 1/2=(u i:ℝ)
    linarith
  · have pr : 0<r := lt_of_le_of_ne nn (Ne.symm zero)
    let w (i : Fin (n+1)) : Ivl := ⟨(1+(2*(u i:ℝ)-1)/r)/2,by
      have bd := abs_le.mp (mag_le u i)
      have lo : -(1:ℝ)≤(2*(u i:ℝ)-1)/r := (le_div_iff₀ pr).mpr (by linarith [bd.1])
      have hi : (2*(u i:ℝ)-1)/r≤1 := (div_le_iff₀ pr).mpr (by linarith [bd.2])
      constructor <;> linarith⟩
    obtain ⟨i,eq⟩ := size_attained u
    have wr : w∈Cube.boundary (Fin (n+1)) := by
      refine ⟨i,?_⟩
      by_cases neg : 2*(u i:ℝ)-1<0
      · rw [abs_of_neg neg] at eq
        left
        apply Subtype.ext
        change (1+(2*(u i:ℝ)-1)/r)/2=0
        have h : 2*(u i:ℝ)-1 = -r := by dsimp [r]; linarith
        rw [h,neg_div,div_self zero]
        norm_num
      · rw [abs_of_nonneg (le_of_not_gt neg)] at eq
        right
        apply Subtype.ext
        change (1+(2*(u i:ℝ)-1)/r)/2=1
        rw [show 2*(u i:ℝ)-1=r from eq.symm,div_self zero]
        norm_num
    let time : Ivl := ⟨1-r,by constructor <;> linarith⟩
    refine ⟨(time,⟨w,wr⟩),?_⟩
    funext i
    apply Subtype.ext
    change (1-(1-r))*((1+(2*(u i:ℝ)-1)/r)/2)+(1-r)*(1/2)=(u i:ℝ)
    field_simp [zero] <;> ring

private theorem ray_size {n : ℕ} [Nonempty (Fin n)] (p : Ivl × CubeRim n) :
    size (cubeRay p)=1-(p.1:ℝ) := by
  have mag (i : Fin n) : |2*(cubeRay p i:ℝ)-1|=(1-(p.1:ℝ))*|2*(p.2.val i:ℝ)-1| := by
    change |2*((1-(p.1:ℝ))*(p.2.val i:ℝ)+(p.1:ℝ)*(1/2))-1|=_
    rw [show 2*((1-(p.1:ℝ))*(p.2.val i:ℝ)+(p.1:ℝ)*(1/2))-1=(1-(p.1:ℝ))*(2*(p.2.val i:ℝ)-1) by ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr p.1.property.2)]
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    rw [mag]
    exact (mul_le_mul_of_nonneg_left ((mag_le p.2.val i).trans (size_le _)) (sub_nonneg.mpr p.1.property.2)).trans_eq (mul_one _)
  · obtain ⟨i,ei⟩ := p.2.property
    have h := mag_le (cubeRay p) i
    rw [mag] at h
    rcases ei with z|z <;> rw [z] at h <;> norm_num at h ⊢ <;> exact h

/-- A nullhomotopy of the given boundary, with a single terminal value,
fills the actual cube. The target need not be Hausdorff. -/
theorem fill_cube_of_null {n : ℕ} (f : RimMap (n+1) X) (q : X) (H : f.Homotopic (ContinuousMap.const _ q)) :
    ExtendsRim f := by
  obtain ⟨H⟩ := H
  letI : CompactSpace (CubeRim (n+1)) := isCompact_iff_compactSpace.mp (rim_closed _).isCompact
  have quot := Topology.IsQuotientMap.of_surjective_continuous (cubeRay_onto n) ray_cont
  have same (p a : Ivl × CubeRim (n+1)) (eq : cubeRay p=cubeRay a) : H p=H a := by
    have time : p.1=a.1 := Subtype.ext (by
      have z := congrArg size eq
      rw [ray_size,ray_size] at z
      linarith)
    by_cases done : p.1=1
    · have adone := time.symm.trans done
      have hp : H p=q := (congrArg H (Prod.ext done rfl : p=(1,p.2))).trans (H.apply_one p.2)
      have ha : H a=q := (congrArg H (Prod.ext adone rfl : a=(1,a.2))).trans (H.apply_one a.2)
      exact hp.trans ha.symm
    · have nz : 1-(p.1:ℝ)≠0 := sub_ne_zero.mpr (fun e => done (Subtype.ext e.symm))
      have ep : p.2=a.2 := by
        apply Subtype.ext
        funext i
        apply Subtype.ext
        have z := congrArg (fun u : Cubical (n+1) => (u i:ℝ)) eq
        change (1-(p.1:ℝ))*(p.2.val i:ℝ)+(p.1:ℝ)*(1/2)=
          (1-(a.1:ℝ))*(a.2.val i:ℝ)+(a.1:ℝ)*(1/2) at z
        rw [← time] at z
        exact mul_left_cancel₀ nz (add_right_cancel z)
      exact congrArg H (Prod.ext time ep)
  let F (u : Cubical (n+1)) := H ((cubeRay_onto n u).choose)
  have values (p : Ivl × CubeRim (n+1)) : F (cubeRay p)=H p := same _ _ (cubeRay_onto n _).choose_spec
  have eqn : F ∘ cubeRay=H.toContinuousMap := funext values
  have cF : Continuous F := quot.continuous_iff.mpr (eqn.symm ▸ H.continuous)
  refine ⟨⟨F,cF⟩,fun w => ?_⟩
  have samePoint : cubeRay (0,w)=w.val := funext fun _ => mix_zero _ _
  exact (congrArg F samePoint).symm.trans ((values (0,w)).trans (H.apply_zero w))

theorem null_of_filling {n : ℕ} (f : RimMap (n+1) X) (fill : ExtendsRim f) :
    ∃ q : X, f.Homotopic (ContinuousMap.const _ q) := by
  obtain ⟨g,hg⟩ := fill
  refine ⟨g (fun _ => mid),⟨{toContinuousMap := g.comp ⟨cubeRay,ray_cont⟩, map_zero_left := ?_, map_one_left := ?_}⟩⟩
  · intro w
    exact (congrArg g (funext fun j => mix_zero (w.val j) mid)).trans (hg w)
  · intro w
    exact congrArg g (funext fun j => mix_one (w.val j) mid)

theorem unfold_filling {n : ℕ} (i : Fin (n+1)) (f : RimMap (n+2) X) (fill : ExtendsRim (foldRim i f)) :
    ExtendsRim f := by
  obtain ⟨q,contract⟩ := null_of_filling _ fill
  have move : f.Homotopic (foldRim i f) :=
    ⟨{toContinuousMap := f.comp (rimTrack i),map_zero_left := fun p => congrArg f (rimTrack_zero i p),
      map_one_left := fun _ => rfl}⟩
  exact fill_cube_of_null f q (move.trans contract)

def rimFactor {n : ℕ} [Nontrivial (Fin n)] (f : RimMap (n+1) X) (h : RimRidges f b) (i : Fin (n+1)) :=
  signFactor i.val (rimClass f h i 0 (Or.inl rfl)) (rimClass f h i 1 (Or.inr rfl))

def rimProduct {n : ℕ} [Nontrivial (Fin n)] (f : RimMap (n+1) X) (h : RimRidges f b) :
    HomotopyGroup (Fin n) X b := ∏ i,rimFactor f h i

private theorem fold_invariant {n : ℕ} [Nontrivial (Fin (n+1))] (i : Fin (n+1)) (f : RimMap (n+2) X)
    (h : RimRidges f b) : rimProduct (foldRim i f) (foldedRim_ok i f h)=rimProduct f h := by
  let g := foldRim i f
  let hg := foldedRim_ok i f h
  obtain ⟨left,right⟩ := rim_fold_active i f h
  have collapsed (v : Ivl) (hv : EndOf v) : rimClass g hg i.succ v hv=1 :=
    rim_constant_face g hg i.succ v hv (fun p ep => quiet_fold_terminal i f h p (ep.symm ▸ hv))
  change ∏ j,rimFactor g hg j=∏ j,rimFactor f h j
  rw [split_prod i (rimFactor g hg),split_prod i (rimFactor f h)]
  congr 1
  · exact (congrArg₂ (· * ·)
      (congrArg₂ (signFactor i.val) left right)
      (congrArg₂ (signFactor (i.val+1)) (collapsed 0 (Or.inl rfl)) (collapsed 1 (Or.inr rfl)))).trans
        (factor_pair i.val (rimClass f h i.castSucc 0 (Or.inl rfl))
          (rimClass f h i.castSucc 1 (Or.inr rfl))
          (rimClass f h i.succ 0 (Or.inl rfl))
          (rimClass f h i.succ 1 (Or.inr rfl)))
  · exact Finset.prod_congr rfl (fun j _ => congrArg₂ (signFactor (passiveIndex i j).val)
      (rim_fold_passive i f h j _ (Or.inl rfl)) (rim_fold_passive i f h j _ (Or.inr rfl)))

private def quietRim {n : ℕ} (j : ℕ) (f : RimMap n X) (b : X) :=
  ∀ p : CubeRim n, ∀ a : Fin n,j≤a.val → EndOf (p.val a) → f p=b

private theorem quiet_retreat {n : ℕ} (i : Fin (n+1)) (f : RimMap (n+2) X) (h : RimRidges f b)
    (old : quietRim (i.val+2) f b) : quietRim (i.val+1) (foldRim i f) b := by
  intro p a high ep
  rcases axis_cases i a with rfl|rfl|⟨j,rfl⟩
  · change i.val + 1 ≤ i.val at high
    omega
  · exact quiet_fold_terminal i f h p ep
  · have diff : (passiveIndex i j).val≠i.val+1 := by
      intro eq
      have ne : i.castSucc.succAbove (i.succAbove j) = i.succ := Fin.ext eq
      exact (Fin.succAbove_ne i j) (Fin.succAbove_right_injective (ne.trans (Fin.succAbove_castSucc_self i).symm))
    exact old (rimTrack i (1,p)) _ (by omega) ((passive_unchanged i j 1 p.val).symm ▸ ep)

private theorem quiet_fills {n : ℕ} [Nontrivial (Fin (n+1))] (f : RimMap (n+2) X) (h : RimRidges f b)
    (quiet : quietRim 1 f b) (one : rimProduct f h=1) : ExtendsRim f := by
  have same (i : Fin (n+1)) (v : Ivl) (hv : EndOf v) : rimClass f h i.succ v hv=1 :=
    rim_constant_face f h i.succ v hv (fun p ep => quiet p i.succ (Nat.succ_pos i.val) (ep.symm ▸ hv))
  have factors : ∏ i : Fin (n+1),rimFactor f h i.succ=1 := by
    apply Finset.prod_eq_one
    exact fun i _ => factors_same _ _ _ ((same i 0 (Or.inl rfl)).trans (same i 1 (Or.inr rfl)).symm)
  change ∏ j,rimFactor f h j=1 at one
  rw [Fin.prod_univ_succ,factors,mul_one] at one
  have sameEnds : rimClass f h 0 0 (Or.inl rfl)=rimClass f h 0 1 (Or.inr rfl) := by
    simpa only [rimFactor,signFactor,Fin.val_zero,Nat.zero_mod,if_true,div_eq_one] using one
  obtain ⟨H⟩ : GenLoop.Homotopic (rimLoop f h 0 0 (Or.inl rfl)) (rimLoop f h 0 1 (Or.inr rfl)) :=
    Quotient.exact sameEnds
  let F : C(Cubical (n+2),X) := H.toContinuousMap.comp
    ⟨fun u => (u 0,fun i => u i.succ),(continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)⟩
  refine ⟨F,?_⟩
  intro p
  let u := fun i : Fin (n+1) => p.val i.succ
  have eqFace (v : Ivl) (hv : EndOf v) (atv : p.val 0=v) : facePoint 0 v hv u=p := by
    apply Subtype.ext
    change faceVector 0 v u=p.val
    rw [← atv]
    have rest : faceVector 0 (p.val 0) (fun j => p.val ((0 : Fin (n+2)).succAbove j)) = p.val :=
      Fin.insertNth_self_removeNth _ _
    simpa only [Fin.zero_succAbove,u] using rest
  obtain ⟨i,ei⟩ := p.property
  refine Fin.cases (motive := fun i => EndOf (p.val i) → _) ?_ (fun j hj => ?_) i ei
  · rintro (zero|unit)
    · change H (p.val 0,u)=f p
      rw [zero,H.apply_zero]
      exact congrArg f (eqFace _ _ zero)
    · change H (p.val 0,u)=f p
      rw [unit,H.apply_one]
      exact congrArg f (eqFace _ _ unit)
  · have ru : u∈Cube.boundary (Fin (n+1)) := ⟨j,hj⟩
    exact ((H.eq_fst (p.val 0) ru).trans ((rimLoop f h 0 0 (Or.inl rfl)).property u ru)).trans
      (quiet p j.succ (Nat.succ_pos j.val) hj).symm

private theorem fold_fill_induction {n : ℕ} [Nontrivial (Fin (n+1))] (j : ℕ) (room : j≤n+1)
    (f : RimMap (n+2) X) (h : RimRidges f b) (old : quietRim (j+1) f b) (one : rimProduct f h=1) :
    ExtendsRim f := by
  induction j generalizing f with
  | zero => exact quiet_fills f h old one
  | succ j ih =>
    let i : Fin (n+1) := ⟨j,by omega⟩
    exact unfold_filling i f (ih (by omega) (foldRim i f) (foldedRim_ok i f h)
      (quiet_retreat i f h old) ((fold_invariant i f h).trans one))

/-- If the oriented product of the faces of the given boundary map is
the identity of the actual homotopy group, it extends with exactly the
given trace on the original cube. -/
theorem fill_of_rimProduct_one (n : ℕ) (f : RimMap (n+3) X) (h : RimRidges f b) (one : rimProduct f h=1) :
    ExtendsRim f := fold_fill_induction (n+2) le_rfl f h (by intro p a high; omega) one

#print axioms fill_cube_of_null
#print axioms null_of_filling
#print axioms unfold_filling
#print axioms fill_of_rimProduct_one

end CriticalEmbedding.Coefficients.ColorCarrier.RelativeDisks.OrderedFaces
