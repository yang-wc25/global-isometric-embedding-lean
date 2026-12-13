import CriticalEmbedding.Endpoint.AngularGaussianSourceRows

/-! Exchange material and offset derivatives using the original product coordinates. -/

noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open Set Function Filter Bundle Manifold Matrix GlobalEmbedding.Paper CriticalEmbedding.Phase1
open scoped Classical BigOperators ContDiff Topology InnerProductSpace TensorProduct Bundle

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

section OriginalMixedDerivativeToolbox

open Endpoint MeasureTheory Metric

theorem ground_composite_jet_on {X Y Z:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f:Y→Z) (g:X→Y) (x:X) (N k:ℕ) (hk:k≤N)
    {O:Set Y} {U:Set X} (openO:IsOpen O) (openU:IsOpen U) (hx:x∈U)
    (maps:MapsTo g U O) (sf:ContDiffOn ℝ ∞ f O) (sg:ContDiffOn ℝ ∞ g U) {v A L:ℝ} (hv:0<v) (hL:1≤L)
    (outer:∀j≤k,‖iteratedFDeriv ℝ j f (g x)‖≤A)
    (innerB:∀j,1≤j→j≤k→v^j*‖iteratedFDeriv ℝ j g x‖≤L) :
    v^k*‖iteratedFDeriv ℝ k (f∘g) x‖≤(N.factorial:ℝ)*A*L^N := by
  have hA:0≤A:=(norm_nonneg _).trans (outer 0 (Nat.zero_le _))
  have o (j:ℕ) (hj:j≤k):‖iteratedFDerivWithin ℝ j f O (g x)‖≤A:=by
    simpa only [iteratedFDerivWithin_of_isOpen j openO (maps hx)] using outer j hj
  have innerCost (j:ℕ) (first:1≤j) (hj:j≤k):
      ‖iteratedFDerivWithin ℝ j g U x‖≤(L/v)^j:=by
    rw [iteratedFDerivWithin_of_isOpen j openU hx,div_pow]
    apply (le_div_iff₀ (pow_pos hv _)).mpr
    rw [mul_comm]
    exact (innerB j first hj).trans (by simpa only [pow_one] using pow_le_pow_right₀ hL first)
  have chain:=norm_iteratedFDerivWithin_comp_le sf sg (n:=k) (by simp)
    openO.uniqueDiffOn openU.uniqueDiffOn maps hx o innerCost
  rw [iteratedFDerivWithin_of_isOpen k openU hx] at chain
  calc
    _ ≤ v^k*((k.factorial:ℝ)*A*(L/v)^k):=
      mul_le_mul_of_nonneg_left chain (pow_nonneg hv.le _)
    _ = (k.factorial:ℝ)*A*L^k:=by rw [div_pow]; field_simp [hv.ne'] <;> ring
    _ ≤ _:=mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hA)
      (pow_le_pow_right₀ hL hk) (pow_nonneg (zero_le_one.trans hL) _)
      (mul_nonneg (Nat.cast_nonneg _) hA)

theorem ground_composite_jet {X Y Z:Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f:Y→Z) (g:X→Y) (x:X) (N k:ℕ) (hk:k≤N)
    (sf:ContDiff ℝ ∞ f) (sg:ContDiff ℝ ∞ g) {v A L:ℝ} (hv:0<v) (hL:1≤L)
    (outer:∀j≤k,‖iteratedFDeriv ℝ j f (g x)‖≤A)
    (innerB:∀j,1≤j→j≤k→v^j*‖iteratedFDeriv ℝ j g x‖≤L) :
    v^k*‖iteratedFDeriv ℝ k (f∘g) x‖≤(N.factorial:ℝ)*A*L^N :=
  ground_composite_jet_on f g x N k hk isOpen_univ isOpen_univ (mem_univ x)
    (fun _ _=>mem_univ _) sf.contDiffOn sg.contDiffOn hv hL outer innerB

theorem spatial_nested_derivative_norm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f:X→Y) (x:X) (k r:ℕ) :
    ‖iteratedFDeriv ℝ k (iteratedFDeriv ℝ r f) x‖=‖iteratedFDeriv ℝ (r+k) f x‖ := by
  induction k generalizing r with
  | zero => simp [norm_iteratedFDeriv_zero]
  | succ k ih =>
    rw [←norm_iteratedFDeriv_fderiv,fderiv_iteratedFDeriv,
      LinearIsometryEquiv.norm_iteratedFDeriv_comp_left,ih]
    rw [show r+1+k=r+(k+1) by omega]

theorem material_mixed_slices {Z B:Type*} {U W:Type}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {O:Set Z} (op:IsOpen O) (f:Z→B) (sf:ContDiffOn ℝ ∞ f O) {p:Z} (hp:p∈O)
    (u:U→L[ℝ] Z) (v:W→L[ℝ] Z) (j k:ℕ) (w:Fin j→U) :
    iteratedFDeriv ℝ j (fun a:U=>iteratedFDeriv ℝ k (fun b:W=>f (p+u a+v b)) 0) 0 w =
      iteratedFDeriv ℝ k (fun b:W=>iteratedFDeriv ℝ j (fun a:U=>f (p+v b+u a)) 0 w) 0 := by
  let Dv (v : Z) (g : Z → B) (p : Z) : B := fderiv ℝ g p v
  have swapD {g : Z → B} (sg : ContDiffOn ℝ ∞ g O) (v w : Z) :
      Set.EqOn (Dv v (Dv w g)) (Dv w (Dv v g)) O := by
    intro p hp
    have hg : ContDiffAt ℝ ∞ g p := sg.contDiffAt (op.mem_nhds hp)
    have dg : DifferentiableAt ℝ (fderiv ℝ g) p :=
      (hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have read (a b : Z) : Dv a (Dv b g) p = fderiv ℝ (fderiv ℝ g) p a b := by
      let ev := ContinuousLinearMap.apply ℝ B b
      change fderiv ℝ (ev ∘ fderiv ℝ g) p a = _
      rw [fderiv_comp p ev.differentiableAt dg, ev.fderiv] <;> rfl
    rw [read v w, read w v]
    exact (hg.isSymmSndFDerivAt (by simp)) v w
  have sD {g : Z → B} (sg : ContDiffOn ℝ ∞ g O) (v : Z) :
      ContDiffOn ℝ ∞ (Dv v g) O :=
    (sg.fderiv_of_isOpen op (m := ∞) (by simp)).clm_apply contDiffOn_const
  have sameD {g h : Z → B} (eq : Set.EqOn g h O) (v : Z) :
      Set.EqOn (Dv v g) (Dv v h) O := by
    intro p hp
    have «near» : g =ᶠ[𝓝 p] h := by
      filter_upwards [op.mem_nhds hp] with x hx
      exact eq hx
    exact congrArg (fun A : Z →L[ℝ] B ↦ A v) («near».fderiv_eq (𝕜 := ℝ))
  have smoothWord (g : Z → B) (sg : ContDiffOn ℝ ∞ g O) (l : List Z) :
      ContDiffOn ℝ ∞ (l.foldr Dv g) O := by
    induction l with
    | nil => exact sg
    | cons v l ih => exact sD ih v
  have reorder {l m : List Z} (h : l.Perm m) :
      Set.EqOn (l.foldr Dv f) (m.foldr Dv f) O := by
    induction h with
    | nil => intro p hp; rfl
    | cons v _ ih => exact sameD ih v
    | swap a b l => exact swapD (smoothWord f sf l) b a
    | trans _ _ ih₁ ih₂ => intro p hp; exact (ih₁ hp).trans (ih₂ hp)
  have swapBlocks (ws vs : List Z) : Set.EqOn
      (ws.foldr Dv (vs.foldr Dv f)) (vs.foldr Dv (ws.foldr Dv f)) O := by
    simpa only [List.foldr_append] using
      (reorder (List.perm_append_comm : (ws ++ vs).Perm (vs ++ ws)))
  have unpack (g : Z → B) (sg : ContDiffOn ℝ ∞ g O) :
      ∀ (l : ℕ) (w : Fin l → Z), Set.EqOn
      (fun p ↦ iteratedFDeriv ℝ l g p w) ((List.ofFn w).foldr Dv g) O := by
    intro l
    induction l with
    | zero => intro w p hp; simp only [List.ofFn_zero, List.foldr_nil, iteratedFDeriv_zero_apply]
    | succ l ih =>
      intro w p hp
      have h : DifferentiableAt ℝ (iteratedFDeriv ℝ l g) p :=
        (sg.contDiffAt (op.mem_nhds hp)).differentiableAt_iteratedFDeriv
          (lt_of_lt_of_le (show (l : ℕ∞ω) < ↑(l+1) by exact_mod_cast Nat.lt_succ_self l) (by simp))
      simpa only [List.ofFn_succ, List.foldr_cons] using!
        (h.iteratedFDeriv_succ_apply_left' (m := w)).trans (sameD (ih (Fin.tail w)) (w 0) hp)

  have readSlice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (L : V →L[ℝ] Z) (b : Z) (g : Z → B) (sg : ContDiffOn ℝ ∞ g O)
      (x : V) (hx : b + L x ∈ O) (l : ℕ) (w : Fin l → V) :
      iteratedFDeriv ℝ l (fun y ↦ g (b + L y)) x w =
        iteratedFDeriv ℝ l g (b + L x) (fun a ↦ L (w a)) := by
    let shift : Z → Z := fun z ↦ b + z
    let S₁ := shift ⁻¹' O
    let S₂ := L ⁻¹' S₁
    have reg : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
    have h₁ : IsOpen S₁ := op.preimage reg.continuous
    have h₂ : IsOpen S₂ := h₁.preimage L.continuous
    have in₁ : L x ∈ S₁ := hx
    have in₂ : x ∈ S₂ := hx
    have gs : ContDiffOn ℝ ∞ (g ∘ shift) S₁ := sg.comp reg.contDiffOn (fun _ hy ↦ hy)
    have jet := L.iteratedFDerivWithin_comp_right gs h₁.uniqueDiffOn h₂.uniqueDiffOn in₁ (i := l) (by simp)
    rw [iteratedFDerivWithin_of_isOpen l h₂ in₂, iteratedFDerivWithin_of_isOpen l h₁ in₁] at jet
    calc
      _ = iteratedFDeriv ℝ l (fun z ↦ g (b + z)) (L x) (fun a ↦ L (w a)) :=
        congrArg (fun T : V [×l]→L[ℝ] B ↦ T w) jet
      _ = _ := congrArg (fun T : Z [×l]→L[ℝ] B ↦ T (fun a ↦ L (w a)))
        (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := g) l b (L x))
  have wordSlice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (L : V →L[ℝ] Z) (b : Z) (g : Z → B) (sg : ContDiffOn ℝ ∞ g O)
      (x : V) (hx : b + L x ∈ O) (l : ℕ) (w : Fin l → V) :
      iteratedFDeriv ℝ l (fun y ↦ g (b + L y)) x w =
        (List.ofFn (fun a ↦ L (w a))).foldr Dv g (b + L x) :=
    (readSlice L b g sg x hx l w).trans (unpack g sg l (fun a ↦ L (w a)) hx)

  have nested {A V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (I : A →L[ℝ] Z) (J : V →L[ℝ] Z)
      (h k : ℕ) (w : Fin h → A) (v : Fin k → V) :
      iteratedFDeriv ℝ h (fun a : A ↦ iteratedFDeriv ℝ k
        (fun b : V ↦ f (p + I a + J b)) 0 v) 0 w =
        (List.ofFn (fun j ↦ I (w j))).foldr Dv
          ((List.ofFn (fun j ↦ J (v j))).foldr Dv f) p := by
    let tail := (List.ofFn (fun j ↦ J (v j))).foldr Dv f
    have st : ContDiffOn ℝ ∞ tail O := smoothWord f sf _
    have cp : Continuous (fun a : A ↦ p + I a) := continuous_const.add I.continuous
    have good : ∀ᶠ a : A in 𝓝 0, p + I a ∈ O :=
      cp.continuousAt.preimage_mem_nhds (op.mem_nhds (by simpa only [map_zero, add_zero] using hp))
    have «near» : (fun a : A ↦ iteratedFDeriv ℝ k (fun b : V ↦ f (p + I a + J b)) 0 v) =ᶠ[𝓝 0]
        (fun a : A ↦ tail (p + I a)) := by
      filter_upwards [good] with a ha
      simpa only [map_zero, add_zero] using
        wordSlice J (p + I a) f sf 0 (by simpa only [map_zero, add_zero] using ha) k v
    calc
      _ = iteratedFDeriv ℝ h (fun a : A ↦ tail (p + I a)) 0 w :=
        congrArg (fun T : A [×h]→L[ℝ] B ↦ T w) ((«near».iteratedFDeriv ℝ h).eq_of_nhds)
      _ = _ := by simpa only [map_zero, add_zero] using
                    wordSlice I p tail st 0 (by simpa only [map_zero, add_zero] using hp) h w
  have mixedRead {A V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (I : A →L[ℝ] Z) (J : V →L[ℝ] Z)
      (h k : ℕ) (w : Fin h → A) (v : Fin k → V) :
      iteratedFDeriv ℝ h (fun a : A ↦ iteratedFDeriv ℝ k (fun b : V ↦ f (p + I a + J b)) 0 v) 0 w =
      iteratedFDeriv ℝ k (fun b : V ↦ iteratedFDeriv ℝ h (fun a : A ↦ f (p + J b + I a)) 0 w) 0 v :=
    (nested I J h k w v).trans ((swapBlocks _ _ hp).trans (nested J I k h v w).symm)
  have mixedJet {A V : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      [NormedAddCommGroup V] [NormedSpace ℝ V] (I : A →L[ℝ] Z) (J : V →L[ℝ] Z)
      (h k : ℕ) (w : Fin h → A) :
      iteratedFDeriv ℝ h (fun a : A ↦ iteratedFDeriv ℝ k
        (fun b : V ↦ f (p + I a + J b)) 0) 0 w =
      iteratedFDeriv ℝ k (fun b : V ↦ iteratedFDeriv ℝ h
        (fun a : A ↦ f (p + J b + I a)) 0 w) 0 := by
    let M := fun a : A ↦ iteratedFDeriv ℝ k (fun b : V ↦ f (p + I a + J b)) 0
    let P := fun a : A ↦ p + I a
    let cut : (Z [×k]→L[ℝ] B) →L[ℝ] (V [×k]→L[ℝ] B) :=
      ContinuousMultilinearMap.compContinuousLinearMapL (F := B) (fun _ : Fin k ↦ J)
    have sP : ContDiff ℝ ∞ P := contDiff_const.add I.contDiff
    have hp₀ : P 0 ∈ O := by simpa only [P, map_zero, add_zero] using hp
    have good : ∀ᶠ a in 𝓝 (0 : A), P a ∈ O :=
      sP.continuous.continuousAt.preimage_mem_nhds (op.mem_nhds hp₀)
    have germ : M =ᶠ[𝓝 (0 : A)] cut ∘ iteratedFDeriv ℝ k f ∘ P := by
      filter_upwards [good] with a ha
      apply ContinuousMultilinearMap.ext
      intro v
      simpa only [map_zero, add_zero] using!
        readSlice J (P a) f sf 0 (by simpa only [map_zero, add_zero] using ha) k v
    have reg : ContDiffAt ℝ ∞ M 0 :=
      (cut.contDiff.contDiffAt.comp 0 (((sf.contDiffAt (op.mem_nhds hp₀)).iteratedFDeriv_right
        (m := ∞) (i := k) (by simp)).comp 0 sP.contDiffAt)).congr_of_eventuallyEq germ
    apply ContinuousMultilinearMap.ext
    intro v
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ V) B v
    have read := ev.iteratedFDeriv_comp_left reg (i := h) (by simp)
    exact (congrArg (fun Q : A [×h]→L[ℝ] B ↦ Q w) read).symm.trans
      (mixedRead I J h k w v)

  exact mixedJet u v j k w

def originalOffsetDifferential {H X B:Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f:H×X→B) (k:ℕ) (p:H×X) : X [×k]→L[ℝ] B :=
  iteratedFDeriv ℝ k (fun y=>f (p.1,y)) p.2

theorem originalOffsetDifferential_formula {H X B:Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f:H×X→B) (sf:ContDiff ℝ ∞ f) (k:ℕ) :
    let L:=ContinuousLinearMap.inr ℝ H X
    let project:=ContinuousMultilinearMap.compContinuousLinearMapL (F:=B) (fun _:Fin k=>L)
    ‖project‖≤1 ∧ originalOffsetDifferential f k=project∘iteratedFDeriv ℝ k f := by
  intro L project
  constructor
  · have nL:‖L‖≤1:=ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x=>by simp [L])
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro T
    apply (T.norm_compContinuousLinearMap_le (fun _:Fin k=>L)).trans
    simp only [one_mul,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)
  · funext p
    have add (y:X):(p.1,(0:X))+L y=(p.1,y):=by simp [L]
    simpa only [originalOffsetDifferential,add,Function.comp_apply] using!
      material_affine_slice_jet f sf (p.1,0) L p.2 k

theorem originalOffsetDifferential_regular {H X B:Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f:H×X→B) (sf:ContDiff ℝ ∞ f) (k:ℕ) :
    ContDiff ℝ ∞ (originalOffsetDifferential f k) := by
  rw [(originalOffsetDifferential_formula f sf k).2]
  exact (ContinuousLinearMap.contDiff _).comp (sf.iteratedFDeriv_right (m:=∞) (i:=k) (by simp))

theorem originalOffsetDifferential_bound {H X B:Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f:H×X→B) (sf:ContDiff ℝ ∞ f) (k l:ℕ) (p:H×X) :
    ‖iteratedFDeriv ℝ l (originalOffsetDifferential f k) p‖≤‖iteratedFDeriv ℝ (k+l) f p‖ := by
  let L:=ContinuousLinearMap.inr ℝ H X
  let projection:=ContinuousMultilinearMap.compContinuousLinearMapL (F:=B) (fun _:Fin k=>L)
  have iden:=originalOffsetDifferential_formula f sf k
  rw [iden.2,projection.iteratedFDeriv_comp_left
    (sf.iteratedFDeriv_right (m:=∞) (i:=k) (by simp)).contDiffAt (by simp : (l:ℕ∞ω)≤∞)]
  apply (projection.norm_compContinuousMultilinearMap_le _).trans
  rw [spatial_nested_derivative_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) iden.1

/-- Commuting independent material and offset directions does not
differentiate the material parameter in an offset slot. -/
theorem frozen_material_offset_exchange {Z X:Type} {B:Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup B] [NormedSpace ℝ B] (f:Z×X→B) (reg:ContDiff ℝ ∞ f)
    (p:Z) (y:X) (q k:ℕ) (v:Fin q→Z) :
    iteratedFDeriv ℝ k (fun t:X=>iteratedFDeriv ℝ q (fun a:Z=>f (a,t)) p v) y=
      iteratedFDeriv ℝ q (fun a:Z=>originalOffsetDifferential f k (a,y)) p v := by
  let I:=ContinuousLinearMap.inl ℝ Z X
  let J:=ContinuousLinearMap.inr ℝ Z X
  let P:Z×X:=(p,y)
  have left (a:Z) (b:X):P+I a+J b=(p+a,y+b):=by ext <;> simp [P,I,J]
  have right (a:Z) (b:X):P+J b+I a=(p+a,y+b):=by ext <;> simp [P,I,J]
  have eqn:=material_mixed_slices isOpen_univ f reg.contDiffOn (p:=P) (mem_univ _) I J q k v
  let G := fun a : Z => originalOffsetDifferential f k (a,y)
  let H := fun b : X => iteratedFDeriv ℝ q (fun a : Z => f (a,b)) p v
  have lf : (fun a : Z => iteratedFDeriv ℝ k (fun b : X => f (P+I a+J b)) 0) =
      (fun a => G (p+a)) := by
    funext a
    simp only [left]
    simpa only [add_zero] using!
      (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun b : X => f (p+a,b)) k y 0)
  have rf : (fun b : X => iteratedFDeriv ℝ q (fun a : Z => f (P+J b+I a)) 0 v) =
      (fun b => H (y+b)) := by
    funext b
    simp only [right]
    simpa only [add_zero] using! congrArg (fun T : Z [×q]→L[ℝ] B => T v)
      (iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun a : Z => f (a,y+b)) q p 0)
  rw [lf,rf,iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := G) q p 0,
    iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := H) k y 0,add_zero p,add_zero y] at eqn
  exact eqn.symm

end OriginalMixedDerivativeToolbox

#print axioms ground_composite_jet_on
#print axioms ground_composite_jet
#print axioms spatial_nested_derivative_norm
#print axioms material_mixed_slices
#print axioms originalOffsetDifferential_formula
#print axioms originalOffsetDifferential_regular
#print axioms originalOffsetDifferential_bound
#print axioms frozen_material_offset_exchange

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
