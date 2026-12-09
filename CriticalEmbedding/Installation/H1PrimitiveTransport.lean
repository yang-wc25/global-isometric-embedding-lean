import CriticalEmbedding.Installation.H1FixedCoverTransport
import CriticalEmbedding.Reference.HeightPathControl

/-! # A small genuine primitive in the fixed normal-cover radius

The compact amplitude and phase fix the derivative cost before choosing its
scale. Linear dependence of the correction on its signed amplitude allows a
common frequency cutoff for every amplitude in the chosen interval.
-/

noncomputable section
open Bundle Manifold Set Filter Topology GlobalEmbedding.Paper
open scoped ContDiff Topology InnerProductSpace NNReal

namespace CriticalEmbedding.Installation
variable {n N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

omit [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] in
/-- The same signed amplitude multiplier scales the whole physical primitive,
including at zero frequency or zero multiplier. -/
theorem primitiveCorrection_scaled_amplitude (scale₁ f : ℝ) (a φ : M → ℝ) (e₁ e₂ : M → E N) :
    Reference.primitiveCorrection f (fun x => scale₁*a x) φ e₁ e₂ =
      fun x => scale₁ • Reference.primitiveCorrection f a φ e₁ e₂ x := by
  funext x
  simp only [Reference.primitiveCorrection,smul_smul,mul_div_assoc]

omit [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M] in
/-- The update has exactly this size at any point where the original frame
is orthonormal. Nonzero amplitudes therefore really change the map. -/
theorem scaled_primitive_position_exact (P : M → E N) (a φ : M → ℝ) (e : Fin 2 → M → E N)
    (l f : ℝ) (hf : 0 < f) (x : M) (he : Orthonormal ℝ (fun j => e j x)) :
    ‖(P + Reference.primitiveCorrection f (fun y => l*a y) φ (e 0) (e 1)) x - P x‖ = |l*a x| / f := by
  have hinner := orthonormal_iff_ite.mp he
  have hu := (Reference.primitive_circle_frame_unit (f*φ x) (e 0 x) (e 1 x)
    (by simpa using hinner 0 0) (by simpa using hinner 1 1) (by simpa using hinner 0 1)).1
  rw [real_inner_self_eq_norm_sq] at hu
  have hnorm : ‖Reference.primitiveCircle (f*φ x) (e 0 x) (e 1 x)‖ = 1 := by
    nlinarith [norm_nonneg (Reference.primitiveCircle (f*φ x) (e 0 x) (e 1 x))]
  simp only [Pi.add_apply,add_sub_cancel_left,Reference.primitiveCorrection,norm_smul,
    Real.norm_eq_abs,abs_div,abs_of_pos hf,hnorm,mul_one]

/-- For every prescribed physical derivative tolerance, choose the nonzero
amplitude window first. After specifying the desired position error, one
frequency cutoff serves the whole signed window. -/
theorem exists_scaled_primitive_c1_window [CompactSpace M] (g : Reference.Draft.Metric n M)
    (P : M → E N) (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (U : Set M) (hU : IsOpen U) (v : Fin 2 → M → E N)
    (hv : ∀ j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (v j) U)
    (hcols : ∀ x ∈ U, (∀ j, v j x ∈ normalSpace (I := 𝓘(ℝ,E n)) P x) ∧ Orthonormal ℝ (fun j => v j x))
    (a φ : M → ℝ) (hs : tsupport a ⊆ U)
    (ha : ∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ a x)
    (hφ : ∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ φ x) (p : ℝ) (hp : 0 < p) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    ∃ scale₀ > (0:ℝ), scale₀ ≤ 1 ∧ ∀ η > (0:ℝ), ∃ L ≥ (1:ℝ), ∀ f ≥ L, ∀ scale₁ : ℝ, |scale₁| ≤ scale₀ →
      let Z := Reference.primitiveCorrection f (fun x => scale₁*a x) φ (v 0) (v 1)
      let Q := P + Z
      ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Q ∧
      (∀ x, ‖Q x - P x‖ < η) ∧
      ∀ x w, ‖mvfderiv 𝓘(ℝ,E n) Q x w - mvfderiv 𝓘(ℝ,E n) P x w‖ ≤ p*‖w‖ := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle (E n) (TangentSpace 𝓘(ℝ,E n) : M → Type _) :=
    ⟨g.inner,g.contMDiff.continuous,fun _ _ _ => rfl⟩
  have hK : IsCompact (tsupport a) := HasCompactSupport.of_compactSpace a
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (f := a) (fun x hx => (ha x hx).continuousAt.continuousWithinAt)
  obtain ⟨C,hC,hφcost⟩ := Reference.exists_bound_mvfderiv_on_compact hK φ (fun x hx => (hφ x hx).of_le (by simp))
  let D := |A| * C+1
  have hD : 0 < D := by dsimp [D]; positivity
  let scale₀ := min 1 (p/D)
  have hscale : 0 < scale₀ := lt_min zero_lt_one (div_pos hp hD)
  have hscale1 : scale₀ ≤ 1 := min_le_left _ _
  have hscalecost : scale₀ * D ≤ p := (le_div_iff₀ hD).mp (min_le_right _ _)
  have reg (j : Fin 2) (x : M) (hx : x ∈ tsupport a) :=
    (hv j).contMDiffAt (hU.mem_nhds (hs hx))
  have orth (x : M) (hx : x ∈ tsupport a) := orthonormal_iff_ite.mp (hcols x (hs hx)).2
  have perp (j : Fin 2) (x : M) (hx : x ∈ tsupport a) (w : TangentSpace 𝓘(ℝ,E n) x) :
      inner ℝ (mvfderiv 𝓘(ℝ,E n) P x w) (v j x) = 0 :=
    (Submodule.mem_orthogonal _ _).mp ((hcols x (hs hx)).1 j) _ ⟨w,rfl⟩
  refine ⟨scale₀,hscale,hscale1,?_⟩
  intro η hη
  let ε := min η 1
  have hε : 0 < ε := lt_min hη zero_lt_one
  obtain ⟨_,hbound⟩ := Reference.eventually_primitiveCorrection_of_compact_support g P a φ (v 0) (v 1)
    hK hP ha hφ (reg 0) (reg 1) (fun x hx => by simpa using orth x hx 0 0)
    (fun x hx => by simpa using orth x hx 1 1) (fun x hx => by simpa using orth x hx 0 1)
    (perp 0) (perp 1) hε
  obtain ⟨L,hL⟩ := eventually_atTop.1 hbound
  refine ⟨max 1 L,le_max_left _ _,?_⟩
  intro f hf l hl Z Q
  let Z₁ := Reference.primitiveCorrection f a φ (v 0) (v 1)
  have hZ₁ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Z₁ :=
    Reference.contMDiff_primitiveCorrection_of_tsupport _ _ _ _ _ ha hφ (reg 0) (reg 1)
  have scale : Z = fun x => l • Z₁ x := primitiveCorrection_scaled_amplitude l f a φ _ _
  have hZ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Z := by
    rw [scale]
    exact (l • ContinuousLinearMap.id ℝ (E N)).contMDiff.comp hZ₁
  have whole := hL f ((le_max_right 1 L).trans hf)
  refine ⟨hP.add hZ,?_,?_⟩
  · intro x
    change ‖P x + Z x - P x‖ < η
    rw [add_sub_cancel_left,scale,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hl.trans hscale1)).trans_lt ((whole x).1.trans_le (min_le_left _ _))
  intro x w
  have hop : ‖mvfderiv 𝓘(ℝ,E n) Z₁ x‖ ≤ D := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm hD.le
    intro u hu
    have hlead : |a x * mvfderiv 𝓘(ℝ,E n) φ x u| ≤ |A| * C := by
      by_cases hx : x ∈ tsupport a
      · rw [abs_mul]
        exact mul_le_mul ((hA x hx).trans (le_abs_self _))
          (by simpa [hu,Real.norm_eq_abs] using hφcost x hx u) (abs_nonneg _) (abs_nonneg _)
      · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,abs_zero]
        exact mul_nonneg (abs_nonneg _) hC
    exact ((whole x).2.1 u hu.le).trans (add_le_add hlead (min_le_right _ _))
  have hc : |l| * D ≤ p := (mul_le_mul_of_nonneg_right hl hD.le).trans hscalecost
  change ‖mvfderiv 𝓘(ℝ,E n) (P+Z) x w - mvfderiv 𝓘(ℝ,E n) P x w‖ ≤ _
  rw [mvfderiv_add (hP.mdifferentiableAt (by simp)) (hZ.mdifferentiableAt (by simp)),
    add_apply,add_sub_cancel_left,scale,Reference.mvfderiv_const_scale Z₁ l hZ₁,
    smul_apply,norm_smul,Real.norm_eq_abs]
  calc
    _ ≤ |l| * (D*‖w‖) := mul_le_mul_of_nonneg_left
      (((mvfderiv 𝓘(ℝ,E n) Z₁ x).le_opNorm w).trans (mul_le_mul_of_nonneg_right hop (norm_nonneg w))) (abs_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

/-- Choose the original two-column cover, then its metric floor. For any
later supported amplitude and phase and a prescribed small derivative price,
these very same columns carry the genuine correction back into all the old
patches. The threshold frequency is common to the whole signed amplitude
window, including the zero correction. -/
theorem exists_h1_primitive_on_fixed_cover [CompactSpace M] (P : M → E N)
    (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ P)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) P x)) (hk : 2 ≤ N-n) :
    ∃ (s : Finset M) (U : s → Set M) (v : s → Fin 2 → M → E N),
      (∀ i, IsOpen (U i) ∧ i.val ∈ U i) ∧ (univ : Set M) ⊆ ⋃ i, U i ∧
      (∀ i c, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (v i c) (U i)) ∧
      (∀ i x, x ∈ U i → (∀ c, v i c x ∈ normalSpace (I := 𝓘(ℝ,E n)) P x) ∧ Orthonormal ℝ (fun c => v i c x)) ∧
      ∀ g : Reference.Draft.Metric n M,
        letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
        ∃ a₀ > (0:ℝ), ∀ (i : s) (a φ : M → ℝ), tsupport a ⊆ U i →
          (∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ a x) →
          (∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ φ x) →
          ∀ p : ℝ, 0 < p → p ≤ a₀/6 →
          ∃ scale₀ > (0:ℝ), scale₀ ≤ 1 ∧ ∀ η > (0:ℝ), ∃ L ≥ (1:ℝ), ∀ f ≥ L, ∀ l : ℝ, |l| ≤ scale₀ →
            let Q := P + Reference.primitiveCorrection f (fun x => l*a x) φ (v i 0) (v i 1)
            ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ Q ∧
            (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E N) Q x)) ∧
            (∀ x, ‖Q x - P x‖ < η) ∧
            (∀ x w, ‖mvfderiv 𝓘(ℝ,E n) Q x w - mvfderiv 𝓘(ℝ,E n) P x w‖ ≤ p*‖w‖) ∧
            (∀ j c, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E N) ∞ (moveNormalColumn (n := n) P Q (v j c)) (U j)) ∧
            ∀ j x, x ∈ U j →
              (∀ c, moveNormalColumn (n := n) P Q (v j c) x ∈ normalSpace (I := 𝓘(ℝ,E n)) Q x) ∧
              Orthonormal ℝ (fun c => moveNormalColumn (n := n) P Q (v j c) x) ∧
              ∀ c, ‖moveNormalColumn (n := n) P Q (v j c) x - v j c x‖ ≤ 7*p/a₀ := by
  obtain ⟨s,U,v,ho,cov,hv,hcols,work⟩ := exists_fixed_cover_normal_transport P hP hi hk
  refine ⟨s,U,v,ho,cov,hv,hcols,?_⟩
  intro g
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨a₀,hpos,move⟩ := work g
  refine ⟨a₀,hpos,?_⟩
  intro i a φ hs ha hφ p hp ht
  obtain ⟨l₀,hl₀,hl1,chooseFreq⟩ := exists_scaled_primitive_c1_window g P hP (U i) (ho i).1
    (v i) (hv i) (hcols i) a φ hs ha hφ p hp
  refine ⟨l₀,hl₀,hl1,?_⟩
  intro η hη
  obtain ⟨L,hL,estimate⟩ := chooseFreq η hη
  refine ⟨L,hL,?_⟩
  intro f hf l hl Q
  obtain ⟨hQ,hvalue,hdiff⟩ := estimate f hf l hl
  obtain ⟨hiQ,hvQ,hcolQ,_⟩ := move Q hQ p hp.le ht hdiff
  exact ⟨hQ,hiQ,hvalue,hdiff,hvQ,hcolQ⟩

/-- One height pays a common differential radius before the horizontal map is
chosen. A supported primitive in the full critical space retains half of
both chord margins and transports the original normal columns. -/
theorem exists_fixed_height_primitive_update [T2Space M] [CompactSpace M]
    (hn : 7 ≤ n) (g : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ,E n) x y).toReal
    ∃ (b : M → E (2*n+1)) (δ cb db a₀ : ℝ),
      0 < δ ∧ 0 < cb ∧ 0 < db ∧ 0 < a₀ ∧
      ∀ u : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ u →
        let F := initialCriticalGraph hn δ u b
        ∃ (s : Finset M) (U : s → Set M) (v : s → Fin 2 → M → E (criticalDim n)),
          (∀ i, IsOpen (U i) ∧ i.val ∈ U i) ∧ (univ : Set M) ⊆ ⋃ i, U i ∧
          (∀ i c, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ (v i c) (U i)) ∧
          (∀ i x, x ∈ U i → (∀ c, v i c x ∈ normalSpace (I := 𝓘(ℝ,E n)) F x) ∧
            Orthonormal ℝ (fun c ↦ v i c x)) ∧
          ∀ (i : s) (a φ : M → ℝ), tsupport a ⊆ U i →
          (∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ a x) →
          (∀ x ∈ tsupport a, ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ φ x) →
          ∀ p : ℝ, 0 < p → p ≤ a₀/6 → ∃ scale₀ > (0 : ℝ), scale₀ ≤ 1 ∧
          ∀ η > (0 : ℝ), ∃ L ≥ (1 : ℝ), ∀ f ≥ L, ∀ l : ℝ, |l| ≤ scale₀ →
            let G := F + Reference.primitiveCorrection f (fun x ↦ l*a x) φ (v i 0) (v i 1)
            ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ G ∧ IsClosedEmbedding G ∧
            (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) G x)) ∧
            Reference.Draft.heightMargins G d (cb/2) (db/2) ∧
            (∀ x, ‖G x - F x‖ < η) ∧
            (∀ x w, ‖mvfderiv 𝓘(ℝ,E n) G x w - mvfderiv 𝓘(ℝ,E n) F x w‖ ≤ p*‖w‖) ∧
            (∀ j c, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞
              (moveNormalColumn (n := n) F G (v j c)) (U j)) ∧
            ∀ j x, x ∈ U j →
              (∀ c, moveNormalColumn (n := n) F G (v j c) x ∈ normalSpace (I := 𝓘(ℝ,E n)) G x) ∧
              Orthonormal ℝ (fun c ↦ moveNormalColumn (n := n) F G (v j c) x) ∧
              ∀ c, ‖moveNormalColumn (n := n) F G (v j c) x - v j c x‖ ≤ 7*p/a₀ := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b,δ,_,cb,db,a₀,hδ,hcb,hdb,ha₀,_,_,graph⟩ := exists_fixed_height_normal_gap_radius hn g
  refine ⟨b,δ,cb,db,a₀,hδ,hcb,hdb,ha₀,?_⟩
  intro u hu F
  obtain ⟨hF,_,height,_,_,control⟩ := graph u hu
  have hiF := (control F 0 le_rfl (div_nonneg ha₀.le (by norm_num)) (fun x w ↦ by
    change ‖mvfderiv 𝓘(ℝ,E n) F x w - mvfderiv 𝓘(ℝ,E n) F x w‖ ≤ 0 * ‖w‖
    simp)).1
  have room : 2 ≤ criticalDim n - n := by
    have h := Nat.mul_le_mul_left n (show 4 ≤ n+1 by omega)
    unfold criticalDim
    omega
  obtain ⟨s,U,v,ho,cover,hv,cols⟩ := exists_finite_normal_columns F hF hiF room
  refine ⟨s,U,v,ho,cover,hv,cols,?_⟩
  intro i a φ hs ha hφ p hp hsmall
  let t := min p (cb/2)
  have ht : 0 < t := lt_min hp (half_pos hcb)
  obtain ⟨scale₀,hscale,hunit,chooseFreq⟩ := exists_scaled_primitive_c1_window g F hF
    (U i) (ho i).1 (v i) (hv i) (cols i) a φ hs ha hφ t ht
  refine ⟨scale₀,hscale,hunit,?_⟩
  intro η hη
  obtain ⟨L,hL,steps⟩ := chooseFreq (min η (db/4)) (lt_min hη (by positivity))
  refine ⟨L,hL,?_⟩
  intro f hf l hl G
  obtain ⟨hG,hval,hdiff⟩ := steps f hf l hl
  have diff (x : M) (w : TangentSpace 𝓘(ℝ,E n) x) :
      ‖mvfderiv 𝓘(ℝ,E n) G x w - mvfderiv 𝓘(ℝ,E n) F x w‖ ≤ p*‖w‖ :=
    (hdiff x w).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg w))
  obtain ⟨hiG,gap⟩ := control G p hp.le hsmall diff
  have half : 3*p/a₀ ≤ 1/2 := (div_le_iff₀ ha₀).mpr (by linarith)
  have moved (j : s) := moveNormalColumn_smooth_orthonormal F G (U j) hF hG hiF hiG
    (v j) (hv j) (cols j) (fun x _ ↦ (gap x).trans half)
  let C : ℝ≥0 := ⟨cb/2, (half_pos hcb).le⟩
  have hD (x : M) : ‖mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) (G-F) x‖ ≤ (C : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ C.property
    intro w
    rw [norm_tangentSpace_vectorSpace]
    change ‖mvfderiv 𝓘(ℝ,E n) (G-F) x w‖ ≤ (C : ℝ)*‖w‖
    rw [mvfderiv_sub (hG.mdifferentiableAt (by simp)) (hF.mdifferentiableAt (by simp)), sub_apply]
    exact (hdiff x w).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg w))
  have hm := Reference.heightMargins_add_of_mfderiv_bound g (b := F) (e := G-F)
    (cb := cb) (db := db) (η := db/4)
    ((hG.sub hF).of_le (by simp)) C (by change cb/2 < cb; linarith) (by linarith : 2*(db/4) < db)
    (fun x ↦ (hval x).le.trans (min_le_right _ _)) hD height
  have hrestore : (fun x ↦ F x + (G-F) x) = G := by
    funext x
    change F x + (G x - F x) = G x
    abel
  rw [hrestore, show cb - (C : ℝ) = cb/2 by change cb - cb/2 = cb/2; ring,
    show db - 2*(db/4) = db/2 by ring] at hm
  refine ⟨hG,hG.continuous.isClosedEmbedding (Reference.injective_of_heightMargins hm),
    hiG,hm,fun x ↦ (hval x).trans_le (min_le_left _ _),diff,fun j ↦ (moved j).1,?_⟩
  intro j x hx
  obtain ⟨mem,orth,bound⟩ := (moved j).2 x hx
  refine ⟨mem,orth,fun c ↦ (bound c).trans ?_⟩
  calc
    _ ≤ (7/3:ℝ)*(3*p/a₀) := mul_le_mul_of_nonneg_left (gap x) (by norm_num)
    _ = _ := by ring

#print axioms primitiveCorrection_scaled_amplitude
#print axioms scaled_primitive_position_exact
#print axioms exists_scaled_primitive_c1_window
#print axioms exists_h1_primitive_on_fixed_cover
#print axioms exists_fixed_height_primitive_update
end CriticalEmbedding.Installation
