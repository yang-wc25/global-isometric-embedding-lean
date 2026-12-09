import CriticalEmbedding.Installation.H1LocalNormalPair
import CriticalEmbedding.Installation.ReserveInitialGraph
import CriticalEmbedding.Reference.HeightExistence
import CriticalEmbedding.Reference.GraphSeed

/-! # Simultaneous supported horizontal corrections with a fixed critical height

All slots in one family use normal columns of the same input immersion. For
pairwise disjoint topological supports their finite sum agrees near every
point with a single update or the unmodified map. This permits independent
choices of the actual frequencies beyond one common finite threshold.
-/

noncomputable section
open Bundle Manifold Set Filter Topology GlobalEmbedding.Paper
open scoped ContDiff Topology

namespace CriticalEmbedding.Installation

variable {n k m : ℕ} {M : Type*} [TopologicalSpace M]

/-- The actual horizontal sum with an independent frequency in each slot. -/
def horizontalH1Batch (P : M → E m) (freq : Fin k → ℝ) (a φ : Fin k → M → ℝ)
    (e : Fin k → Fin 2 → M → E m) (x : M) : E m :=
  P x + ∑ j, Reference.primitiveCorrection (freq j) (a j) (φ j) (e j 0) (e j 1) x

/-- Determine the germ of the finite update, including close to the boundary
of a support. Every inactive correction vanishes on a neighborhood. -/
theorem horizontalH1Batch_germ (P : M → E m) (freq : Fin k → ℝ)
    (a φ : Fin k → M → ℝ) (e : Fin k → Fin 2 → M → E m)
    (hd : Pairwise fun i j => Disjoint (tsupport (a i)) (tsupport (a j))) (x : M) :
    ((∀ i, x ∉ tsupport (a i)) ∧ horizontalH1Batch P freq a φ e =ᶠ[𝓝 x] P) ∨
    ∃ i, x ∈ tsupport (a i) ∧ (∀ j, j ≠ i → x ∉ tsupport (a j)) ∧
      horizontalH1Batch P freq a φ e =ᶠ[𝓝 x]
        P + Reference.primitiveCorrection (freq i) (a i) (φ i) (e i 0) (e i 1) := by
  classical
  let Z := fun i => Reference.primitiveCorrection (freq i) (a i) (φ i) (e i 0) (e i 1)
  have hz (i) (hx : x ∉ tsupport (a i)) : ∀ᶠ y in 𝓝 x, Z i y = 0 :=
    Reference.primitiveCorrection_eventually_zero_of_notMem_tsupport _ _ _ _ _ hx
  by_cases hx : ∃ i, x ∈ tsupport (a i)
  · obtain ⟨i,hi⟩ := hx
    have ho (j) (hji : j ≠ i) := fun hj => Set.disjoint_left.mp (hd hji) hj hi
    refine Or.inr ⟨i,hi,ho,?_⟩
    have zero (j) : ∀ᶠ y in 𝓝 x, j ≠ i → Z j y = 0 := by
      by_cases h : j = i
      · exact .of_forall (fun _ hn => False.elim (hn h))
      · exact (hz j (ho j h)).mono (fun _ hZ _ => hZ)
    filter_upwards [eventually_all.2 zero] with y hy
    change P y + ∑ j, Z j y = P y + Z i y
    exact congrArg (P y + ·) (Finset.sum_eq_single i (fun j _ hji => hy j hji) (by simp))
  · have he (i) : x ∉ tsupport (a i) := fun hi => hx ⟨i,hi⟩
    refine Or.inl ⟨he,?_⟩
    filter_upwards [eventually_all.2 (fun i => hz i (he i))] with y hy
    change P y + ∑ j, Z j y = P y
    simp [hy]

variable [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The full intended square debit of the selected finite horizontal family. -/
def horizontalH1Squares (a φ : Fin k → M → ℝ) (x : M) (w : TangentSpace 𝓘(ℝ,E n) x) : ℝ :=
  ∑ j, (a j x * mvfderiv 𝓘(ℝ,E n) (φ j) x w)^2

omit [IsManifold 𝓘(ℝ,E n) ∞ M] in
private theorem gram_germ {u v : M → E m} {x : M} (h : u =ᶠ[𝓝 x] v) :
    inducedMetric (I := 𝓘(ℝ,E n)) u x = inducedMetric (I := 𝓘(ℝ,E n)) v x := by
  have hd : mvfderiv 𝓘(ℝ,E n) u x = mvfderiv 𝓘(ℝ,E n) v x := by
    apply ContinuousLinearMap.ext
    intro w
    exact congrArg (fun L : TangentSpace 𝓘(ℝ,E n) x →L[ℝ] TangentSpace 𝓘(ℝ,E m) (u x) =>
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (u x)) (L w)) h.mfderiv_eq
  ext w z
  change inner ℝ (mvfderiv 𝓘(ℝ,E n) u x w) (mvfderiv 𝓘(ℝ,E n) u x z) = _
  rw [hd]
  rfl

/-- One finite cover of one input immersion works for every later finite
disjoint family and independent frequencies above its common threshold.
The relative error has no slot-count factor. -/
theorem exists_simultaneous_horizontal_h1 [CompactSpace M] (hn : 3 ≤ n)
    (P : M → E (2*n-1)) (hP : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ P)
    (hi : ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) P x)) :
    ∃ (t : Finset M) (U : t → Set M) (e : t → Fin 2 → M → E (2*n-1)),
      (∀ i, IsOpen (U i) ∧ i.val ∈ U i) ∧ (univ : Set M) ⊆ ⋃ i, U i ∧
      ∀ g : Reference.Draft.Metric n M, ∃ β > (0:ℝ),
        (∀ x w, β * g.inner x w w ≤ inducedMetric (I := 𝓘(ℝ,E n)) P x w w) ∧
        ∀ (k : ℕ) (slot : Fin k → t) (a φ : Fin k → M → ℝ),
        (∀ j, tsupport (a j) ⊆ U (slot j)) →
        (∀ j x, x ∈ tsupport (a j) → ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (a j) x) →
        (∀ j x, x ∈ tsupport (a j) → ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (φ j) x) →
        (Pairwise fun i j => Disjoint (tsupport (a i)) (tsupport (a j))) →
        ∀ κ ε : ℝ, 0 < κ → 0 < ε →
        (∀ x w, κ * g.inner x w w ≤ g.inner x w w - inducedMetric (I := 𝓘(ℝ,E n)) P x w w -
          horizontalH1Squares a φ x w) →
        ∃ L ≥ (1:ℝ), ∀ freq : Fin k → ℝ, (∀ j, L ≤ freq j) →
          let Q := horizontalH1Batch P freq a φ (e ∘ slot)
          ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ Q ∧
          (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) Q x)) ∧
          ∀ x w, ‖Q x - P x‖ < ε ∧
            |inducedMetric (I := 𝓘(ℝ,E n)) Q x w w - inducedMetric (I := 𝓘(ℝ,E n)) P x w w -
              horizontalH1Squares a φ x w| ≤ ε * g.inner x w w ∧
            (β/2)*g.inner x w w ≤ inducedMetric (I := 𝓘(ℝ,E n)) Q x w w ∧
            (κ/2)*g.inner x w w ≤ g.inner x w w - inducedMetric (I := 𝓘(ℝ,E n)) Q x w w := by
  classical
  obtain ⟨t,U,e,ho,hcover,hw⟩ := exists_horizontal_h1_margin_patches hn P hP hi
  refine ⟨t,U,e,ho,hcover,?_⟩
  intro g
  obtain ⟨β,hβ,hstart,hw⟩ := hw g
  refine ⟨β,hβ,hstart,?_⟩
  intro k slot a φ hU ha hφ hd κ ε hκ hε hr
  have hrs (i : Fin k) (x : M) (w : TangentSpace 𝓘(ℝ,E n) x) :
      κ * g.inner x w w ≤ g.inner x w w - inducedMetric (I := 𝓘(ℝ,E n)) P x w w -
        (a i x * mvfderiv 𝓘(ℝ,E n) (φ i) x w)^2 := by
    have hle : (a i x * mvfderiv 𝓘(ℝ,E n) (φ i) x w)^2 ≤ horizontalH1Squares a φ x w :=
      Finset.single_le_sum (fun j _ => sq_nonneg (a j x * mvfderiv 𝓘(ℝ,E n) (φ j) x w)) (Finset.mem_univ i)
    linarith [hr x w]
  have he := eventually_all.2 (fun j => hw (slot j) (a j) (φ j) (HasCompactSupport.of_compactSpace _)
    (hU j) (ha j) (hφ j) κ ε hκ hε (hrs j))
  obtain ⟨L,hL⟩ := eventually_atTop.1 he
  refine ⟨max 1 L,le_max_left _ _,?_⟩
  intro freq hf Q
  let Z (i : Fin k) := Reference.primitiveCorrection (freq i) (a i) (φ i) (e (slot i) 0) (e (slot i) 1)
  have good (j) := hL (freq j) ((le_max_right 1 L).trans (hf j)) j
  have germs := horizontalH1Batch_germ P freq a φ (e ∘ slot) hd
  have hQs : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ Q := by
    intro x
    rcases germs x with ⟨_,h⟩ | ⟨i,_,_,h⟩
    · exact (hP x).congr_of_eventuallyEq h
    · exact ((good i).1 x).congr_of_eventuallyEq h
  refine ⟨hQs,?_,?_⟩
  · intro x
    rcases germs x with ⟨_,h⟩ | ⟨i,_,_,h⟩
    · exact h.mfderiv_eq (I := 𝓘(ℝ,E n)) (I' := 𝓘(ℝ,E (2*n-1))) ▸ hi x
    · exact h.mfderiv_eq (I := 𝓘(ℝ,E n)) (I' := 𝓘(ℝ,E (2*n-1))) ▸ (good i).2.1 x
  intro x w
  have hg : 0 ≤ g.inner x w w := by
    by_cases hw : w = 0
    · simp [hw]
    · exact (g.pos x w hw).le
  rcases germs x with ⟨hoff,h⟩ | ⟨i,_,hoff,h⟩
  · have hsq : horizontalH1Squares a φ x w = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [image_eq_zero_of_notMem_tsupport (hoff j)]
    change Q =ᶠ[𝓝 x] P at h
    rw [h.self_of_nhds,gram_germ h,hsq]
    simp only [sub_self,norm_zero,abs_zero]
    exact ⟨hε,mul_nonneg hε.le hg,by nlinarith [hstart x w,mul_nonneg hβ.le hg],
      by have h := hr x w; rw [hsq,sub_zero] at h; nlinarith [mul_nonneg hκ.le hg]⟩
  · have hsq : horizontalH1Squares a φ x w = (a i x * mvfderiv 𝓘(ℝ,E n) (φ i) x w)^2 := by
      apply Finset.sum_eq_single i _ (by simp)
      intro j _ hji
      simp [image_eq_zero_of_notMem_tsupport (hoff j hji)]
    change Q =ᶠ[𝓝 x] P + Z i at h
    rw [h.self_of_nhds,gram_germ h,hsq]
    simpa only [Pi.add_apply,add_sub_cancel_left] using (good i).2.2 x w

omit [IsManifold 𝓘(ℝ,E n) ∞ M] in
/-- Zero padding the actual height leaves its Gram unchanged on both slots. -/
theorem inducedMetric_padHeight {d q : ℕ} (hd : d ≤ q) (b : M → E d) (x : M)
    (hb : MDifferentiableAt 𝓘(ℝ,E n) 𝓘(ℝ,E d) b x)
    (v w : TangentSpace 𝓘(ℝ,E n) x) :
    inducedMetric (I := 𝓘(ℝ,E n)) (padHeight hd b) x v w =
      inducedMetric (I := 𝓘(ℝ,E n)) b x v w := by
  let qeq := Nat.add_sub_of_le hd
  let J : WithLp 2 (E d × E (q-d)) ≃ₗᵢ[ℝ] E q :=
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin d ⊕ Fin (q-d) => ℝ)).symm.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv.trans (finCongr qeq)))
  change inner ℝ (mvfderiv 𝓘(ℝ,E n) (padHeight hd b) x v)
    (mvfderiv 𝓘(ℝ,E n) (padHeight hd b) x w) = _
  unfold padHeight
  rw [Reference.mvfderiv_linear_postcomp _ hb]
  change inner ℝ (J (WithLp.toLp 2 (mvfderiv 𝓘(ℝ,E n) b x v,0)))
    (J (WithLp.toLp 2 (mvfderiv 𝓘(ℝ,E n) b x w,0))) = _
  rw [J.inner_map_map]
  change inner ℝ _ _ + inner ℝ (0 : E (q-d)) 0 = _
  rw [inner_zero_left,add_zero]
  rfl

/-- The fixed scaled height gives every smooth horizontal update the same
positive lower Gram bound in the critical target, including updates with
singular horizontal differential. The constants are chosen before the update. -/
theorem exists_fixed_height_with_uniform_gram_lower [T2Space M] [CompactSpace M]
    (hn : 7 ≤ n) (g : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ,E n) x y).toReal
    ∃ (b : M → E (2*n+1)) (δ : ℝ) (g' : Reference.Draft.Metric n M) (cb db c : ℝ),
      0 < δ ∧ 0 < cb ∧ 0 < db ∧ 0 < c ∧
      (∀ x v w, g'.inner x v w = g.inner x v w - δ^2 * inducedMetric (I := 𝓘(ℝ,E n)) b x v w) ∧
      (∀ x v, (1/2:ℝ) * g.inner x v v ≤ g'.inner x v v) ∧
      ∀ Q : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ Q →
        let F := initialCriticalGraph hn δ Q b
        ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧ IsClosedEmbedding F ∧
        Reference.Draft.heightMargins F d cb db ∧
        (∀ x v w, originalResidual g F x v w =
          g'.inner x v w - inducedMetric (I := 𝓘(ℝ,E n)) Q x v w) ∧
        (∀ x v, c * g.inner x v v ≤ inducedMetric (I := 𝓘(ℝ,E n)) F x v v) ∧
        ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b,hb,hib,hdb⟩ := Reference.heightExists_of_compact (n := n) (M := M)
  obtain ⟨δ,hδ,g',cb,db,hcb,hdb',hbase,hlo,_,hheight⟩ :=
    exists_initial_height_reserve hn g b hb hib.injective hdb
  obtain ⟨γ,hγ,hgram⟩ := Reference.exists_uniform_immersion_gram_lower g b hb hdb
  have hc : 0 < δ^2 * γ := mul_pos (sq_pos_of_pos hδ) hγ
  refine ⟨b,δ,g',cb,db,δ^2 * γ,hδ,hcb,hdb',hc,hbase,hlo,?_⟩
  intro Q hQ F
  let q := (n-2)*(n-1)/2
  have hs : (2*n-1) + q = criticalDim n := (Reference.Phase1Check.reference_inventory n hn).1
  have hd : 2*n+1 ≤ q := (Reference.Phase1Check.reference_inventory n hn).2.2.1
  let b' := padHeight hd b
  have hbp : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E q) ∞ b' := (ContinuousLinearMap.contMDiff _).comp hb
  have hF : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F := initialHeightGraph_contMDiff hs δ hQ hbp
  have hinj : Function.Injective F := by
    intro x y hxy
    apply hib.injective
    have h := initialCriticalGraph_height_lower hn hδ.le Q b x y
    change δ * ‖b x - b y‖ ≤ ‖F x - F y‖ at h
    rw [hxy,sub_self,norm_zero] at h
    by_contra hnxy
    exact (not_lt_of_ge h) (mul_pos hδ (norm_pos_iff.mpr (sub_ne_zero.mpr hnxy)))
  have hres (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x) :
      originalResidual g F x v w =
        g'.inner x v w - inducedMetric (I := 𝓘(ℝ,E n)) Q x v w := by
    apply initialHeightGraph_originalResidual hs δ g g' (b := b')
    · intro y z z'
      exact (hbase y z z').trans (by rw [inducedMetric_padHeight hd b y (hb.mdifferentiableAt (by simp))])
    · exact hQ.mdifferentiableAt (by simp)
    · exact hbp.mdifferentiableAt (by simp)
  have lower (x : M) (v : TangentSpace 𝓘(ℝ,E n) x) :
      (δ^2 * γ) * g.inner x v v ≤ inducedMetric (I := 𝓘(ℝ,E n)) F x v v := by
    have h := hres x v v
    change g.inner x v v - inducedMetric (I := 𝓘(ℝ,E n)) F x v v = _ at h
    rw [hbase x v v] at h
    have hQnonneg : 0 ≤ inducedMetric (I := 𝓘(ℝ,E n)) Q x v v := by
      change 0 ≤ inner ℝ (mvfderiv 𝓘(ℝ,E n) Q x v) (mvfderiv 𝓘(ℝ,E n) Q x v)
      exact real_inner_self_nonneg
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hgram x v) (sq_nonneg δ)).trans (by linarith)
  refine ⟨hF, hF.continuous.isClosedEmbedding hinj, hheight Q, hres, lower, ?_⟩
  intro x
  apply (injective_iff_map_eq_zero _).mpr
  intro v hz
  by_contra hv
  have hzero : inducedMetric (I := 𝓘(ℝ,E n)) F x v v = 0 := by
    simp [inducedMetric_apply, hz]
  have hle := lower x v
  rw [hzero] at hle
  exact (not_le_of_gt (mul_pos hc (g.pos x v hv))) hle

/-- Starting with just the prescribed metric, the actual height embedding,
scale and separation constants precede every later smooth horizontal update.
The remaining full critical Gram equals the true reduced horizontal residual.
In particular a horizontal family's total correction can be inserted here at
any of its admissible frequencies without choosing the height again. -/
theorem exists_fixed_height_for_horizontal_updates [T2Space M] [CompactSpace M]
    (hn : 7 ≤ n) (g : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ,E n) x y).toReal
    ∃ (b : M → E (2*n+1)) (δ : ℝ) (g' : Reference.Draft.Metric n M) (cb db : ℝ),
      0 < δ ∧ 0 < cb ∧ 0 < db ∧
      (∀ x v w, g'.inner x v w = g.inner x v w - δ^2 * inducedMetric (I := 𝓘(ℝ,E n)) b x v w) ∧
      (∀ x v, (1/2:ℝ) * g.inner x v v ≤ g'.inner x v v) ∧
      ∀ Q : M → E (2*n-1), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ Q →
        let F := initialCriticalGraph hn δ Q b
        ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧ IsClosedEmbedding F ∧
        Reference.Draft.heightMargins F d cb db ∧
        (∀ x v w, originalResidual g F x v w =
          g'.inner x v w - inducedMetric (I := 𝓘(ℝ,E n)) Q x v w) ∧
        ((∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) Q x)) →
          ∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b,δ,g',cb,db,_,hδ,hcb,hdb,_,hbase,hlo,hgraph⟩ :=
    exists_fixed_height_with_uniform_gram_lower hn g
  refine ⟨b,δ,g',cb,db,hδ,hcb,hdb,hbase,hlo,?_⟩
  intro Q hQ
  obtain ⟨hs,he,hm,hr,_,hi⟩ := hgraph Q hQ
  exact ⟨hs,he,hm,hr,fun _ ↦ hi⟩

#print axioms horizontalH1Batch_germ
#print axioms exists_simultaneous_horizontal_h1
#print axioms inducedMetric_padHeight
#print axioms exists_fixed_height_with_uniform_gram_lower
#print axioms exists_fixed_height_for_horizontal_updates
end CriticalEmbedding.Installation
