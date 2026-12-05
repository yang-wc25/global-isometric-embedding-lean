import CriticalEmbedding.Installation.H1SignedGramWindow

/-! # Simultaneous signed corrections on disjoint old supports

All the signed amplitudes and frequencies are chosen in common windows for
a fixed finite family. The old normal patches are kept throughout. At a
physical point only one supported correction has a nonzero germ, so the
mixed error depends on the maximum amplitude price, not the number of slots.
-/

noncomputable section
open Bundle Manifold Set Filter Topology GlobalEmbedding.Paper
open scoped ContDiff Topology InnerProductSpace

namespace CriticalEmbedding.Installation
variable {n k N : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]

/-- The mixed slow form of this actual simultaneous family of signed
primitive squares. -/
def signedBatchSquareForm (l : Fin k → ℝ) (a φ : Fin k → M → ℝ) (x : M)
    (v w : TangentSpace 𝓘(ℝ,E n) x) : ℝ :=
  ∑ j, (l j*a j x)^2 * mvfderiv 𝓘(ℝ,E n) (φ j) x v * mvfderiv 𝓘(ℝ,E n) (φ j) x w

private theorem finite_positive_window (l : Fin k → ℝ) (hl : ∀ j, 0 < l j) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ j, r ≤ l j := by
  classical
  let S := insert 1 (Finset.univ.image l)
  have hn : S.Nonempty := Finset.insert_nonempty _ _
  have hpos (x : ℝ) (hx : x ∈ S) : 0 < x := by
    rcases Finset.mem_insert.mp hx with h | h
    · simp [h]
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
      exact hl j
  refine ⟨S.min' hn,hpos _ (Finset.min'_mem S hn),Finset.min'_le _ _ (Finset.mem_insert_self _ _),?_⟩
  exact fun j => Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))

omit [IsManifold 𝓘(ℝ,E n) ∞ M] in
/-- The ordinary vector-valued physical differential depends only on the
germ, including at the boundary of an active amplitude support. -/
theorem horizontal_derivative_of_germ {P Q : M → E N} {x : M} (h : Q =ᶠ[𝓝 x] P) :
    mvfderiv 𝓘(ℝ,E n) Q x = mvfderiv 𝓘(ℝ,E n) P x := by
  apply ContinuousLinearMap.ext
  intro w
  exact congrArg (fun L : TangentSpace 𝓘(ℝ,E n) x →L[ℝ] TangentSpace 𝓘(ℝ,E N) (Q x) =>
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (Q x)) (L w)) h.mfderiv_eq

/-- The independent original metric supplies a single height, scale and
separation margins. A later fixed immersion supplies a finite normal cover
that is unchanged throughout every disjoint signed batch. The family and
derivative price fix its amplitude ceiling, then the position and Gram
accuracy fix its frequency threshold. Every combination in these windows
has the asserted bounds on the same actual critical graph. -/
theorem exists_signed_batch_critical_graph [T2Space M] [CompactSpace M]
    (hn : 7 ≤ n) (g : Reference.Draft.Metric n M) :
    letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
    let d := fun x y : M => (riemannianEDist 𝓘(ℝ,E n) x y).toReal
    ∃ (b : M → E (2*n+1)) (δ : ℝ) (g' : Reference.Draft.Metric n M) (cb db : ℝ),
    0 < δ ∧ 0 < cb ∧ 0 < db ∧
    (∀ x v w, g'.inner x v w = g.inner x v w - δ^2 * inducedMetric (I := 𝓘(ℝ,E n)) b x v w) ∧
    ∀ (P : M → E (2*n-1)), ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ P →
      (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) P x)) →
      letI : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g'.toRiemannianMetric⟩
      ∃ (s : Finset M) (U : s → Set M) (e : s → Fin 2 → M → E (2*n-1)) (a₀ : ℝ),
        0 < a₀ ∧ (∀ i, IsOpen (U i) ∧ i.val ∈ U i) ∧ (univ : Set M) ⊆ ⋃ i, U i ∧
        ∀ (k : ℕ) (slot : Fin k → s) (a φ : Fin k → M → ℝ),
          (∀ j, tsupport (a j) ⊆ U (slot j)) →
          (∀ j x, x ∈ tsupport (a j) → ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (a j) x) →
          (∀ j x, x ∈ tsupport (a j) → ContMDiffAt 𝓘(ℝ,E n) 𝓘(ℝ,ℝ) ∞ (φ j) x) →
          (Pairwise fun i j => Disjoint (tsupport (a i)) (tsupport (a j))) →
          ∀ p : ℝ, 0 < p → p ≤ a₀/6 → ∃ r₀ > (0:ℝ), r₀ ≤ 1 ∧
          ∀ η > (0:ℝ), ∃ L ≥ (1:ℝ), ∀ f : Fin k → ℝ, (∀ j, L ≤ f j) →
          ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ r₀ → ∀ l : Fin k → ℝ, (∀ j, |l j| ≤ ρ) →
            let Q := horizontalH1Batch P f (fun j x => l j*a j x) φ (e ∘ slot)
            let F := initialCriticalGraph hn δ Q b
            ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) ∞ F ∧ IsClosedEmbedding F ∧
            (∀ x, Function.Injective (mfderiv 𝓘(ℝ,E n) 𝓘(ℝ,E (criticalDim n)) F x)) ∧
            Reference.Draft.heightMargins F d cb db ∧
            (∀ x, ‖Q x-P x‖ < η) ∧
            (∀ x w, ‖mvfderiv 𝓘(ℝ,E n) Q x w - mvfderiv 𝓘(ℝ,E n) P x w‖ ≤ p*‖w‖) ∧
            (∀ i j, ContMDiffOn 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ (moveNormalColumn (n := n) P Q (e i j)) (U i)) ∧
            (∀ i x, x ∈ U i →
              (∀ j, moveNormalColumn (n := n) P Q (e i j) x ∈ normalSpace (I := 𝓘(ℝ,E n)) Q x) ∧
              Orthonormal ℝ (fun j => moveNormalColumn (n := n) P Q (e i j) x) ∧
              ∀ j, ‖moveNormalColumn (n := n) P Q (e i j) x - e i j x‖ ≤ 7*p/a₀) ∧
            ∀ x (v w : TangentSpace 𝓘(ℝ,E n) x),
              |originalResidual g F x v w - (g'.inner x v w - inducedMetric (I := 𝓘(ℝ,E n)) P x v w -
                signedBatchSquareForm l a φ x v w)| ≤ ρ*η*‖v‖*‖w‖ := by
  classical
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro d
  obtain ⟨b,δ,g',cb,db,hδ,hcb,hdb,hbase,_,height⟩ := exists_fixed_height_for_horizontal_updates hn g
  refine ⟨b,δ,g',cb,db,hδ,hcb,hdb,hbase,?_⟩
  intro P hP hi
  let : RiemannianBundle (TangentSpace 𝓘(ℝ,E n) : M → Type _) := ⟨g'.toRiemannianMetric⟩
  obtain ⟨s,U,e,ho,cov,he,hnorm,control⟩ := exists_fixed_cover_normal_transport P hP hi (by omega : 2 ≤ (2*n-1)-n)
  obtain ⟨a₀,ha₀,move⟩ := control g'
  refine ⟨s,U,e,a₀,ha₀,ho,cov,?_⟩
  intro k slot a φ hs ha hφ hd p hp ht
  have windows (j : Fin k) := exists_scaled_primitive_c1_window g' P hP (U (slot j)) (ho (slot j)).1
    (e (slot j)) (he (slot j)) (hnorm (slot j)) (a j) (φ j) (hs j) (ha j) (hφ j) p hp
  choose r hr _hcap chooseFreq using windows
  obtain ⟨r₀,hr₀,hr1,common⟩ := finite_positive_window r hr
  refine ⟨r₀,hr₀,hr1,?_⟩
  intro η hη
  choose L₁ _hL₁ c1 using fun j => chooseFreq j η hη
  choose L₂ _hL₂ grams using fun j => exists_common_signed_primitive_gram g' P hP
    (U (slot j)) (ho (slot j)).1 (e (slot j)) (he (slot j)) (hnorm (slot j))
    (a j) (φ j) (hs j) (ha j) (hφ j) η hη
  obtain ⟨L,hL⟩ := eventually_atTop.1 (eventually_all.2 (fun j : Fin k => eventually_ge_atTop (max (L₁ j) (L₂ j))))
  refine ⟨max 1 L,le_max_left _ _,?_⟩
  intro f hf ρ hρ hρ₀ l hl Q F
  let A (j : Fin k) (y : M) := l j*a j y
  let V (j : Fin k) := P + Reference.primitiveCorrection (f j) (A j) (φ j) (e (slot j) 0) (e (slot j) 1)
  have hfreq (j : Fin k) := hL (f j) ((le_max_right _ _).trans (hf j)) j
  have good (j : Fin k) := c1 j (f j) ((le_max_left _ _).trans (hfreq j)) (l j) ((hl j).trans (hρ₀.trans (common j)))
  have gm (j : Fin k) := grams j (f j) ((le_max_right _ _).trans (hfreq j)) (l j) ((hl j).trans (hρ₀.trans hr1))
  have sub (j : Fin k) : tsupport (A j) ⊆ tsupport (a j) := tsupport_mul_subset_right
  have sep : Pairwise fun i j => Disjoint (tsupport (A i)) (tsupport (A j)) := fun i j hij =>
    (hd hij).mono (sub i) (sub j)
  have germs := horizontalH1Batch_germ P f A φ (e ∘ slot) sep
  have hQ : ContMDiff 𝓘(ℝ,E n) 𝓘(ℝ,E (2*n-1)) ∞ Q := by
    intro x
    rcases germs x with ⟨_,h⟩ | ⟨i,_,_,h⟩
    · exact (hP x).congr_of_eventuallyEq h
    · exact ((good i).1 x).congr_of_eventuallyEq h
  let G (T : M → E (2*n-1)) (x : M) (v w : TangentSpace 𝓘(ℝ,E n) x) := inducedMetric (I := 𝓘(ℝ,E n)) T x v w
  have localEst (x : M) :
      ‖Q x - P x‖ < η ∧
      (∀ w, ‖mvfderiv 𝓘(ℝ,E n) Q x w - mvfderiv 𝓘(ℝ,E n) P x w‖ ≤ p*‖w‖) ∧
      ∀ v w : TangentSpace 𝓘(ℝ,E n) x, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
        |G Q x v w - G P x v w - signedBatchSquareForm l a φ x v w| ≤ ρ*η := by
    have eqG {T : M → E (2*n-1)} (h : Q =ᶠ[𝓝 x] T) (u z : TangentSpace 𝓘(ℝ,E n) x) :
        G Q x u z = G T x u z := by
      change inner ℝ (mvfderiv 𝓘(ℝ,E n) Q x u) (mvfderiv 𝓘(ℝ,E n) Q x z) = _
      rw [horizontal_derivative_of_germ h]
      rfl
    rcases germs x with ⟨hoff,h⟩ | ⟨i,_,hoff,h⟩
    · change Q =ᶠ[𝓝 x] P at h
      refine ⟨by simpa [h.self_of_nhds] using hη,?_,?_⟩
      · intro w
        rw [horizontal_derivative_of_germ h,sub_self,norm_zero]
        exact mul_nonneg hp.le (norm_nonneg _)
      · intro v w _ _
        have hsq : signedBatchSquareForm l a φ x v w = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          have hz : l j*a j x = 0 := image_eq_zero_of_notMem_tsupport (f := A j) (hoff j)
          simp [hz]
        rw [eqG h,sub_self,hsq,sub_zero,abs_zero]
        exact mul_nonneg hρ hη.le
    · change Q =ᶠ[𝓝 x] V i at h
      refine ⟨h.self_of_nhds.symm ▸ (good i).2.1 x,?_,?_⟩
      · intro w
        rw [horizontal_derivative_of_germ h]
        exact (good i).2.2 x w
      · intro v w hv hw
        have hsq : signedBatchSquareForm l a φ x v w =
            (l i*a i x)^2 * mvfderiv 𝓘(ℝ,E n) (φ i) x v * mvfderiv 𝓘(ℝ,E n) (φ i) x w := by
          apply Finset.sum_eq_single i _ (by simp)
          intro j _ hji
          have hz : l j*a j x = 0 := image_eq_zero_of_notMem_tsupport (f := A j) (hoff j hji)
          simp [hz]
        rw [eqG h,hsq]
        exact (gm i x v w hv hw).trans (mul_le_mul_of_nonneg_right (hl i) hη.le)
  obtain ⟨hiQ,hcols,hnew,_⟩ := move Q hQ p hp.le ht (fun x => (localEst x).2.1)
  obtain ⟨hF,emb,marg,res,hiF⟩ := height Q hQ
  refine ⟨hF,emb,hiF hiQ,marg,fun x => (localEst x).1,fun x => (localEst x).2.1,hcols,hnew,?_⟩
  intro x v w
  let D (u z : TangentSpace 𝓘(ℝ,E n) x) := originalResidual g F x u z -
    (g'.inner x u z - G P x u z - signedBatchSquareForm l a φ x u z)
  apply bilinear_error_bound_from_units D _ (ρ*η) _ v w
  · intro c d u z
    dsimp only [D,G]
    rw [res,res]
    have hsq : signedBatchSquareForm l a φ x (c • u) (d • z) = c*d*signedBatchSquareForm l a φ x u z := by
      unfold signedBatchSquareForm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp
      ring
    rw [hsq]
    simp
    ring
  intro v w hv hw
  dsimp only [D]
  rw [res]
  have h := (localEst x).2.2 v w hv hw
  change |g'.inner x v w - G Q x v w - (g'.inner x v w - G P x v w - signedBatchSquareForm l a φ x v w)| ≤ _
  rw [show g'.inner x v w - G Q x v w - (g'.inner x v w - G P x v w - signedBatchSquareForm l a φ x v w) =
      -(G Q x v w - G P x v w - signedBatchSquareForm l a φ x v w) by ring,abs_neg]
  exact h

#print axioms horizontal_derivative_of_germ
#print axioms exists_signed_batch_critical_graph
end CriticalEmbedding.Installation
