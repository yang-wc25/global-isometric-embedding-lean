import CriticalEmbedding.Feedback.RegisteredHaarPrice

/-! A layout label, not merely its source dimension, specifies the
sheet law. Two different sheets of equal arity need not have the same
Haar body. The code is fixed on the entire finite pre-selection. -/
noncomputable section
open Set Function MeasureTheory Manifold GlobalEmbedding.Paper
open scoped BigOperators Topology Classical ContDiff ENNReal NNReal
namespace CriticalEmbedding.Endpoint.PhysicalAngles
set_option backward.isDefEq.respectTransparency false

variable {I : Type*} [Fintype I] [Nonempty I]
    {V : I → Type} [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    [∀ j, FiniteDimensional ℝ (V j)] [∀ j, MeasurableSpace (V j)] [∀ j, BorelSpace (V j)]
    (μ : ∀ j, Measure (V j)) [∀ j, (μ j).IsAddHaarMeasure] (K : ∀ j, Set (V j))

private theorem registered_same_label (i j : I) (eqn : i = j) :
    ∃ (L : V i ≃ₗᵢ[ℝ] V j) (key : K i → K j),
      (∀ v : K i, (key v).val = L v.val) ∧
      MeasurePreserving key (compactMaterialHaar (K i) (μ i)) (compactMaterialHaar (K j) (μ j)) := by
  subst j
  exact ⟨LinearIsometryEquiv.refl ℝ _,id,fun _ => rfl,measurable_id,Measure.map_id⟩

theorem registered_layout_address (compact : ∀ j, IsCompact (K j))
    (inside : ∀ j, (0:V j) ∈ interior (K j)) :
    ∃ (encode : I → ℕ) (decode : ℕ → I) (volumeFee : ℝ),
      (∀ i, encode i < Fintype.card I) ∧ LeftInverse decode encode ∧
      (∀ n < Fintype.card I, encode (decode n) = n) ∧
      0 < volumeFee ∧
      ∀ s : ℕ, ∀ labels : Fin s → I,
        let arity := fun i => encode (labels i)
        let slot := fun i => decode (arity i)
        let bodies := fun i => K (slot i)
        let laws := fun i => μ (slot i)
        let body := univ.pi bodies
        let base := compactMaterialHaar body (Measure.pi laws)
        (∀ i, arity i ≤ Fintype.card I) ∧
        ∀ i,
             let law := base.withDensity
                   (fun _ => (productDensity (fun j => μ (decode j))
                     (fun j => K (decode j)) arity i : ℝ≥0∞))
             0 < law.real univ ∧ law.real univ ≤ volumeFee ∧
             MeasurePreserving (sheetRead bodies i) law (compactMaterialHaar (bodies i) (laws i)) ∧
             ∃ (L : V (slot i) ≃ₗᵢ[ℝ] V (labels i))
               (transport : bodies i → K (labels i))
               (read : ((a : Fin s) → V (slot a)) →L[ℝ] V (labels i))
               (key : body → K (labels i)),
               MeasurePreserving transport (compactMaterialHaar (bodies i) (laws i))
                 (compactMaterialHaar (K (labels i)) (μ (labels i))) ∧
               (∀ u : bodies i, (transport u).val = L u.val) ∧
               key = transport ∘ sheetRead bodies i ∧
               ‖read‖ ≤ 1 ∧ (∀ θ : body, (key θ).val = read θ.val) ∧
               MeasurePreserving key law (compactMaterialHaar (K (labels i)) (μ (labels i))) := by
  let e := Fintype.equivFin I
  let encode := fun i => (e i).val
  let decode := fun j : ℕ => if h : j < Fintype.card I then e.symm ⟨j,h⟩ else Classical.choice ‹Nonempty I›
  have live : ∀ i, encode i < Fintype.card I := fun i => (e i).isLt
  have recover : LeftInverse decode encode := by
    intro i
    dsimp only [decode]
    rw [dif_pos (live i)]
    exact e.symm_apply_apply i
  have select : ∀ n < Fintype.card I, encode (decode n) = n := by
    intro n hn
    dsimp only [encode,decode]
    rw [dif_pos hn,e.apply_symm_apply]
  obtain ⟨B,hB,paid⟩ := registered_haar_price
    (V:=fun j => V (decode j)) (fun j => μ (decode j)) (fun j => K (decode j))
    (fun j => compact (decode j)) (fun j => inside (decode j)) (Fintype.card I)
  refine ⟨encode,decode,B,live,recover,select,hB,?_⟩
  intro s labels arity slot bodies laws body base
  have cap : ∀ i, arity i ≤ Fintype.card I := fun i => (live _).le
  refine ⟨cap,?_⟩
  intro i law
  obtain ⟨pass,pos,price⟩ := paid s arity cap i
  obtain ⟨L,key,equal,exactLaw⟩ := registered_same_label μ K (slot i) (labels i) (recover _)
  let proj : ((a : Fin s) → V (slot a)) →L[ℝ] V (slot i) := ContinuousLinearMap.proj i
  let A := L.toContinuousLinearEquiv.toContinuousLinearMap.comp proj
  refine ⟨pos,price,pass,L,key,A,key ∘ sheetRead bodies i,exactLaw,equal,rfl,?_,fun θ => equal (sheetRead bodies i θ),
    exactLaw.comp pass⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖L (u i)‖ ≤ (1:ℝ)*‖u‖
  rw [LinearIsometryEquiv.norm_map,one_mul]
  exact norm_le_pi_norm u i

#print axioms registered_layout_address
end CriticalEmbedding.Endpoint.PhysicalAngles
