import CriticalEmbedding.Feedback.RegisteredRadialReader

/-! Charge the number of selected *real* sheets to the original compact
stress set.  A moving kernel can change which sheets are active, but it
cannot change this cardinal payment.  Positive scaling is used throughout:
negating a direction is not a substitute for testing its opposite. -/
noncomputable section
open Set Function Metric
open scoped Classical
namespace CriticalEmbedding.Endpoint.PhysicalAngles

private theorem registered_stress_unit {S Y : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : S ≃ₗ[ℝ] Y) (form : Y →L[ℝ] StrongDual ℝ Y)
    (positive : ∀ w : Y, w ≠ 0 → 0 < form w w)
    {v : S} (nv : v ≠ 0) :
    ∃ a > (0:ℝ), form (b (a • v)) (b (a • v)) = 1 := by
  have pv := positive (b v) (fun h => nv (b.injective (h.trans (map_zero _).symm)))
  let E := form (b v) (b v)
  have live : 0 < Real.sqrt E := Real.sqrt_pos.mpr pv
  refine ⟨(Real.sqrt E)⁻¹,inv_pos.mpr live,?_⟩
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  change (Real.sqrt E)⁻¹ * ((Real.sqrt E)⁻¹ * E) = 1
  rw [←mul_assoc,←sq,inv_pow,Real.sq_sqrt pv.le,inv_mul_cancel₀ pv.ne']

/-- In application b is the inverse original chart-tensor isomorphism,
form is the original metric on stresses, and W is the actual failed
row kernel.  The net is chosen before any of these moving data. -/
theorem registered_stress_net {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (B : Set S) (compact : IsCompact B) (r : ℝ) (hr : 0 < r) :
    ∃ count : ℕ, ∃ U > (0:ℝ), ∀ {Y Label : Type*}
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (b : S ≃ₗ[ℝ] Y) (form : Y →L[ℝ] StrongDual ℝ Y),
      (∀ w : Y, w ≠ 0 → 0 < form w w) →
      ∀ (W : Submodule ℝ S), (∃ v ∈ W, v ≠ (0:S)) →
      ∀ (old : Label → S) (accepted : Label → Prop)
        (H : Label → StrongDual ℝ S) (physical : ℝ),
      (∀ v ∈ W, form (b v) (b v) = 1 →
        ∃ i, accepted i ∧ old i ∈ B ∧ ‖v-old i‖ ≤ r/4) →
      (∀ i, accepted i → ∀ v ∈ W, form (b v) (b v) = 1 →
        ‖v-old i‖ ≤ r → physical ≤ H i v) →
      ∃ s : ℕ, 0 < s ∧ s ≤ count ∧ ∃ address : Fin s → Label,
        Injective address ∧ (∀ i, accepted (address i) ∧ old (address i) ∈ B) ∧
        ∀ v ∈ W, v ≠ (0:S) → ∃ a > (0:ℝ),
          form (b (a • v)) (b (a • v)) = 1 ∧ ‖a • v‖ ≤ U ∧
          ∃ i, ‖a • v-old (address i)‖ < 3*r/4 ∧ physical ≤ H (address i) (a • v) := by
  have room : 0 < r/4 := by positivity
  let zone := fun z : S => ball z (r/4)
  have full : B ⊆ ⋃ z, zone z :=
    fun v _ => mem_iUnion.mpr ⟨v,mem_ball_self room⟩
  obtain ⟨centers,cover⟩ := compact.elim_finite_subcover zone (fun _ => isOpen_ball) full
  obtain ⟨A,hA⟩ := compact.exists_bound_of_continuousOn (f:=id) continuousOn_id
  refine ⟨centers.card, max 1 A + r/4,add_pos (zero_lt_one.trans_le (le_max_left _ _)) room,?_⟩
  intro Y Label _ _ b form positive W has old accepted H physical choose paid
  let ready := {i : Label // accepted i ∧ old i ∈ B}
  have assign (i : ready) : ∃ z : centers, dist (old i.val) z.val < r/4 := by
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (cover i.property.2)
    exact ⟨⟨z,hz⟩,h⟩
  let owner : ready → centers := fun i => Classical.choose (assign i)
  have nearOwner (i : ready) : dist (old i.val) (owner i).val < r/4 :=
    Classical.choose_spec (assign i)
  let occupied := Set.range owner
  letI : Fintype occupied := Fintype.ofFinite _
  obtain ⟨v₀,member,nonzero⟩ := has
  obtain ⟨a₀,_,unit₀⟩ := registered_stress_unit b form positive nonzero
  obtain ⟨i₀,h₀,old₀,_⟩ := choose (a₀ • v₀) (W.smul_mem a₀ member) unit₀
  let slot₀ : ready := ⟨i₀,h₀,old₀⟩
  letI : Nonempty occupied := ⟨⟨owner slot₀,slot₀,rfl⟩⟩
  let pick : occupied → ready := fun z => Classical.choose z.property
  have exactSlot (z : occupied) : owner (pick z) = z.val :=
    Classical.choose_spec z.property
  have unique : Injective pick := by
    intro x y eqn
    apply Subtype.ext
    exact (exactSlot x).symm.trans ((congrArg owner eqn).trans (exactSlot y))
  let idx := (Fintype.equivFin occupied).symm
  have card : Fintype.card occupied ≤ centers.card := by
    simpa only [Fintype.card_coe] using
      Fintype.card_le_of_injective (Subtype.val : occupied → centers) Subtype.val_injective
  refine ⟨Fintype.card occupied,Fintype.card_pos,card,fun i => (pick (idx i)).val,
    fun _ _ e => idx.injective (unique (Subtype.ext e)),fun i => (pick (idx i)).property,?_⟩
  intro v hv nv
  obtain ⟨a,ha,unit⟩ := registered_stress_unit b form positive nv
  have mem := W.smul_mem a hv
  obtain ⟨i,hi,inside,close⟩ := choose _ mem unit
  let j : ready := ⟨i,hi,inside⟩
  have bounded : ‖a • v‖ ≤ max 1 A + r/4 := by
    have small : ‖old i‖ ≤ A := hA (old i) inside
    exact (norm_le_norm_sub_add (a • v) (old i)).trans
      ((add_le_add close (small.trans (le_max_right _ _))).trans_eq (add_comm _ _))
  obtain ⟨l,hl⟩ := idx.surjective (⟨owner j,j,rfl⟩ : occupied)
  have eqn : owner (pick (idx l)) = owner j := (exactSlot _).trans (congrArg Subtype.val hl)
  have drift : dist (old i) (old (pick (idx l)).val) < r/2 := by
    have second := nearOwner (pick (idx l))
    rw [eqn,dist_comm] at second
    exact (dist_triangle _ (owner j).val _).trans_lt
      ((add_lt_add (nearOwner j) second).trans_eq (by ring))
  have actual : ‖a • v-old (pick (idx l)).val‖ < 3*r/4 := by
    rw [←dist_eq_norm] at close ⊢
    exact (dist_triangle _ (old i) _).trans_lt
      ((add_lt_add_of_le_of_lt close drift).trans_eq (by ring))
  exact ⟨a,ha,unit,bounded,l,actual,paid _ (pick (idx l)).property.1 _ mem unit
    (actual.le.trans (by linarith))⟩

#print axioms registered_stress_net
end CriticalEmbedding.Endpoint.PhysicalAngles
end
