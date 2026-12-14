import CriticalEmbedding.Feedback.HistoryOccurrenceMass

/-! # One fixed reference and speed for each of the finite tests

The reference, speed and every frequency evaluator are fixed before
drawing the random coordinates.  Repeated and cancelled letters are
handled by the signed support.  The visible tests retain both the
two-coordinate price and the physical pullback for every survivor.
-/

noncomputable section
open Set Function MeasureTheory
open scoped BigOperators Classical
namespace CriticalEmbedding.Feedback.PhysicalBand
variable {Key : Type*} [DecidableEq Key] {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace V]

theorem history_test_reference_scales (Θ : Key → Type*) [∀ a, MeasurableSpace (Θ a)]
    (μ : ∀ a, Measure (Θ a)) [∀ a, IsFiniteMeasure (μ a)]
    (zone : Key → Finset Key) (wave reference : Key → ℝ) (lower cap : ℝ)
    (pull : Key → ∀ i, Θ i → V) (event : Key → Set V)
    (purchase : ∀ m : Key →₀ ℤ, 2 ≤ m.support.card → (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4 →
      (∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a) →
      ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∃ fast ∈ m.support,
        let coeff := fun i => (m i:ℝ)*(reference fast/wave i)
        ∃ freq : ∀ i, Θ i → V,
          (∀ i, Measurable (freq i)) ∧
          (∀ i ∈ m.support, 0 < reference fast ∧ reference fast ≤ wave i ∧
            lower ≤ |coeff i| ∧ |coeff i| ≤ 4) ∧
          (∀ i ∈ m.support, ∀ y, freq i y = pull a i y) ∧
          ∀ shift : V, ((μ a).prod (μ b)).real {x |
            shift + coeff a • freq a x.1 + coeff b • freq b x.2 ∈ event a} ≤ cap) :
    let Test := Option (Fin 4 → Fin 3) × (Fin 4 → Key)
    ∃ first fast : Test → Key, ∃ freq : Test → ∀ i, Θ i → V,
      (∀ e i, Measurable (freq e i)) ∧
      ∀ s : Fin 4 → Fin 3, ∀ l : Fin 4 → Key, (∀ i j, l j ∈ zone (l i)) →
        let m : Key →₀ ℤ := ∑ i : Fin 4, Finsupp.single (l i) (((s i).val:ℤ)-1)
        2 ≤ m.support.card →
        let e : Test := (some s,l)
        let coeff := fun i => (m i:ℝ)*(reference (fast e)/wave i)
        first e ∈ m.support ∧ fast e ∈ m.support ∧
        (∀ i ∈ m.support, 0 < reference (fast e) ∧ reference (fast e) ≤ wave i ∧
          lower ≤ |coeff i| ∧ |coeff i| ≤ 4) ∧
        (∀ i ∈ m.support, ∀ y, freq e i y = pull (first e) i y) ∧
        ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : V,
          ((μ a).prod (μ b)).real {x |
            shift + coeff a • freq e a x.1 + coeff b • freq e b x.2 ∈ event (first e)} ≤ cap := by
  intro Test
  let word := fun (s : Fin 4 → Fin 3) (l : Fin 4 → Key) =>
    (∑ i : Fin 4, Finsupp.single (l i) (((s i).val:ℤ)-1) : Key →₀ ℤ)
  have each (e : Test) : ∃ a fast : Key, ∃ freq : ∀ i, Θ i → V,
      (∀ i, Measurable (freq i)) ∧
      ∀ s, e.1 = some s → (∀ i j, e.2 j ∈ zone (e.2 i)) →
      let m := word s e.2
      2 ≤ m.support.card →
      let coeff := fun i => (m i:ℝ)*(reference fast/wave i)
      a ∈ m.support ∧ fast ∈ m.support ∧
      (∀ i ∈ m.support, 0 < reference fast ∧ reference fast ≤ wave i ∧
        lower ≤ |coeff i| ∧ |coeff i| ≤ 4) ∧
      (∀ i ∈ m.support, ∀ y, freq i y = pull a i y) ∧
      ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : V,
        ((μ a).prod (μ b)).real {x |
          shift + coeff a • freq a x.1 + coeff b • freq b x.2 ∈ event a} ≤ cap := by
    by_cases valid : ∃ s, e.1 = some s ∧ (∀ i j, e.2 j ∈ zone (e.2 i)) ∧
        2 ≤ (word s e.2).support.card
    · obtain ⟨s,signed,visible,multiple⟩ := valid
      let m := word s e.2
      have leaf (x) (hx : x ∈ m.support) : ∃ i, e.2 i = x := by
        by_contra! absent
        apply Finsupp.mem_support_iff.mp hx
        simp [m,word,Finsupp.finsetSum_apply,Finsupp.single_apply,absent]
      have localTest (x) (hx : x ∈ m.support) (y) (hy : y ∈ m.support) : y ∈ zone x := by
        obtain ⟨i,rfl⟩ := leaf x hx
        obtain ⟨j,rfl⟩ := leaf y hy
        exact visible i j
      obtain ⟨a,ha,b,hb,diff,quick,hq,eval,read,price,same,pay⟩ :=
        purchase m multiple (history_occurrence_mass s e.2) localTest
      refine ⟨a,quick,eval,read,?_⟩
      intro t ht _ _ _
      have eq : t = s := Option.some.inj (ht.symm.trans signed)
      subst t
      exact ⟨ha,hq,price,same,b,hb,diff,pay⟩
    · refine ⟨e.2 0,e.2 0,fun _ _ => 0,fun _ => measurable_const,?_⟩
      intro s hs localTest _ multiple
      exact (valid ⟨s,hs,localTest,multiple⟩).elim
  choose first fast freq data using each
  refine ⟨first,fast,freq,fun e => (data e).1,?_⟩
  intro s l visible m multiple e coeff
  obtain ⟨a,t,bounds,eq,b,hb,diff,pay⟩ := (data e).2 s rfl visible multiple
  exact ⟨a,t,bounds,eq,first e,a,b,hb,diff,pay⟩

#print axioms history_test_reference_scales

/-- Specialization to the fastest occupied physical wavelength. -/
theorem history_test_references (Θ : Key → Type*) [∀ a, MeasurableSpace (Θ a)]
    (μ : ∀ a, Measure (Θ a)) [∀ a, IsFiniteMeasure (μ a)]
    (zone : Key → Finset Key) (wave : Key → ℝ) (lower cap : ℝ)
    (pull : Key → ∀ i, Θ i → V) (event : Key → Set V)
    (purchase : ∀ m : Key →₀ ℤ, 2 ≤ m.support.card → (∑ a ∈ m.support, |(m a:ℝ)|) ≤ 4 →
      (∀ a ∈ m.support, ∀ b ∈ m.support, b ∈ zone a) →
      ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∃ fast ∈ m.support,
        let coeff := fun i => (m i:ℝ)*(wave fast/wave i)
        ∃ freq : ∀ i, Θ i → V,
          (∀ i, Measurable (freq i)) ∧
          (∀ i ∈ m.support, 0 < wave fast ∧ wave fast ≤ wave i ∧
            lower ≤ |coeff i| ∧ |coeff i| ≤ 4) ∧
          (∀ i ∈ m.support, ∀ y, freq i y = pull a i y) ∧
          ∀ shift : V, ((μ a).prod (μ b)).real {x |
            shift + coeff a • freq a x.1 + coeff b • freq b x.2 ∈ event a} ≤ cap) :
    let Test := Option (Fin 4 → Fin 3) × (Fin 4 → Key)
    ∃ first fast : Test → Key, ∃ freq : Test → ∀ i, Θ i → V,
      (∀ e i, Measurable (freq e i)) ∧
      ∀ s : Fin 4 → Fin 3, ∀ l : Fin 4 → Key, (∀ i j, l j ∈ zone (l i)) →
        let m : Key →₀ ℤ := ∑ i : Fin 4, Finsupp.single (l i) (((s i).val:ℤ)-1)
        2 ≤ m.support.card →
        let e : Test := (some s,l)
        let coeff := fun i => (m i:ℝ)*(wave (fast e)/wave i)
        first e ∈ m.support ∧ fast e ∈ m.support ∧
        (∀ i ∈ m.support, 0 < wave (fast e) ∧ wave (fast e) ≤ wave i ∧
          lower ≤ |coeff i| ∧ |coeff i| ≤ 4) ∧
        (∀ i ∈ m.support, ∀ y, freq e i y = pull (first e) i y) ∧
        ∃ a ∈ m.support, ∃ b ∈ m.support, a ≠ b ∧ ∀ shift : V,
          ((μ a).prod (μ b)).real {x |
            shift + coeff a • freq e a x.1 + coeff b • freq e b x.2 ∈ event (first e)} ≤ cap :=
  history_test_reference_scales Θ μ zone wave wave lower cap pull event purchase

#print axioms history_test_references

end CriticalEmbedding.Feedback.PhysicalBand
