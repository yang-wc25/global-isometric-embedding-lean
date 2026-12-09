import CriticalEmbedding.Coefficients.NativeTerminalElection

/-! At two original torus marks, the same parameter direction on the
moved normal sphere acts on the two actual held frames. Distinct left lines
give two full equations. A common left line at distinct torus points has
the additional rank of the distinguishing rows in the second frame. -/

noncomputable section
namespace CriticalEmbedding.Coefficients.FlagStarRows

open Set Function Filter MeasureTheory Matrix Bundle Manifold Stress GlobalEmbedding.Paper Continuation
  Incidence Incidence.OldRows Incidence.OldClassification Incidence.FundedBaseline Incidence.MasterGroup
  Incidence.FundedGraph Incidence.FundedInventory Incidence.PhysicalRegister Incidence.BaselineBlocks
  Incidence.SharpBaseline Incidence.DetectorElection DenseFundedCharacters DenseRewrittenFunding FundedInertia
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Topology ContDiff InnerProductSpace BigOperators Classical AtlasParameterInstances

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  [CompactSpace M] {pos : 0<n} {f : M → ReferenceAmbient n}

local notation "Iₘ" => 𝓘(ℝ,CriticalEmbedding.E n)
local notation "Host" => HeldChartMark (CriticalEmbedding.E n) (n/20)
local notation "FC" => (Fin (2*n-1) → ℝ)
local notation "Param" => NormalCoefficientParameters n

private local instance movedTwoMarkRankCompactAngle : CompactSpace Real.Angle := by
  letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
  change CompactSpace (AddCircle (2*Real.pi))
  infer_instance
attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable (seed : UnitReferenceSeed (E := CriticalEmbedding.E n) f) (a : NormalCoefficientParameters n) (x : M)
local notation "Nrm" => normalSpace (I := Iₘ) f

include a in
theorem moved_two_readings (rank : ∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range)
    (A : Matrix (OldLine n) (Fin (n/20)) ℤ) (tests : ElectedOldRowTests n A) (θ φ : Fin (n/20) → Real.Angle)
    (row₀ row₁ : OldLine n → Module.Dual ℝ FC)
    (detect₀ : ∀ w : FC,(∀ i,row₀ i w=0) → w=0) (detect₁ : ∀ w : FC,(∀ i,row₁ i w=0) → w=0)
    (second : ∀ s : Finset (OldLine n),s.card=7*n/5 → 2*(n/20)+8 < Module.finrank ℝ (markedRowSpan row₁ s)) :
    let F (l : Nrm x) := seed.movedReading a x row₀ l (integerEnergyValue A θ)
    let G (l : Nrm x) := seed.movedReading a x row₁ l (integerEnergyValue A φ)
    (∀ l m : Nrm x,l≠0 → m∉Submodule.span ℝ {l} → Surjective ((F l).prod (G m))) ∧
    (θ≠φ → ∀ l : Nrm x,l≠0 → (2*n-1)+2*(n/20)+8 < Module.finrank ℝ ((F l).prod (G l)).range) := by
  intro F G
  let B (i : OldLine n) : FourEnergy →ₗ[ℝ] Nrm x := seed.parameterNormal x (a i)
  let r : OldLine n → Fin 2 → FourEnergy := electedReadings A (fun _ => accelerationEnergyCoordinates) θ φ
  have hB (i) : 3≤Module.finrank ℝ (B i).range := seed.moved_normal_rank a x i (rank i)
  have hr (i : OldLine n) (j : Fin 2) : r i j ≠ 0 := by
    fin_cases j <;> exact (fourHarmonic_energy_coordinates accelerationEnergyCoordinates).1 _
  constructor
  · intro l m hl hm u
    obtain ⟨K,hK⟩ := distinct_left_incidence_surjective row₀ row₁ detect₀ detect₁ B l m hl hm r hr hB u
    have tangent : K.val ∈ sphereCoefficientTangents (fun i => seed.parameterNormal x (a i)) := K.property
    obtain ⟨v,hv⟩ := UnitReferenceSeed.normalVelocity_lifts (E := CriticalEmbedding.E n) (M := M)
      (n := n) (f := f) seed a x K.val tangent
    refine ⟨v,?_⟩
    change (scalarIncidenceVariation row₀ l (fun i => r i 0) (seed.normalVelocity a x v),
      scalarIncidenceVariation row₁ m (fun i => r i 1) (seed.normalVelocity a x v))=u
    rw [hv]
    exact hK
  intro ne l hl
  obtain ⟨s,hs,hgood⟩ := distinguishing_four_columns A tests (fun _ => accelerationEnergyCoordinates) θ φ ne
  have onto : Surjective (F l) := by
    intro u
    obtain ⟨d,hd⟩ := exists_tensor_sum_of_detects row₀ detect₀ u
    choose H hrad he using fun i => exists_rank_three_scalar_reading (B i) l hl (r i 0) (hr i 0) (hB i) (d i)
    obtain ⟨v,hv⟩ := seed.normalVelocity_lifts a x H (fun i _ => hrad i)
    refine ⟨v,?_⟩
    apply LinearMap.ext
    intro w
    change scalarIncidenceVariation row₀ l (fun i => r i 0) (seed.normalVelocity a x v) w=u w
    rw [hv,scalarIncidenceVariation_apply]
    simpa only [he,smul_eq_mul] using hd w
  have vertical : markedRowSpan row₁ s ≤ ((F l).prod (G l)).range.comap (LinearMap.inr ℝ (Module.Dual ℝ FC) (Module.Dual ℝ FC)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    let e (j : OldLine n) : ℝ := if j=i then 1 else 0
    have off (j : OldLine n) (hj : j∉s) : e j=0 := by
      have hn : j≠i := by rintro rfl; exact hj hi
      simp [e,hn]
    obtain ⟨K,hK,h₀,h₁⟩ := exists_shared_left_vertical_incidence row₀ row₁ B l hl r s
      (fun j hj => (hgood j hj).2) (fun j _ => hB j) e off
    obtain ⟨v,hv⟩ := seed.normalVelocity_lifts a x K hK
    change (0,row₁ i)∈((F l).prod (G l)).range
    refine ⟨v,Prod.ext ?_ ?_⟩
    · change scalarIncidenceVariation row₀ l (fun j => r j 0) (seed.normalVelocity a x v)=0
      rwa [hv]
    · change scalarIncidenceVariation row₁ l (fun j => r j 1) (seed.normalVelocity a x v)=row₁ i
      rw [hv,h₁]
      simp [e,ite_smul]
  have bound := finrank_joint_range_of_vertical (F l) (G l) (markedRowSpan row₁ s) onto (fun w hw => vertical hw)
  rw [Subspace.dual_finrank_eq,Module.finrank_fin_fun] at bound
  have h := second s hs
  omega

variable (D : NativeInventory 𝓘(ℝ,CriticalEmbedding.E n) M n pos) {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
  (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
  (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ (CriticalEmbedding.E n))
  (g : ContMDiffRiemannianMetric 𝓘(ℝ,CriticalEmbedding.E n) ∞ (CriticalEmbedding.E n)
    (TangentSpace 𝓘(ℝ,CriticalEmbedding.E n) : M → Type _))
  (lo hi ε δ : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)

include g in
private theorem frame_for_two_moved_marks (hn : 100≤n) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n)
      (pos := pos) (Nmin := Nmin) (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (s : Icc lo hi) (v : Fin (n/20) → ℝ) :
    let y : Host := (extChartAt Iₘ x x,v,s.val)
    let hh := nativeIntegerHeldChart (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n)
      (pos := pos) (Nmin := Nmin) (code := code) b x D raw z m ρ θ d ds δ C ε
    ∃ fr : Fin (2*n-1) → Host → StressCoordinateModel n,
      (∃ U : Set Host, IsOpen U ∧ y∈U ∧ (∀ i, ContDiffOn ℝ ∞ (fr i) U) ∧
        ∀ h∈U, LinearIndependent ℝ (fun i => fr i h) ∧ Submodule.span ℝ (range fun i => fr i h)=(hh h).ker) ∧
      let row (i : OldLine n) : Module.Dual ℝ FC :=
        (frameOptionalRow (I := 𝓘(ℝ,CriticalEmbedding.E n)) D raw z sf ds b x fr i y).toLinearMap
      (∀ w : FC,(∀ i,row i w=0) → w=0) ∧
        ∀ S : Finset (OldLine n), S.card=7*n/5 → 2*(n/20)+8 < Module.finrank ℝ (markedRowSpan row S) := by
  intro y hh
  obtain ⟨U,hU,hy,_,fr,hs,hk,_,_,span,_,_,lower⟩ := frames x x (mem_extChartAt_source (I := Iₘ) x) v s
  refine ⟨fr,⟨U,hU,hy,hs,hk⟩,?_⟩
  intro row
  have count : (31*n+9)/10≤(Finset.univ : Finset (OldLine n)).card := by
    simp only [Finset.card_univ,OldLine,Fintype.card_sum,Fintype.card_fin]
    omega
  have spanning : Submodule.span ℝ (range fun i : (Finset.univ : Finset (OldLine n)) => row i.val)=⊤ :=
    span Finset.univ count
  exact ⟨fun w hw => detect_of_span row Finset.univ spanning w (fun i => hw i.val),lower⟩

include g in
theorem NativeOptionalFramesOn.two_moved_marks (hn : 100≤n) (κ : ℝ)
    (frames : NativeOptionalFramesOn (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n)
      (pos := pos) (Nmin := Nmin) (code := code) D raw z sf ds b m ρ θ d g lo hi δ C ε κ)
    (s : Icc lo hi) (v₀ v₁ : Fin (n/20) → ℝ) :
    let y (v : Fin (n/20) → ℝ) : HeldChartMark (CriticalEmbedding.E n) (n/20) := (extChartAt Iₘ x x,v,s.val)
    let hh := nativeIntegerHeldChart (I := 𝓘(ℝ,CriticalEmbedding.E n)) (M := M) (n := n)
      (pos := pos) (Nmin := Nmin) (code := code) b x D raw z m ρ θ d ds δ C ε
    let frameAt (v : Fin (n/20) → ℝ) (fr : Fin (2*n-1) → Host → StressCoordinateModel n) :=
      ∃ U : Set Host, IsOpen U ∧ y v∈U ∧ (∀ i,ContDiffOn ℝ ∞ (fr i) U) ∧
        ∀ h∈U, LinearIndependent ℝ (fun i => fr i h) ∧ Submodule.span ℝ (range fun i => fr i h)=(hh h).ker
    ∃ fr₀ fr₁,frameAt v₀ fr₀ ∧ frameAt v₁ fr₁ ∧
      let R (v : Fin (n/20) → ℝ) (fr : Fin (2*n-1) → Host → StressCoordinateModel n) (i : OldLine n) :=
        (frameOptionalRow (I := 𝓘(ℝ,CriticalEmbedding.E n)) D raw z sf ds b x fr i (y v)).toLinearMap
      let angle (v : Fin (n/20) → ℝ) := fun j => (v j : Real.Angle)
      ∀ a : Param,(∀ i,3≤Module.finrank ℝ (seed.deformed a i x).toLinearMap.range) →
        let F (l : Nrm x) := seed.movedReading a x (R v₀ fr₀) l (integerEnergyValue z.oldRows (angle v₀))
        let G (l : Nrm x) := seed.movedReading a x (R v₁ fr₁) l (integerEnergyValue z.oldRows (angle v₁))
        (∀ l m : Nrm x,l≠0 → m∉Submodule.span ℝ {l} → Surjective ((F l).prod (G m))) ∧
        (angle v₀ ≠ angle v₁ → ∀ l : Nrm x,l≠0 → 2*n-1+2*(n/20)+8 < Module.finrank ℝ ((F l).prod (G l)).range) := by
  intro y hh frameAt
  have one := frame_for_two_moved_marks (n := n) (M := M) (pos := pos) (Nmin := Nmin) (code := code)
    x D raw z m ρ sf θ d ds b g lo hi ε δ C hn κ frames s
  obtain ⟨f₀,hf₀,det₀,_⟩ := one v₀
  obtain ⟨f₁,hf₁,det₁,lower⟩ := one v₁
  refine ⟨f₀,f₁,hf₀,hf₁,?_⟩
  intro R angle a rank
  exact moved_two_readings (n := n) (M := M) (f := f) seed a x rank z.oldRows z.primeTests
    (angle v₀) (angle v₁) (R v₀ f₀) (R v₁ f₁) det₀ det₁ lower

#print axioms moved_two_readings
#print axioms NativeOptionalFramesOn.two_moved_marks

end CriticalEmbedding.Coefficients.FlagStarRows

