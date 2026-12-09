import CriticalEmbedding.Coefficients.CoupledRewrittenDirection
import CriticalEmbedding.Coefficients.NamedBasicRestriction

/-! # Absolute stress ranks on the common native coefficient tuple

The full basic map and its two public and unused registers are tested
against every surviving set of ordinary names. The raw parameter is
chosen inside the intersection of the inertia region and this conull
condition. On that tuple the nonlinear measuring solution leaves the
ordinary functions unassigned, and a positive pulse multiplies each
surviving square by a nonzero scalar. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows

open Bundle Matrix Set Function Filter Manifold MeasureTheory RewrittenPrefix MaterialDirection
  ComplexPrefix PhysicalPrefix FundedPrefixInventory Incidence Incidence.OldRows Incidence.OldClassification
  Incidence.FundedBaseline Incidence.MasterGroup Incidence.BaselineBlocks Incidence.FundedInventory
  Incidence.SharpBaseline Incidence.FundedGraph Incidence.PhysicalRegister Incidence.DetectorElection
  DenseFundedCharacters DenseRewrittenFunding Continuation
open Installation Installation.ElectedHarmonics Installation.MasterSeparationWindow
open scoped Classical BigOperators ContDiff Topology AtlasParameterInstances

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [CompactSpace M] [IsManifold I ∞ M]

attribute [local instance] CriticalEmbedding.Coefficients.FlagStarRows.rewrittenPlaneFintype
  CriticalEmbedding.Coefficients.FlagStarRows.rewrittenFlagFintype

variable {pos : 0<n} (D : NativeInventory I M n pos)

private def slowLabel : MasterRegister n ⊕ (MasterRegister n ⊕ RemainingRegister n) ↪ D.Inputs where
  toFun j := match j with
    | .inl l => .inl (.inl l)
    | .inr (.inl r) => .inl (.inr (.inl r))
    | .inr (.inr u) => .inl (.inr (.inr (.inl u)))
  inj' := by
    rintro (l | (r | u)) (l' | (r' | u')) h <;> simp_all

def nativeBasicLabels : Fin (n/20) ↪ D.Inputs := (fundedTorusAxis n).symm.toEmbedding.trans (slowLabel D)

theorem masterSlowMap_nativeLabel (raw : D.Inputs → M → ℝ) (i : Fin (n/20)) (x : M) :
    masterSlowMap (fundedTorusAxis n) raw x i = raw (nativeBasicLabels D i) x := by
  change masterSlowMap (fundedTorusAxis n) raw x i =
    raw ((slowLabel D).toFun ((fundedTorusAxis n).symm i)) x
  rcases h : (fundedTorusAxis n).symm i with j | (j | j) <;>
    simp only [masterSlowMap,h] <;> rfl

private def ordinaryInput : Fin D.ordinaryCount ↪ D.Inputs := ordinaryRawInput.trans Function.Embedding.inl

private theorem disjoint_basic_ordinary :
    Disjoint (range (nativeBasicLabels D)) (range (ordinaryInput D)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,rfl⟩ ⟨i,h⟩
  change (Sum.inl (.inr (.inr (.inr (.inr (.inl i))))) : D.Inputs) =
    (slowLabel D).toFun ((fundedTorusAxis n).symm u) at h
  rcases he : (fundedTorusAxis n).symm u with j | (j | j) <;>
    simp only [he] at h
  · change (Sum.inl (.inr (.inr (.inr (.inr (.inl i))))) : D.Inputs) = .inl (.inl j) at h
    cases Sum.inl.inj h
  · change (Sum.inl (.inr (.inr (.inr (.inr (.inl i))))) : D.Inputs) = .inl (.inr (.inl j)) at h
    cases Sum.inr.inj (Sum.inl.inj h)
  · change (Sum.inl (.inr (.inr (.inr (.inr (.inl i))))) : D.Inputs) = .inl (.inr (.inr (.inl j))) at h
    cases Sum.inr.inj (Sum.inr.inj (Sum.inl.inj h))

def nativeBasicFirstMatrix (raw : D.Inputs → M → ℝ) (x : M)
    (β : Module.Basis (Fin n) ℝ (TangentSpace I x)) (a : RetainedBasicRegister) :
    Matrix (Fin n) (Fin (retainedBasicWidth n a)) ℝ :=
  Matrix.of fun i j => intrinsicScalarFirst (I := I)
    (fun y => masterSlowMap (fundedTorusAxis n) raw y (retainedBasicPart n a j)) x (β i)

/-- All charts, material points and retained basic registers of the same
raw field, including every actual ordinary deletion of the paid size. -/
def NativeBasicSeed (raw : D.Inputs → M → ℝ) (b : Module.Basis (Fin n) ℝ E) : Prop :=
  ∀ (c : D.atlas.centers) (x : M) (hx : x ∈ (extChartAt I (c : M)).source) (a : RetainedBasicRegister),
    let β := materialChartBasis b hx
    let P := nativeBasicFirstMatrix D raw x β a
    (P.rank = retainedBasicWidth n a ∨ P.rank = retainedBasicWidth n a-1) ∧
    ∀ del : Finset (Fin D.ordinaryCount), del.card ≤ 35*(Nat.sqrt n+1) →
    ∀ Q : Ambient n, Q ≠ 0 → Q.IsSymm →
    (∀ i : Fin D.ordinaryCount, i ∉ del →
      complexCoordinateSquare Q (fun j => intrinsicScalarFirst (I := I) (raw (ordinaryInput D i)) x (β j)) = 0) →
      49*n/50 < Q.rank ∧ 9*P.rank < 10*(basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank

abbrev nativeBasicTail := namedBasicRestrictionThreshold 7000057 99 1

/-- The finite list used by the countable rank election consists of
literal original ordinary coordinates. Deleted names cannot be counted
as extra firsts; each costs at most one of the released coordinates. -/
theorem ae_nativeBasicSeed (hn : nativeBasicTail ≤ n) (f₀ : D.Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (b : Module.Basis (Fin n) ℝ E) (hdim : Module.finrank ℝ E = n) :
    ∀ᵐ t ∂(volume : Measure (Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ)),
      NativeBasicSeed D (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) b := by
  let Del := {s : Finset (Fin D.ordinaryCount) // s.card ≤ 35*(Nat.sqrt n+1)}
  let keep (s : Del) := Finset.univ \ s.val
  let ord (s : Del) := ordered (keep s)
  let live (s : Del) := (ord s).trans (ordinaryInput D)
  let basic := nativeBasicLabels D
  have dis (s : Del) : Disjoint (range basic) (range (live s)) := by
    apply (disjoint_basic_ordinary D).mono_right
    rintro _ ⟨i,rfl⟩
    exact ⟨ord s i,rfl⟩
  have inventory (s : Del) : (n+1).choose 2 ≤ (keep s).card+7000057*n*(Nat.sqrt n+1) := by
    have h₁ := released_ordinary pos D.heldCount D.name
    simp only [ordinarySlots,Finset.card_map,Finset.card_univ,Fintype.card_fin] at h₁
    have h₂ : (Finset.univ : Finset (Fin D.ordinaryCount)).card ≤ (keep s).card + s.val.card :=
      Finset.card_le_card_sdiff_add_card
    simp only [Finset.card_univ,Fintype.card_fin] at h₂
    have h₃ : 35*(Nat.sqrt n+1) ≤ 35*n*(Nat.sqrt n+1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_right (Nat.sqrt n+1) (Nat.mul_le_mul_left 35 pos)
    have hs := s.property
    rw [show 7000057*n*(Nat.sqrt n+1) = 7000022*n*(Nat.sqrt n+1)+35*n*(Nat.sqrt n+1) by ring]
    omega
  have ae := ae_namedBasicRestrictionRank (ratio := 99) (slack := 1) D.atlas D.jetCoordinates f₀ hf b hdim basic
    (retainedBasicWidth n) (retainedBasicPart n) (retainedBasicWidth_lower n) (fun s => (keep s).card) live dis hn inventory
  filter_upwards [ae] with t ht
  intro c x hx a β P
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let chart := extChartAt I (c : M)
  have smooth (j : D.Inputs) : ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw j) :=
    (hf j).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) j)
  have coord (j : D.Inputs) (l : Fin n) : intrinsicScalarFirst (I := I) (raw j) x (β l) =
      fderiv ℝ (raw j ∘ chart.symm) (chart x) (b l) :=
    materialChartBasis_first b hx (raw j) (smooth j) l
  let Y := Matrix.of (affineIndependentFirstMatrix D.atlas D.jetCoordinates f₀ b ((retainedBasicPart n a).trans basic)
    (c : M) (t,chart x))
  have hP : P = Y := by
    ext i j
    change intrinsicScalarFirst (I := I) (fun y => masterSlowMap (fundedTorusAxis n) raw y (retainedBasicPart n a j))
      x (β i) = _
    rw [show (fun y => masterSlowMap (fundedTorusAxis n) raw y (retainedBasicPart n a j)) =
        raw (basic (retainedBasicPart n a j)) from funext (masterSlowMap_nativeLabel D raw _),coord] <;> rfl
  obtain ⟨hwidth,good⟩ := ht c (chart x) (chart.map_source hx) a
  rw [hP]
  refine ⟨hwidth,?_⟩
  intro s hs Q hnz hsym kill
  let del : Del := ⟨s,hs⟩
  apply good del Q hnz hsym
  intro j
  have hj : ord del j ∉ s := (Finset.mem_sdiff.mp (ordered_mem (keep del) j)).2
  have h := kill (ord del j) hj
  change complexCoordinateSquare Q (fun l => fderiv ℝ (raw (live del j) ∘ chart.symm) (chart x) (b l)) = 0
  exact (congrArg (complexCoordinateSquare Q) (funext (coord (live del j)))).symm.trans h

/-- The terminal bound uses the real full/basic matrices of the same
slow map on which all integer harmonics are installed. The stress is
allowed to have arbitrary complex coefficients. -/
def NativeBasicRankAt (raw : D.Inputs → M → ℝ) (b : Module.Basis (Fin n) ℝ E) (x : M)
    (Γ : Fin (D.beforePulse+1) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) : Prop :=
  ∀ (c : D.atlas.centers) (hx : x ∈ (extChartAt I (c : M)).source) (a : RetainedBasicRegister),
    let β := materialChartBasis b hx
    let P := nativeBasicFirstMatrix D raw x β a
    (P.rank=retainedBasicWidth n a ∨ P.rank=retainedBasicWidth n a-1) ∧
    ∀ Q : Ambient n, Q ≠ 0 → Q ∈ held ⊥ (complexHeldCoordinates β Γ) →
      97*n/100 ≤ Q.rank ∧ 49*n/50 < Q.rank ∧
      9*P.rank < 10*(basicStressRestriction (P.map (algebraMap ℝ ℂ)) Q).rank

theorem nativeBasicRankAt_of_solve (seedRaw : D.Inputs → M → ℝ)
    (hraw : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (seedRaw i)) (b : Module.Basis (Fin n) ℝ E)
    (seed : NativeBasicSeed D seedRaw b) {Nmin : Fin 2 → ℕ} (z : NativeInteger n pos Nmin) (m : MasterChoices n)
    (ρ : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ) (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ)
    (hactive : ∀ x, (activeSiteNames d x).card ≤ siteColorBound (oldDegree n)) (δ ε : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    {lo hi : ℝ} (hlo : 0<lo) (y : PaidMark n M lo hi) :
    let name := D.name
    let axis := fundedTorusAxis n
    let A := CoupledQuint.measuring pos name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
      (paidSiteColor (n := n))
    let base (x : M) (j : Fin (D.beforePulse+1)) := restoredScalarList pos axis z m name ρ θ seedRaw j x
    (∀ x, couplingOperator (A.operator ds) (ε,x) (solvedScalarFamily A ds base ε x) = base x) →
    NativeBasicRankAt D seedRaw b y.1 (nativeCoupledGammaRows D seedRaw z m ρ θ d ds δ C code ε y) := by
  intro name axis A base solve c hx a β P
  let x := y.1
  let slot := ordinarySlot name
  let drop := (activeSiteNames d x).image upperSiteLabel
  let del := Finset.univ.filter fun i : Fin D.ordinaryCount => slot i ∈ drop
  have hdel : del.card ≤ 35*(Nat.sqrt n+1) := by
    have hmap : del.map slot ⊆ drop := by
      rintro _ hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      exact (Finset.mem_filter.mp hi).2
    have hsite : siteColorBound (oldDegree n) ≤ 35*(Nat.sqrt n+1) := by
      have h := order_le_sqrt pos
      unfold siteColorBound oldDegree
      omega
    exact (Finset.card_map slot).symm.le.trans ((Finset.card_le_card hmap).trans
      (Finset.card_image_le.trans ((hactive x).trans hsite)))
  have seedAt := seed c x hx a
  refine ⟨seedAt.1,?_⟩
  intro Q hne hheld
  have hh := (held_iff _ _ Q).mp hheld
  have hq := seedAt.2 del hdel Q hne hh.1 (by
    intro i hi
    let j := slot i
    have hkeep : j ∉ drop := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hslot : A.slot j = none := by simp [A,j,slot,CoupledQuint.measuring,ordinarySlot,ordinaryName]
    have hfirst : (fun z => solvedScalarFamily A ds base ε z j) = seedRaw (ordinaryInput D i) := by
      funext x
      calc
        _ = base x j := A.solved_unassigned_row ds (base x) _ ε x (solve x) j hslot
        _ = _ := congrFun (FundedInertia.restored_ordinary pos axis z m name ρ θ seedRaw i) x
    let α (l : Fin n) := intrinsicScalarFirst (I := I) (seedRaw (ordinaryInput D i)) x (β l)
    let sc : ℂ := pulseDiagonal (Fin.last D.beforePulse) y.2.2.val j
    have hsc : sc ≠ 0 := by
      change (↑(pulseDiagonal (Fin.last D.beforePulse) y.2.2.val j) : ℂ) ≠ 0
      intro hzero
      exact (pulseDiagonal_pos (Fin.last D.beforePulse) (hlo.trans_le y.2.2.property.1) j).ne'
        (congrArg Complex.re hzero)
    have hz := siteAmplitude_eq_zero_off_targets upperSiteLabel d x j hkeep
    have he : complexHeldCoordinates β (nativeCoupledGammaRows D seedRaw z m ρ θ d ds δ C code ε y) j =
        sc • ordinaryRow (realCoefficientSlice n α) := by
      ext u v
      change ((pulseDiagonal (Fin.last D.beforePulse) y.2.2.val j *
        (intrinsicScalarFirst (I := I) (fun z => solvedScalarFamily A ds base ε z j) x (β u) *
         intrinsicScalarFirst (I := I) (fun z => solvedScalarFamily A ds base ε z j) x (β v)) +
        (δ*siteAmplitude upperSiteLabel d j x)*_ : ℝ) : ℂ) = _
      rw [hfirst,hz,mul_zero,zero_mul,add_zero]
      simp only [sc,α,ordinaryRow,Matrix.smul_apply,Matrix.of_apply,Complex.ofReal_mul,smul_eq_mul] <;> rfl
    have eq := hh.2.2 j
    rw [he,pairing_smul_left,pair_ordinary] at eq
    change sc * complexCoordinateSquare (fun r s => Q r s) α = 0 at eq
    exact (mul_eq_zero.mp eq).resolve_left hsc)
  have htotal := hq.1
  exact ⟨by omega,htotal,hq.2⟩

def NativeBasicRankWindow {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ) : Prop :=
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric metric b foot continuous_fst).toRiemannianMetric⟩
  let σ := NativeStress.reading (I := I) b foot continuous_fst
  let axis := fundedTorusAxis n
  let recv := fundedReceiver D.name
  let detector := restoredMasterCode z D.name recv (rowCode code)
  let G := characterPhysicalFields (Iso := Fin D.ordinaryCount) (z.integerRead axis) (fun j => raw (.inl j))
  let A := CoupledQuint.measuring pos D.name (upperSiteLabel (p := D.beforePulse+1) (d := siteColorBound (oldDegree n)))
    (paidSiteColor (n := n))
  let base := fun (x : M) (i : Fin (D.beforePulse+1)) => restoredScalarList pos axis z m D.name ρ θ raw i x
  let ren := D.name.trans expandName
  let tag (s : RetainedSite n (D.beforePulse+1)) := boundedOldTag (.inl ⟨0,by omega⟩ : OldLine n) (ren (upperSiteLabel s))
  let angles (a l i) (mark : PaidMark n M lo hi) := publicAngle axis z.elementary a l i mark.2.1
  let harm := publicHarmonic (n := n) foot σ angles (publicScalar axis z raw)
  let B := coupledPhysicalHeld (n := n) foot σ A ds d base recv (paidPulse (Fin.last D.beforePulse)) δ C detector harm
  PaidPhysicalWindow (I := I)
    (fun ε => ((CoupledQuint.Returns (I := I) pos D.name (layout m) G θ upperSiteLabel (paidSiteColor (n := n)) d ε
      (solvedScalarFamily A ds base ε) ∧ (∀ mark : PaidMark n M lo hi,
        LinearIndependent ℝ (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark)) ∧
      HeldStressInertia foot σ B (n/8) ε ∧
      ∀ mark : PaidMark n M lo hi, NativeExactHeldAt D raw z m ρ θ d ds b metric δ C code ε mark) ∧
      ∀ mark : PaidMark n M lo hi, PlateauDirections D.atlas b mark.1
        (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark)) ∧
      ∀ mark : PaidMark n M lo hi, NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark))
    A ds base B
    (physicalOptionalReading (n := n) foot σ (fun l => G (.inl (.inl l))))
    (fun v j => oldOptionalMask (retainedPointStar pos) tag sf (oldDonorSelectors ren upperSiteLabel ds) j (foot v.2))

/-- Every positive coupling in the original paid interval satisfies both
the basic stress rank and the plateau direction bounds at each mark. -/
theorem NativeBasicRankWindow.rank_direction_interval {Nmin : Fin 2 → ℕ} (raw : D.Inputs → M → ℝ)
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (paid : NativeBasicRankWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) :
    ∃ a : ℝ, 0 < a ∧ ∀ ε ∈ Ioc 0 a, ∀ mark : PaidMark n M lo hi,
      NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) ∧
      PlateauDirections D.atlas b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark) := by
  obtain ⟨_,_,a,_,ha,_,_,_,_,_,_,hpaid⟩ := paid
  refine ⟨a,ha,?_⟩
  intro ε hε mark
  have h := hpaid ε hε
  exact ⟨h.2 mark,h.1.2 mark⟩

/-- The same paid interval now carries absolute and restricted ranks
for every complex stress. Unassigned ordinary rows are unchanged for
the entire interval on which the exact solving identity holds. -/
theorem NativeDirectionalHeldWindow.withBasicRanks {Nmin : Fin 2 → ℕ}
    (raw : D.Inputs → M → ℝ) (hr : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (raw i))
    (z : NativeInteger n pos Nmin) (m : MasterChoices n) (ρ sf : OldLine n → M → ℝ) (θ : Fin 2 → M → ℝ)
    (d ds : RetainedSite n (D.beforePulse+1) → M → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (metric : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (lo hi δ : ℝ) (hlo : 0<lo)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) (code : Fin ((D.beforePulse+1)*colors n) → ℝ)
    (seed : NativeBasicSeed D raw b) (active : ∀ x, (activeSiteNames d x).card ≤ siteColorBound (oldDegree n))
    (paid : NativeDirectionalHeldWindow D raw z m ρ sf θ d ds b metric lo hi δ C code) :
    NativeBasicRankWindow D raw z m ρ sf θ d ds b metric lo hi δ C code := by
  letI : CompactSpace Real.Angle := by
    letI : Fact (0 < 2*Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
    change CompactSpace (AddCircle (2*Real.pi))
    infer_instance
  let foot : PaidMark n M lo hi → M := Prod.fst
  letI : RiemannianBundle (NativeStress.core (I := I) b foot continuous_fst).Fiber :=
    ⟨(NativeStress.continuousMetric metric b foot continuous_fst).toRiemannianMetric⟩
  unfold NativeDirectionalHeldWindow at paid
  unfold NativeBasicRankWindow
  refine PaidPhysicalWindow.add_of_solve (I := I) (V := (NativeStress.core (I := I) b foot continuous_fst).Fiber)
    _ (fun ε => ∀ mark : PaidMark n M lo hi,
      NativeBasicRankAt D raw b mark.1 (nativeCoupledGammaRows D raw z m ρ θ d ds δ C code ε mark))
    _ ds _ _ _ _ paid ?_
  intro ε _ solve mark
  exact nativeBasicRankAt_of_solve D raw hr b seed z m ρ θ d ds active δ ε C code hlo mark solve

def NativeBasicRankFiber (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ) : Prop :=
  let raw := affineGlobalField D.atlas f₀ (D.jetCoordinates t)
  let base : AllCoordinates n pos (RemainingRegister n) (MasterRegister n) := ((w,fun _ => 1),initialMasterChoices n)
  ∃ ρ ∈ old, ∃ sf ∈ old, ∃ θ ∈ bank, ∃ sw ∈ bank,
    MaterialFlagProgram (I := I) (pointShift base.1.2) (originalFields (characterPhysicalFields w (fun j => raw (.inl j)))) ρ sf ∧
    NestedBankTubes (intrinsicBankLoss (I := I) pos raw) (fun _ => univ) θ sw ∧
    rewrittenRowsGood (I := I) (rewrittenList pos D.name raw ρ θ base) D.name (fun a => tsupport (sw a)) ∧
    ∃ K O d ds η, InstalledRewrittenSites (I := I) pos D.name raw base ρ sf θ sw K O d ds η ∧
    ClosedCopyPrograms D.name K d ds ∧ ∃ code ∈ region,
      DetectsScalarRows I (rewrittenList pos D.name raw ρ θ base) (fundedReceiver D.name) (Fin.last D.beforePulse)
        (siteAmplitude upperSiteLabel d) (rowCode code) ∧
      ∀ δ : ℝ, 0<δ → ∀ J : Set (AllCoordinates n pos (RemainingRegister n) (MasterRegister n)), IsOpen J → base ∈ J →
        ∃ (z : NativeInteger n pos Nmin) (m : MasterChoices n),
          ((z.normalized (fundedTorusAxis n),z.normalizedShift),m) ∈ J ∧
          NativeFourierCandidate D 35 f₀ t b g ρ sf θ sw d ds lo hi C code z m ∧
          NativeBasicRankWindow D raw z m ρ sf θ d ds b g lo hi δ C code ∧
          let held := restoredScalarList pos (fundedTorusAxis n) z m D.name ρ θ raw
          RewrittenPrefix.plateauInitialBound pos D.name D.reserve D.atlas b held ∧
          RewrittenPrefix.RestoredPrefixPass 35 pos D.name D.reserve D.atlas b held

theorem NativeDirectionalHeldFiber.withBasicRanks (Nmin : Fin 2 → ℕ) (f₀ : D.Inputs → M → ℝ)
    (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i))
    (t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ) (b : Module.Basis (Fin n) ℝ E)
    (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (old : Set (OldLine n → M → ℝ)) (bank : Set (Fin 2 → M → ℝ))
    (w : CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))
    (region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ)) (lo hi : ℝ) (hlo : 0<lo)
    (C : Matrix (Fin (count n)) (Fin (colors n)) ℝ)
    (seed : NativeBasicSeed D (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) b)
    (full : NativeDirectionalHeldFiber D Nmin f₀ t b g old bank w region lo hi C) :
    NativeBasicRankFiber D Nmin f₀ t b g old bank w region lo hi C := by
  obtain ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,choose⟩ := full
  unfold NativeBasicRankFiber
  intro raw base
  refine ⟨ρ,hρ,sf,hsf,θ,hθ,sw,hsw,prog,tubes,rows,K,O,d,ds,η,sites,copies,code,hcode,hdet,?_⟩
  have hsite (x : M) : (activeSiteNames d x).card ≤ siteColorBound (oldDegree n) := by
    simpa only [Fintype.card_fin] using colored_site_tsupport_card_le K d upperSiteColor sites.separate
      (fun j => (sites.layout.donor_incidence j).mpr) x
  intro δ hδ J hJ hbase
  obtain ⟨z,m,hm,cand,paid,initial,hprefix⟩ := choose δ hδ J hJ hbase
  have hrows := NativeDirectionalHeldWindow.withBasicRanks D raw
    (fun i => (hf i).add (finiteJetField_contMDiff D.atlas (D.jetCoordinates t) i))
    z m ρ sf θ d ds b g lo hi δ hlo C code seed hsite paid
  exact ⟨z,m,hm,cand,hrows,initial,hprefix⟩

/-- The absolute threshold combines the already elected material,
inertia, and named register fees before choosing the manifold or metric. -/
def nativeBasicRankThreshold : ℕ :=
  max nativeBasicTail (max (nativeCoefficientThreshold 35) (FundedInertia.fundedInertiaThreshold 35))

/-- Fubini takes the material point in the positive-measure intersection
of the inertia neighborhood and the named-register conull event.
The integer choice still follows the election of the actual flag sites
and detector. Its positive coupling is the one on which all previous
rank, inertia, direction and payment tests hold. -/
theorem NativeInventory.elect_basic_rank_directions
    (hn : nativeBasicRankThreshold ≤ n)
    (hd : Module.finrank ℝ E = n) (g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (f₀ : D.Inputs → M → ℝ) (hf : ∀ i, ContMDiff I 𝓘(ℝ,ℝ) ∞ (f₀ i)) (Nmin : Fin 2 → ℕ)
    (lo hi : ℝ) (hl : 0<lo)
    (W : Set (CharacterNumbers n (RemainingRegister n) (MasterRegister n) (Bank n))) (hW : IsOpen W)
    (hw : W.Nonempty) :
    let b := (Module.finBasis ℝ E).reindex (finCongr hd)
    ∃ C : Matrix (Fin (count n)) (Fin (colors n)) ℝ, CodeMinorsNonzero C ∧
      (∀ v, v ≠ 0 → 13 ≤ supportCard (C.mulVec v)) ∧
    ∃ old : Set (OldLine n → M → ℝ), old.Countable ∧
    ∃ bank : Set (Fin 2 → M → ℝ), bank.Countable ∧ BankCutoffLibrary (I := I) bank ∧
    ∃ w ∈ W, ∃ t : Fin (Module.finrank ℝ (FiniteJetParameters D.atlas D.Inputs)) → ℝ,
      NativeRewrittenSeed D 35 Nmin f₀ t b old bank w ∧
      NativeBasicSeed D (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) b ∧
      ∀ region : Set (Fin ((D.beforePulse+1)*colors n) → ℝ), 0 < volume region →
        NativeBasicRankFiber D Nmin f₀ t b g old bank w region lo hi C := by
  intro b
  have ha := (le_max_left _ _).trans hn
  have hb := (le_max_right _ _).trans hn
  have hnat : nativeCoefficientThreshold 35 ≤ n := (le_max_left _ _).trans hb
  have hinertia : FundedInertia.fundedInertiaThreshold 35 ≤ n := (le_max_right _ _).trans hb
  have h9 : 9 ≤ n := by dsimp only [nativeCoefficientThreshold] at hnat; omega
  let ord : Fin D.ordinaryCount ↪ D.Inputs := ordinaryInput D
  obtain ⟨O,hO,⟨v,hv⟩,hin⟩ := FundedInertia.funded_affine_inertia_open pos hinertia
    D.heldCount D.name ord D.atlas b hd f₀ hf
  let P := D.jetCoordinates ⁻¹' O
  let S := {t | NativeBasicSeed D (affineGlobalField D.atlas f₀ (D.jetCoordinates t)) b}
  have hP : 0 < volume P :=
    (hO.preimage D.jetCoordinates.continuous).measure_pos volume ⟨D.jetCoordinates.symm v,by simpa using hv⟩
  have hS := ae_nativeBasicSeed D ha f₀ hf b hd
  have hPS : 0 < volume (P ∩ S) := by
    apply pos_iff_ne_zero.mpr
    apply frequently_ae_mem_iff.mp
    exact (frequently_ae_mem_iff.mpr hP.ne').and_eventually hS
  obtain ⟨C,hC,dist,old,ho,bank,hbank,lib,w,hw',t,ht,seed,full⟩ :=
    D.elect_full_rank_rewritten 35 hnat hd g f₀ hf Nmin lo hi hl W hW hw (P ∩ S) hPS
  refine ⟨C,hC,dist,old,ho,bank,hbank,lib,w,hw',t,seed,ht.2,?_⟩
  intro region hreg
  have inertia := NativeFullRankFiber.addInertia D 35 Nmin f₀ t b g old bank w region lo hi hl C
    (hin (D.jetCoordinates t) ht.1) (full region hreg)
  have coupled := NativeFullInertiaFiber.coupled D 35 Nmin f₀ hf t b g old bank lib w region lo hi C inertia
  have exactHeld := NativeCoupledKernelFiber.exact_held D 35 Nmin f₀ hf t b g old bank w region lo hi C coupled
  have init := NativeExactHeldFiber.with_rewritten_direction D 35 h9 Nmin f₀ hf t b g old bank lib w
    region lo hi C seed exactHeld
  have direction := NativeRewrittenDirectionFiber.coupled D h9 Nmin f₀ hf t b g old bank lib w region lo hi hl C init
  exact NativeDirectionalHeldFiber.withBasicRanks D Nmin f₀ hf t b g old bank w region lo hi hl C ht.2 direction

#print axioms ae_nativeBasicSeed
#print axioms nativeBasicRankAt_of_solve
#print axioms NativeDirectionalHeldWindow.withBasicRanks
#print axioms NativeInventory.elect_basic_rank_directions

end CriticalEmbedding.Coefficients.FlagStarRows
