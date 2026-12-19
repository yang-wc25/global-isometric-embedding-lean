import CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
import CriticalEmbedding.Feedback.Neon2TwoScaleFourthAssembly
import CriticalEmbedding.Endpoint.PrimaryFeedbackAssembly
import CriticalEmbedding.Convergence.PhysicalQuarticComponents

/-!
# Zero-`Coefficients/` Room-Level Transport Primary Solver (`Neon2TransportRoomSolver`)

Connects the 8 verified zero-`Coefficients/` transport foundation modules (`Neon2ContinuumTransportMenu`,
`Neon2NeumannMeanRefinement`, `Neon2SubBallQuadrature`, `Neon2QuantitativeTransportBounds`,
`Neon2NormalizedHistoryBounds`, `Neon2TransportMenuJets`, `Neon2TransportPacketAssembly`,
`Neon2TransportPrimaryCore`) directly to the thin two-band adapter (`Neon2TwoBandTransportPrimaries`):

1. **Section 1 — Grade-Matched Normalized History & Universal-Box Membership**:
   - `normalizedCoefficients_get_eq_head`, `exists_normalizedCoefficients_gradeMatched_jet_bound`,
     and `exists_normalizeHistory_gradeMatched_bound`: upgrade the global `(1 + gap⁻¹)^S` history
     bounds to exact per-grade `(1 + gap⁻¹)^(positiveGrade ... t)` with ZERO bleed into lower
     grades (`positiveGrade = 0` ground vector is 100% independent of `gap`!).
   - `globalNativeTaylorMark_mem_compactMarkBox_weighted`: pairs `h_tr ^ j` with `(1 + gap⁻¹)^j`,
     proving that whenever `((d / b) * (1 + gap⁻¹)) ≤ 1`, EVERY transported `globalNativeTaylorMark`
     lies in ONE pure Stage-A `compactMarkBox` independent of `h` and `gap`!

2. **Section 2 — Multi-Sheet Resonance-Free Sub-Ball, Gap Absorption Cap & Open-Strata Pullback**:
   - `transport_gap_absorption_cap`: pure Stage-A amplitude cap `cap_gap ≤ 1` using ONLY
     `par.fine_width` (`par.β ≤ e / 8192`) discharging all six simultaneous transport inequalities
     for BOTH Band 0 (`d₀ = √(h^e)`) and Band 1 (`d₁ = √(h^(e + 2*par.β))`).
   - `exists_multiSheet_resonanceFree_subBall`: multi-sheet center selection `θ_* : ∀ j, V j`
     with uniform spectral floor `c_gap * a` across `ball z₀ t ×ˢ closedBall (θ_* j) ρ_sub`.
   - `subBall_openStrata_reserve_and_pullback`: pushes base open strata forward via
     `subBallProdSubtype θ_* ρ_sub` into W2's `exists_twoPartition_open_strata_nodes` and pulls
     elected Joint-LLL nodes back into base strata for `PositiveMomentRule` quadrature.

3. **Section 3 — Transported Mean `MaterialGridMeanData` Assembly**:
   - `weightedJetBound_to_meanObservationPrice` and
     `transport_stage0_materialGridMeanData_of_neumann_and_quadrature`: assembles a complete
     Stage-0 `MaterialGridMeanData` (`movement`, `remaining`, `paidPosition`, `paidError`, `jets`)
     from room `NormalMeanReading`s + `K`-step continuum Neumann residual + joint angular-spatial
     quadrature residual!

4. **Section 4 — Universal-Box `NativePacketBound`, `QuarticWeightPrices 0 0`, and `Stage0MarginPrices`**:
   - `univGrowingMenu_observed_native_bound`: pure Stage-A `NativePacketBound` transfer for
     `univGrowingMenu.material`.
   - `transport_quarticWeightPrices_stage0` (Band-0 `U`, `K = 1, L = 1`),
     `transport_stage0MarginPrices` (Band-1 `P₀`, `K = 1, L = 1, ε₀ = 1/80`),
     `transport_active_strain_sum_of_mode_bound`, and `exists_transport_margin_absorption_cap`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1600000

open Set Function Filter Metric MeasureTheory MvPolynomial Matrix Manifold
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology RealInnerProductSpace NNReal ENNReal Manifold ComplexOrder MatrixOrder

namespace CriticalEmbedding.Feedback.Neon2TransportRoomSolver

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Endpoint.GaussianPrimary
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.NewBatch06 CriticalEmbedding.Correction.Phase1
open CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Installation CriticalEmbedding.Installation.NativeAccelerationJets
open CriticalEmbedding.Feedback.Neon2SubBallQuadrature
open CriticalEmbedding.Feedback.Neon2QuantitativeTransportBounds
open CriticalEmbedding.Feedback.Neon2NormalizedHistoryBounds
open CriticalEmbedding.Feedback.Neon2TransportMenuJets
open CriticalEmbedding.Feedback.Neon2TransportPacketAssembly
open CriticalEmbedding.Feedback.Neon2TransportPrimaryCore
open CriticalEmbedding.Feedback.Neon2TwoScale

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

local notation "Pos" => {r : ℝ // 0 < r}
local notation "Key" => (ℕ ⊕ ℕ)

/-! ## Section 1: Grade-Matched Normalized History & Universal-Box Membership -/

section GradeMatchedHistory

/-- Every entry `t` of `normalizedCoefficients ... S` is literally equal to the head entry (`0`) of
`normalizedCoefficients ... (S - t.val)`! -/
theorem normalizedCoefficients_get_eq_head {«ι» ν κ : Type*} [Fintype «ι»] [Fintype ν] [Fintype κ]
    (Q : ℕ → (ν → MvPolynomial «ι» ℂ) → (κ → MvPolynomial «ι» ℂ))
    (R : Matrix ν κ ℂ) (L : Matrix (Fin 2) κ ℂ) (B : ν → ℂ)
    (m : ℝ) (U : Matrix «ι» (Fin 2) ℂ) (b : ℂ) (S : ℕ) (t : Fin (S + 1)) :
    (normalizedCoefficients Q R L B m U b S).get
        ⟨t.val, by rw [normalizedCoefficients_length]; exact t.isLt⟩ =
      (normalizedCoefficients Q R L B m U b (S - t.val)).get
        ⟨0, by rw [normalizedCoefficients_length]; exact Nat.succ_pos _⟩ := by
  have hHeadCongr {k₁ k₂ : ℕ} (hk : k₁ = k₂) :
      (normalizedCoefficients Q R L B m U b k₁).get
          ⟨0, by rw [normalizedCoefficients_length]; exact Nat.succ_pos _⟩ =
        (normalizedCoefficients Q R L B m U b k₂).get
          ⟨0, by rw [normalizedCoefficients_length]; exact Nat.succ_pos _⟩ := by
    subst hk; rfl
  induction S with
  | zero =>
    have ht0 : t.val = 0 := Nat.lt_one_iff.mp t.isLt
    have hLhs : (normalizedCoefficients Q R L B m U b 0).get
        ⟨t.val, by rw [normalizedCoefficients_length]; exact t.isLt⟩ =
        (normalizedCoefficients Q R L B m U b 0).get
        ⟨0, by rw [normalizedCoefficients_length]; exact Nat.succ_pos _⟩ := by
      congr 1; exact Fin.ext ht0
    exact hLhs.trans (hHeadCongr (by omega))
  | succ S ih =>
    rcases Nat.eq_zero_or_pos t.val with ht0 | htPos
    · have hLhs : (normalizedCoefficients Q R L B m U b (S + 1)).get
          ⟨t.val, by rw [normalizedCoefficients_length]; exact t.isLt⟩ =
          (normalizedCoefficients Q R L B m U b (S + 1)).get
          ⟨0, by rw [normalizedCoefficients_length]; exact Nat.succ_pos _⟩ := by
        congr 1; exact Fin.ext ht0
      exact hLhs.trans (hHeadCongr (by omega))
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero htPos.ne'
      have hkLt : k < S + 1 := by omega
      have hStep :
          (normalizedCoefficients Q R L B m U b (S + 1)).get
              ⟨t.val, by rw [normalizedCoefficients_length]; exact t.isLt⟩ =
            (normalizedCoefficients Q R L B m U b S).get
              ⟨k, by rw [normalizedCoefficients_length]; exact hkLt⟩ := by
        simp only [normalizedCoefficients, List.get_eq_getElem, hk, List.getElem_cons_succ]
      exact hStep.trans ((ih ⟨k, hkLt⟩).trans (hHeadCongr (by simp only [Fin.val_mk]; omega)))

/-- **Grade-Matched Parameter-Space Jet Bound for `normalizedCoefficients`**:
Upgrades `exists_normalizedCoefficients_jet_bound` so entry `t : Fin (S + 1)` carries exact factor
`(1 + gap⁻¹) ^ (S - t.val)` (matching `positiveGrade`!), with ZERO `(1 + gap⁻¹)^S` bleed into
lower grades (in particular, the ground term `t = S` is 100% independent of `gap`!). -/
theorem exists_normalizedCoefficients_gradeMatched_jet_bound {E_dom : Type*}
    [NormedAddCommGroup E_dom] [NormedSpace ℝ E_dom]
    (n : ℕ) (κ : Type*) [Fintype κ] (S K : ℕ)
    (M_Q M_R M_L M_B M_U M_dU c_U : ℝ)
    (hMQ : 0 ≤ M_Q) (hMR : 0 ≤ M_R) (hML : 0 ≤ M_L) (hMB : 0 ≤ M_B)
    (hMU : 0 ≤ M_U) (hMdU : 0 ≤ M_dU) (hcU : 0 < c_U) :
    ∃ C_histJet : ℝ, 1 ≤ C_histJet ∧
      ∀ {Ω Z : Set E_dom}, IsOpen Ω → Z ⊆ Ω →
      ∀ (w : Pos) (b : ℂ) (gap : ℝ), ‖b‖ ≤ 1 → 0 < gap → gap ≤ 1 →
      ∀ (Q : E_dom → ℕ → (Fin n → MvPolynomial (Fin n) ℂ) → (κ → MvPolynomial (Fin n) ℂ))
        (Q_cut : ∀ (k d : ℕ), E_dom → (Fin n → CutSpace n d) →L[ℝ] (κ → CutSpace n (k + d)))
        (R : E_dom → Matrix (Fin n) κ ℂ) (L : E_dom → Matrix (Fin 2) κ ℂ)
        (B : E_dom → Fin n → ℂ) (U : E_dom → Mat2Vec n),
        (∀ k, 1 ≤ k → k ≤ S + 2 → ∀ d ≤ 3 * S,
          JetBudget K w Ω Z (Q_cut k d) M_Q ∧
          ∀ x ∈ Ω, ∀ f : Fin n → MvPolynomial (Fin n) ℂ, RowDegree d f →
            RowDegree (k + d) (Q x k f) ∧
            ∀ a : κ, Q_cut k d x (fun l => polyCutVec d (f l)) a = polyCutVec (k + d) (Q x k f a)) →
        (∀ a l, JetBudget K w Ω Z (fun x => R x a l) M_R) →
        (∀ a l, JetBudget K w Ω Z (fun x => L x a l) M_L) →
        (∀ l, JetBudget K w Ω Z (fun x => B x l) M_B) →
        ContDiffOn ℝ ∞ U Ω →
        (∀ x ∈ Ω, (twoColumnGram (mat2OfVec (U x))).PosDef) →
        (∀ x ∈ Ω, ∀ v : EuclideanSpace ℂ (Fin 2),
          c_U * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ twoColumnGram (mat2OfVec (U x)) *ᵥ (fun j => v j)).re) →
        (∀ x ∈ Ω, ∀ u ≤ 3 * S + n, ∀ v ≤ 3 * S + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross (mat2OfVec (U x))) (gramDet (mat2OfVec (U x))) +
            ((v : ℝ) + 1) * spectralMinus (gramCross (mat2OfVec (U x))) (gramDet (mat2OfVec (U x)))|) →
        (∀ x ∈ Z, ‖U x‖ ≤ M_U) →
        (∀ j, 1 ≤ j → j ≤ K → ∀ x ∈ Z, (w : ℝ) ^ j * ‖iteratedFDeriv ℝ j U x‖ ≤ M_dU * gap) →
        let vs := fun x => normalizedCoefficients (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b S
        (∀ x ∈ Ω, GradedCoefficients (vs x)) ∧
        ∀ t : Fin (S + 1), ∀ a : Fin n,
          JetBudget K w Ω Z
            (fun x => polyCutVec (3 * S) (((vs x).get ⟨t.val, by rw [normalizedCoefficients_length]; exact t.isLt⟩) a))
            (C_histJet * (1 + gap⁻¹) ^ (S - t.val)) := by
  classical
  choose C_sub hCsub1 hSubSpec using fun j : Fin (S + 1) =>
    exists_normalizedCoefficients_jet_bound (E_dom := E_dom) n κ j.val K
      M_Q M_R M_L M_B M_U M_dU c_U hMQ hMR hML hMB hMU hMdU hcU
  -- Inclusion map `CutSpace n (3 * j) →L[ℝ] CutSpace n (3 * S)` with opNorm ≤ 1 (zero-padding)
  let liftCut (j : Fin (S + 1)) : CutSpace n (3 * j.val) →L[ℝ] CutSpace n (3 * S) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 (fun α : CutExp n (3 * S) =>
          if h : ∑ i : Fin n, (α.val i).val ≤ 3 * j.val then
            v ⟨fun i => ⟨(α.val i).val,
              Nat.lt_succ_of_le ((Finset.single_le_sum (fun l _ => Nat.zero_le (α.val l).val)
                (Finset.mem_univ i)).trans h)⟩, h⟩
          else 0)
        map_add' := fun u v => by
          apply PiLp.ext; intro α
          simp only [PiLp.add_apply]; split_ifs <;> simp
        map_smul' := fun c v => by
          apply PiLp.ext; intro α
          simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hLiftNorm (j : Fin (S + 1)) : ‖liftCut j‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    have hSq : ‖liftCut j v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      let emb : CutExp n (3 * j.val) → CutExp n (3 * S) := fun β =>
        ⟨fun i => ⟨(β.val i).val, by have := (β.val i).isLt; omega⟩, β.property.trans (by omega)⟩
      have hInj : Injective emb := fun a b hab => by
        apply Subtype.ext; funext i; apply Fin.ext
        exact congrArg (fun x : CutExp n (3 * S) => (x.val i).val) hab
      have hImg : ∑ α : CutExp n (3 * S), ‖liftCut j v α‖ ^ 2 =
          ∑ α ∈ Finset.univ.image emb, ‖liftCut j v α‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun α _ hNot => ?_
        have hNotLe : ¬ ∑ i : Fin n, (α.val i).val ≤ 3 * j.val := by
          intro hLe
          let β : CutExp n (3 * j.val) :=
            ⟨fun i => ⟨(α.val i).val,
              Nat.lt_succ_of_le ((Finset.single_le_sum (fun l _ => Nat.zero_le (α.val l).val)
                (Finset.mem_univ i)).trans hLe)⟩, hLe⟩
          have hEmbEq : emb β = α := by
            apply Subtype.ext; funext i; exact Fin.ext rfl
          exact hNot (Finset.mem_image.mpr ⟨β, Finset.mem_univ _, hEmbEq⟩)
        change ‖(if h : ∑ i : Fin n, (α.val i).val ≤ 3 * j.val then _ else (0 : ℂ))‖ ^ 2 = 0
        simp [hNotLe]
      rw [hImg, Finset.sum_image (fun a _ b _ h => hInj h)]
      refine le_of_eq (Finset.sum_congr rfl fun β _ => ?_)
      have hProp : ∑ i : Fin n, ((emb β).val i).val ≤ 3 * j.val := β.property
      dsimp only [liftCut, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
      rw [WithLp.ofLp_toLp]
      simp only [hProp, ↓reduceDIte]
      have hβEq : (⟨fun i => ⟨((emb β).val i).val,
          Nat.lt_succ_of_le ((Finset.single_le_sum (fun l _ => Nat.zero_le ((emb β).val l).val)
            (Finset.mem_univ i)).trans hProp)⟩, hProp⟩ : CutExp n (3 * j.val)) = β := by
        apply Subtype.ext; funext i; exact Fin.ext rfl
      rw [hβEq]
    nlinarith [norm_nonneg (liftCut j v), norm_nonneg v]
  have hLiftPoly (j : Fin (S + 1)) (p : MvPolynomial (Fin n) ℂ) (hp : p.totalDegree ≤ 3 * j.val) :
      liftCut j (polyCutVec (3 * j.val) p) = polyCutVec (3 * S) p := by
    apply PiLp.ext; intro α
    change (if h : ∑ i : Fin n, (α.val i).val ≤ 3 * j.val then
      p.coeff (cutExpToFinsupp (D₀ := 3 * j.val) ⟨fun i => ⟨(α.val i).val, _⟩, h⟩) else 0) =
      p.coeff (cutExpToFinsupp α)
    split_ifs with h
    · congr 1
    · symm
      by_contra hne
      have hMem : cutExpToFinsupp α ∈ p.support := Finsupp.mem_support_iff.mpr hne
      have hLe : (cutExpToFinsupp α).sum (fun _ k => k) ≤ p.totalDegree :=
        Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ k => k) hMem
      have hSumEq : (cutExpToFinsupp α).sum (fun _ k => k) = ∑ i : Fin n, (α.val i).val := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]; rfl
      rw [hSumEq] at hLe
      exact h (hLe.trans hp)
  obtain ⟨C_max, hCmax⟩ := (Set.finite_range C_sub).bddAbove
  let C_histJet : ℝ := max 1 ((2 : ℝ) ^ K * C_max)
  have hChist1 : 1 ≤ C_histJet := le_max_left _ _
  refine ⟨C_histJet, hChist1, ?_⟩
  intro Ω Z opΩ hZ w b gap hb hgap hgap1 Q Q_cut R L B U hQ hR hL hB hUs hGpd hGlow hFloor hUn hUd vs
  have hTop := hSubSpec ⟨S, Nat.lt_succ_self S⟩ opΩ hZ w b gap hb hgap hgap1 Q Q_cut R L B U
    hQ hR hL hB hUs hGpd hGlow hFloor hUn hUd S le_rfl
  refine ⟨hTop.1, fun t a => ?_⟩
  let jIdx : Fin (S + 1) := ⟨S - t.val, by omega⟩
  have hSub := hSubSpec jIdx opΩ hZ w b gap hb hgap hgap1 Q Q_cut R L B U
    (fun k hk1 hk2 d hd => hQ k hk1 (by omega) d (by omega))
    hR hL hB hUs hGpd hGlow
    (fun x hx u hu v hv => hFloor x hx u (by omega) v (by omega))
    hUn hUd jIdx.val le_rfl
  have hJet0 := hSub.2 ⟨0, Nat.succ_pos _⟩ a
  have hEqFun : EqOn
      (fun x => liftCut jIdx (polyCutVec (3 * jIdx.val)
        (((normalizedCoefficients (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b jIdx.val).get
          ⟨0, by rw [normalizedCoefficients_length]; exact Nat.succ_pos _⟩) a)))
      (fun x => polyCutVec (3 * S)
        (((vs x).get ⟨t.val, by rw [normalizedCoefficients_length]; exact t.isLt⟩) a)) Ω := by
    intro x hx
    have hGr := hSub.1 x hx
    have hDeg : (((normalizedCoefficients (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b jIdx.val).get
        ⟨0, by rw [normalizedCoefficients_length]; exact Nat.succ_pos _⟩) a).totalDegree ≤ 3 * jIdx.val := by
      have hHeadDeg : ∀ (l : List (Fin n → MvPolynomial (Fin n) ℂ)) (m : ℕ),
          GradedCoefficients l → l.length = m + 1 → ∀ (h0 : 0 < l.length),
            (l.get ⟨0, h0⟩ a).totalDegree ≤ 3 * m := by
        intro l m hG hL0 h0
        cases l with
        | nil => simp at hL0
        | cons hd tl =>
          have hTl : tl.length = m := by simp at hL0; exact hL0
          have hRow : RowDegree (3 * tl.length) hd := hG.1
          rw [hTl] at hRow
          exact hRow a
      exact hHeadDeg _ jIdx.val hGr (normalizedCoefficients_length _ _ _ _ _ _ _ _) _
    change (liftCut jIdx) (polyCutVec (3 * jIdx.val)
      (((normalizedCoefficients (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b jIdx.val).get
        ⟨0, by rw [normalizedCoefficients_length]; exact Nat.succ_pos _⟩) a)) = _
    rw [hLiftPoly jIdx _ hDeg]
    exact congrArg (fun f => polyCutVec (3 * S) (f a))
      (normalizedCoefficients_get_eq_head (Q x) (R x) (L x) (B x) 1 (mat2OfVec (U x)) b S t).symm
  have hLiftBudget : JetBudget K w Ω Z (fun _ : E_dom => liftCut jIdx) 1 := by
    refine ⟨contDiffOn_const, zero_le_one, fun k _ x _ => ?_⟩
    cases k with
    | zero => simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hLiftNorm jIdx
    | succ k' => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k')]
  have hApplied := jetBudget_congr opΩ hZ
    (jetBudget_clm_apply opΩ hZ hLiftBudget hJet0) hEqFun
  have hBoundLe : (2 : ℝ) ^ K * 1 * (C_sub jIdx * (1 + gap⁻¹) ^ jIdx.val) ≤
      C_histJet * (1 + gap⁻¹) ^ (S - t.val) := by
    have hC : (2 : ℝ) ^ K * C_sub jIdx ≤ C_histJet :=
      (mul_le_mul_of_nonneg_left (hCmax ⟨jIdx, rfl⟩) (by positivity)).trans (le_max_right _ _)
    have hGapNN : 0 ≤ (1 + gap⁻¹) ^ (S - t.val) := by positivity
    calc
      (2 : ℝ) ^ K * 1 * (C_sub jIdx * (1 + gap⁻¹) ^ jIdx.val)
          = ((2 : ℝ) ^ K * C_sub jIdx) * (1 + gap⁻¹) ^ (S - t.val) := by dsimp only [jIdx]; ring
      _ ≤ C_histJet * (1 + gap⁻¹) ^ (S - t.val) := mul_le_mul_of_nonneg_right hC hGapNN
  exact ⟨hApplied.1, by positivity, fun j hj x hx => (hApplied.2.2 j hj x hx).trans hBoundLe⟩

/-- **Grade-Matched Pointwise Bound for `normalizeHistory (b : ℂ) (transportCoefficients ... S)`**:
Entry `t` carries exact factor `(1 + gap⁻¹) ^ (positiveGrade normH t)`! -/
theorem exists_normalizeHistory_gradeMatched_bound (n : ℕ) (κ : Type*) [Fintype κ]
    (S : ℕ) (M_H M_car M_dir M_con M_R M_L M_B M_U c_U : ℝ)
    (hMH : 0 ≤ M_H) (hMcar : 0 ≤ M_car) (hMdir : 0 ≤ M_dir) (hMcon : 0 ≤ M_con)
    (hMR : 0 ≤ M_R) (hML : 0 ≤ M_L) (hMB : 0 ≤ M_B) (hMU : 0 ≤ M_U) (hcU : 0 < c_U) :
    ∃ C_hist : ℝ, 1 ≤ C_hist ∧
      ∀ (H : Matrix (Fin n) (Fin n) ℂ), (∀ i j, ‖H i j‖ ≤ M_H) →
      ∀ (z : E n) (b : ℝ), 0 < b → b ≤ 1 →
      ∀ (car con : E n → Matrix κ (Fin n) ℂ) (dir : Fin n → E n → Matrix κ (Fin n) ℂ),
        (∀ a l, ContDiffAt ℝ ∞ (fun y => car y a l) z) →
        (∀ a l, ∀ j ≤ S + 1, b ^ j * ‖iteratedFDeriv ℝ (j + 1) (fun y => car y a l) z‖ ≤ M_car) →
        (∀ i a l, ∀ j ≤ S + 1, b ^ j * ‖iteratedFDeriv ℝ j (fun y => dir i y a l) z‖ ≤ M_dir) →
        (∀ a l, ∀ j ≤ S, b ^ j * ‖iteratedFDeriv ℝ j (fun y => con y a l) z‖ ≤ M_con) →
      ∀ (M : Matrix κ (Fin n) ℂ) (R : Matrix (Fin n) κ ℂ) (L : Matrix (Fin 2) κ ℂ)
        (B : Fin n → ℂ) (U : Matrix (Fin n) (Fin 2) ℂ) (gap : ℝ),
        (∀ a l, ‖R a l‖ ≤ M_R) →
        (∀ a l, ‖L a l‖ ≤ M_L) →
        (∀ l, ‖B l‖ ≤ M_B) →
        ‖vecOfMat2 U‖ ≤ M_U →
        (twoColumnGram U).PosDef →
        (∀ v : EuclideanSpace ℂ (Fin 2),
          c_U * ‖v‖ ^ 2 ≤ (star (fun j => v j) ⬝ᵥ twoColumnGram U *ᵥ (fun j => v j)).re) →
        0 < gap →
        (∀ u ≤ 3 * S + n, ∀ v ≤ 3 * S + n,
          gap ≤ |((u : ℝ) + 1) * spectralPlus (gramCross U) (gramDet U) +
            ((v : ℝ) + 1) * spectralMinus (gramCross U) (gramDet U)|) →
        let P := stressOperators 1 H z car con dir
        let vs := transportCoefficients P M L B 1 U S R
        let normH := normalizeHistory (b : ℂ) vs
        normH.length = S + 1 ∧
        ∀ t : Fin normH.length, ∀ a : Fin n,
          (normH.get t a).totalDegree ≤ 3 * S ∧
          polyCutNorm (3 * S) (normH.get t a) ≤ C_hist * (1 + gap⁻¹) ^ (positiveGrade normH t) := by
  classical
  choose C_sub hCsub1 hSubSpec using fun j : Fin (S + 1) =>
    exists_normalizeHistory_transportCoefficients_bound n κ j.val
      M_H M_car M_dir M_con M_R M_L M_B M_U c_U hMH hMcar hMdir hMcon hMR hML hMB hMU hcU
  obtain ⟨C_max, hCmax⟩ := (Set.finite_range C_sub).bddAbove
  let C_box : ℝ := max 1 (Fintype.card (CutExp n (3 * S)) : ℝ)
  let C_hist : ℝ := C_box * max 1 C_max
  have hCbox1 : 1 ≤ C_box := le_max_left _ _
  have hChist1 : 1 ≤ C_hist := one_le_mul_of_one_le_of_one_le hCbox1 (le_max_left _ _)
  refine ⟨C_hist, hChist1, ?_⟩
  intro H hH z b hb hb1 car con dir hCarSm hCar hDir hCon M R L B U gap
    hR hL hB hUnorm hGram hLow hgap hFloor P vs normH
  have hLenS : normH.length = S + 1 := by simp [normH, vs]
  refine ⟨hLenS, fun t a => ?_⟩
  have hScale : ∀ (k : ℕ) (c : ℂ) (f : Fin n → MvPolynomial (Fin n) ℂ), P k (c • f) = c • P k f := by
    intro k c f
    have hPA (M₀ : Matrix κ (Fin n) (MvPolynomial (Fin n) ℂ)) :
        polyApply M₀ (c • f) = c • polyApply M₀ f := by
      funext r
      simp only [polyApply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_C_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    cases k with
    | zero => exact hPA _
    | succ k' =>
      cases k' with
      | zero =>
        have hPd (i : Fin n) : (fun j => pderiv i ((c • f) j)) = c • (fun j => pderiv i (f j)) := by
          funext j; simp only [Pi.smul_apply, smul_eq_C_mul, pderiv_C_mul]
        dsimp only [P, stressOperators, firstStress]
        simp_rw [hPd]
        have hSumEq : (∑ i : Fin n, (Real.sqrt 2 : ℂ) • polyApply (constMatrix (dir i z)) (c • fun j => pderiv i (f j))) =
            ∑ i : Fin n, (Real.sqrt 2 : ℂ) • (c • polyApply (constMatrix (dir i z)) (fun j => pderiv i (f j))) :=
          Finset.sum_congr rfl fun i _ => congrArg ((Real.sqrt 2 : ℂ) • ·) (hPA _)
        rw [hPA, hSumEq]
        funext r
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul, smul_eq_mul,
          Finset.mul_sum, mul_add]
        congr 1
        · exact Finset.sum_congr rfl fun i _ => by ring
        · exact Finset.sum_congr rfl fun i _ => by ring
      | succ r =>
        have hEnv (i : Fin n) :
            (fun j => PrimaryGaussianTransport.envelopeRow 1 H i ((c • f) j)) =
              c • (fun j => PrimaryGaussianTransport.envelopeRow 1 H i (f j)) := by
          funext j
          simp only [PrimaryGaussianTransport.envelopeRow, Pi.smul_apply, smul_eq_C_mul, pderiv_C_mul]
          ring
        dsimp only [P, stressOperators, higherStress]
        simp_rw [hEnv]
        have hSumEq : (∑ x : Fin n, polyApply (matrixTaylor 1 (dir x) z (r + 1))
              (c • fun j => PrimaryGaussianTransport.envelopeRow 1 H x (f j))) =
            ∑ x : Fin n, c • polyApply (matrixTaylor 1 (dir x) z (r + 1))
              (fun j => PrimaryGaussianTransport.envelopeRow 1 H x (f j)) :=
          Finset.sum_congr rfl fun x _ => hPA _
        rw [hPA, hPA, hSumEq, ← Finset.smul_sum, ← smul_add, ← smul_add]
  have htLt : t.val < S + 1 := hLenS ▸ t.isLt
  let gIdx : Fin (S + 1) := ⟨S - t.val, by omega⟩
  have hGradeEq : positiveGrade normH t = gIdx.val := by
    dsimp only [positiveGrade, gIdx]; omega
  have hSub := hSubSpec gIdx H hH z b hb hb1 car con dir hCarSm
    (fun a' l' j hj => hCar a' l' j (by omega))
    (fun i' a' l' j hj => hDir i' a' l' j (by omega))
    (fun a' l' j hj => hCon a' l' j (by omega))
    M R L B U gap hR hL hB hUnorm hGram hLow hgap
    (fun u hu v hv => hFloor u (by omega) v (by omega))
  let normG := normalizeHistory (b : ℂ) (transportCoefficients P M L B 1 U gIdx.val R)
  have hEqRawS : normalizedCoefficients (normalizedOperator (b : ℂ) P) R L B 1 U (b : ℂ) S = normH :=
    normalizedCoefficients_eq_raw P hScale R M L B 1 U (b : ℂ) S
  have hEqRawG : normalizedCoefficients (normalizedOperator (b : ℂ) P) R L B 1 U (b : ℂ) gIdx.val = normG :=
    normalizedCoefficients_eq_raw P hScale R M L B 1 U (b : ℂ) gIdx.val
  have hElemEq : normH.get t = normG.get ⟨0, by rw [hSub.1]; exact Nat.succ_pos _⟩ := by
    have hListGet : ∀ {α : Type} {l₁ l₂ : List α} (h : l₁ = l₂) (i : Fin l₁.length),
        l₁.get i = l₂.get (Fin.cast (congrArg List.length h) i) := by
      intro _ _ _ h i; subst h; rfl
    have h1 := hListGet hEqRawS.symm t
    have h2 := normalizedCoefficients_get_eq_head (normalizedOperator (b : ℂ) P) R L B 1 U (b : ℂ) S
      ⟨t.val, by omega⟩
    have h3 := hListGet hEqRawG ⟨0, by rw [normalizedCoefficients_length]; exact Nat.succ_pos _⟩
    exact h1.trans (h2.trans h3)
  have hG0 := hSub.2 ⟨0, by rw [hSub.1]; exact Nat.succ_pos _⟩ a
  rw [hElemEq, hGradeEq]
  have hDegLe : 3 * gIdx.val ≤ 3 * S := by omega
  refine ⟨hG0.1.trans hDegLe, ?_⟩
  have hMono := polyCutNorm_mono_le hDegLe hG0.1
  have hC1 : (Fintype.card (CutExp n (3 * S)) : ℝ) ≤ C_box := le_max_right _ _
  have hC2 : C_sub gIdx ≤ max 1 C_max := (hCmax ⟨gIdx, rfl⟩).trans (le_max_right _ _)
  calc
    polyCutNorm (3 * S) (normG.get ⟨0, _⟩ a)
        ≤ (Fintype.card (CutExp n (3 * S)) : ℝ) * polyCutNorm (3 * gIdx.val) (normG.get ⟨0, _⟩ a) := hMono
    _ ≤ C_box * (C_sub gIdx * (1 + gap⁻¹) ^ gIdx.val) :=
        mul_le_mul hC1 hG0.2 (polyCutNorm_nonneg _ _) (by positivity)
    _ ≤ C_box * (max 1 C_max * (1 + gap⁻¹) ^ gIdx.val) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC2 (by positivity)) (by positivity)
    _ = C_hist * (1 + gap⁻¹) ^ gIdx.val := by dsimp only [C_hist]; ring

/-- **Grade-Weighted `globalNativeTaylorMark` Universal-Box Membership**:
Pairs `h ^ (grade u.1.1)` directly with `nativeTaylorCoefficient ... u a` so that when
`((d / b) * (1 + gap⁻¹)) ≤ 1`, EVERY transported `globalNativeTaylorMark` lies inside ONE pure
Stage-A `compactMarkBox` completely independent of `h` and `gap`! -/
theorem globalNativeTaylorMark_mem_compactMarkBox_weighted
    {n : ℕ} {J P : Type*} [Fintype J]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (q dDeg : ℕ) {K Ω : Set P} (T : NativeMaterialBuffer K Ω)
    (rows : J → Fin (criticalDim n) → P × E n → MvPolynomial (Fin n) ℂ)
    (z : P → E n) (grade : J → ℕ)
    (buf weight : P → ℝ) (ξ : P → StrongDual ℝ (E n)) (H : P → Matrix (Fin n) (Fin n) ℂ)
    (M_wt M_H c_pd M_ξ M_coeff : ℝ)
    (_hMwt : 0 ≤ M_wt) (hMH : 0 ≤ M_H) (_hMξ : 0 ≤ M_ξ) (hMc : 0 ≤ M_coeff)
    (h : ℝ) (hh : |h| ≤ 1) (p : P) (hp : p ∈ K)
    (hBuf : |buf p| ≤ 1) (hWt : |weight p| ≤ M_wt) (hSymm : (H p).transpose = H p)
    (hHX : (WithLp.toLp 2 (fun q : Fin n × Fin n => H p q.1 q.2), ξ p) ∈ compactHessXi n M_H c_pd M_ξ)
    (hWeightedCoeff : ∀ u : NativeFrozenSlot J n dDeg q, ∀ a : Fin (criticalDim n),
      |h ^ (grade u.1.1)| * ‖nativeTaylorCoefficient q dDeg rows z p u a‖ ≤ M_coeff) :
    let m := globalNativeTaylorMark q dDeg T rows z grade buf weight ξ H (h, p)
    polynomialMarkToParam m ∈
      compactMarkBox (Fin (Fintype.card (NativeFrozenSlot J n dDeg q))) n
        1 M_wt M_ξ M_H c_pd M_H (Real.sqrt (criticalDim n : ℝ) * M_coeff) := by
  intro m
  have hpBody : p ∈ T.body := T.includes hp
  have hExt (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (f : P → V) :
      T.extend f p = f p := (T.extend_germ f hpBody).self_of_nhds
  let M_raw : ℝ := ∑ u : NativeFrozenSlot J n dDeg q, ∑ a : Fin (criticalDim n),
    ‖nativeTaylorCoefficient q dDeg rows z p u a‖
  have hMrawNN : 0 ≤ M_raw :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hRawBd (u : NativeFrozenSlot J n dDeg q) (a : Fin (criticalDim n)) :
      ‖nativeTaylorCoefficient q dDeg rows z p u a‖ ≤ M_raw :=
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ u))
  have hBase := globalNativeTaylorMark_mem_compactMarkBox q dDeg T
    rows z grade buf weight ξ H M_wt M_H c_pd M_ξ M_raw _hMwt hMH _hMξ hMrawNN
    h hh p hp hBuf hWt hSymm hHX hRawBd
  have hCoeffPart (im : Bool) :
      ‖if im then m.imagCoeff else m.realCoeff‖ ≤ Real.sqrt (criticalDim n : ℝ) * M_coeff := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro u
    let v := (Fintype.equivFin (NativeFrozenSlot J n dDeg q)).symm u
    have hRead (a : Fin (criticalDim n)) :
        |h ^ (grade v.1.1)| * ‖channelRead im (nativeTaylorCoefficient q dDeg rows z p v a)‖ ≤ M_coeff := by
      cases im
      · exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)).trans
          (hWeightedCoeff v a)
      · exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)).trans
          (hWeightedCoeff v a)
    have hVecSq : (|h ^ (grade v.1.1)| * ‖WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
        channelRead im (nativeTaylorCoefficient q dDeg rows z p v a))‖) ^ 2 ≤
        (Real.sqrt (criticalDim n : ℝ) * M_coeff) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      calc
        ∑ a : Fin (criticalDim n), |h ^ (grade v.1.1)| ^ 2 *
            ‖channelRead im (nativeTaylorCoefficient q dDeg rows z p v a)‖ ^ 2
            = ∑ a : Fin (criticalDim n), (|h ^ (grade v.1.1)| *
                ‖channelRead im (nativeTaylorCoefficient q dDeg rows z p v a)‖) ^ 2 :=
              Finset.sum_congr rfl fun a _ => by ring
        _ ≤ ∑ _a : Fin (criticalDim n), M_coeff ^ 2 :=
              Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (by positivity) (hRead a) 2
        _ = (criticalDim n : ℝ) * M_coeff ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hVec : |h ^ (grade v.1.1)| * ‖WithLp.toLp 2 (fun a : Fin (criticalDim n) =>
        channelRead im (nativeTaylorCoefficient q dDeg rows z p v a))‖ ≤
        Real.sqrt (criticalDim n : ℝ) * M_coeff := by
      nlinarith [mul_nonneg (abs_nonneg (h ^ (grade v.1.1))) (norm_nonneg (WithLp.toLp 2
        (fun a : Fin (criticalDim n) => channelRead im (nativeTaylorCoefficient q dDeg rows z p v a)))),
        mul_nonneg (Real.sqrt_nonneg (criticalDim n : ℝ)) hMc]
    cases im <;>
    · change ‖h ^ (grade v.1.1) • T.extend (fun m' => (WithLp.toLp 2
        (fun a : Fin (criticalDim n) => channelRead _ (nativeTaylorCoefficient q dDeg rows z m' v a)) :
          E (criticalDim n))) p‖ ≤ _
      rw [hExt (E (criticalDim n)), norm_smul, Real.norm_eq_abs]
      exact hVec
  exact ⟨hBase.1, hBase.2.1,
    ⟨by simpa only [polynomialMarkToParam, mem_closedBall, dist_zero_right, Bool.false_eq_true, ↓reduceIte] using hCoeffPart false,
     by simpa only [polynomialMarkToParam, mem_closedBall, dist_zero_right, ↓reduceIte] using hCoeffPart true⟩⟩

end GradeMatchedHistory

/-! ## Section 2: Multi-Sheet Resonance-Free Sub-Ball, Gap Absorption Cap & Open-Strata Pullback -/

section MultiSheetSubBall

private theorem mk_rpow_absorb_cap (C α : ℝ) (hα : 0 < α) :
    ∃ c : Pos, (c : ℝ) ≤ 1 ∧ ∀ h : ℝ, 0 < h → h ≤ (c : ℝ) → C * h ^ α ≤ 1 := by
  let B : ℝ := max 1 C
  have hB1 : 1 ≤ B := le_max_left 1 C
  have hBpos : 0 < B := zero_lt_one.trans_le hB1
  let cv : ℝ := B⁻¹ ^ (α⁻¹)
  have hcvPos : 0 < cv := Real.rpow_pos_of_pos (inv_pos.mpr hBpos) _
  have hcv1 : cv ≤ 1 :=
    Real.rpow_le_one (inv_nonneg.mpr hBpos.le) (inv_le_one_of_one_le₀ hB1) (inv_nonneg.mpr hα.le)
  refine ⟨⟨cv, hcvPos⟩, hcv1, fun h hh hle => ?_⟩
  have hPow : h ^ α ≤ B⁻¹ := by
    calc
      h ^ α ≤ cv ^ α := Real.rpow_le_rpow hh.le hle hα.le
      _ = (B⁻¹) ^ (α⁻¹ * α) := by dsimp only [cv]; rw [← Real.rpow_mul (inv_nonneg.mpr hBpos.le)]
      _ = B⁻¹ := by rw [inv_mul_cancel₀ hα.ne', Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right (le_max_right 1 C) (Real.rpow_nonneg hh.le _)).trans
    ((mul_le_mul_of_nonneg_left hPow hBpos.le).trans_eq (mul_inv_cancel₀ hBpos.ne'))

/-- **Unified Two-Band Transport Gap-Absorption & Order Reserve Cap**:
Using ONLY `par.fine_width` (`2 * par.β ≤ blockExponent stage / 4096`), delivers Stage-A orders
`(S_ord, Q_ord, N_cut)` and ONE Stage-A amplitude cap `cap_gap ≤ 1` simultaneously discharging:
1. `0 < gap ∧ gap ≤ 1` (`gap = c_gap * (r / 2) * h ^ par.β`),
2. `C_z * (b / (2 * t_big)) ≤ gap` (spatial `k ≥ 1` derivatives of `U` stay `≤ M_dU * gap`!),
3. `((d : ℝ) / b) * (1 + gap⁻¹) ≤ 1` (grade-weighted universal `compactMarkBox`, ZERO `gap⁻¹` blowup!),
4. `C_hist * (d : ℝ) ^ 2 * (((d : ℝ) / b) * (1 + gap⁻¹)) ^ S_ord ≤ h ^ (2 : ℝ)` (`linearStrain` `h^2`!),
5. `((d : ℝ) / b) ^ (Q_ord + 1) ≤ ((d : ℝ) / b) ^ S_ord * (d : ℝ) ^ 2`,
6. `(h ^ par.β) ^ (N_cut + 1) ≤ ((d : ℝ) / b) ^ S_ord`!
Valid identically for BOTH Band 0 (`d = √(h^e)`) and Band 1 (`d = √(h^(e + 2*par.β))`). -/
theorem transport_gap_absorption_cap (n stage m : ℕ) (par : PhysicalFeedbackParameters n stage)
    (r c_gap C_z C_hist : ℝ) (hr : 0 < r) (hcg : 0 < c_gap) (hCz : 0 ≤ C_z) (hCh : 0 ≤ C_hist) :
    let e := blockExponent stage
    let S_ord : ℕ := Nat.ceil ((5120 : ℝ) / e) + 1
    let Q_ord : ℕ := S_ord + Nat.ceil ((1280 : ℝ) * (e + 2 * par.β) / e) + m + 2
    let N_cut : ℕ := Nat.ceil (((S_ord : ℝ) * (e / 640 + par.β)) / par.β) + 1
    m + 1 ≤ Q_ord ∧
    ∃ cap_gap : Pos, (cap_gap : ℝ) ≤ 1 ∧
      ∀ (h : ℝ), 0 < h → h ≤ (cap_gap : ℝ) →
      ∀ (d : Pos), Real.sqrt (h ^ (e + 2 * par.β)) ≤ (d : ℝ) → (d : ℝ) ≤ Real.sqrt (h ^ e) →
      ∀ (b t_big : Pos),
        (b : ℝ) = (33 / 128 : ℝ) * h ^ (e / 2 - e / 640) →
        (t_big : ℝ) = (33 : ℝ) * h ^ (e / 2 - e / 512) →
        let a : ℝ := (r / 2) * h ^ par.β
        let gap : ℝ := c_gap * a
        0 < gap ∧ gap ≤ 1 ∧
        (d : ℝ) ≤ (b : ℝ) ∧ (b : ℝ) ≤ 1 ∧
        C_z * ((b : ℝ) / (2 * (t_big : ℝ))) ≤ gap ∧
        ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹) ≤ 1 ∧
        C_hist * (d : ℝ) ^ 2 * (((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)) ^ S_ord ≤ h ^ (2 : ℝ) ∧
        ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord * (d : ℝ) ^ 2 ∧
        (h ^ par.β) ^ (N_cut + 1) ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord := by
  intro e S_ord Q_ord N_cut
  have hePos : 0 < e := blockExponent_pos stage
  have hβPos : 0 < par.β := par.beta_pos
  have hβLe : par.β ≤ e / 8192 := by
    have hfw := par.fine_width
    dsimp only [e]; linarith only [hfw]
  have hmQ : m + 1 ≤ Q_ord := by dsimp only [Q_ord]; omega
  let c₀ : ℝ := c_gap * (r / 2)
  have hc₀Pos : 0 < c₀ := by dsimp only [c₀]; positivity
  have hExpZ : e / 5120 ≤ e / 2560 - par.β := by linarith only [hβLe, hePos]
  have hExpD : e / 1280 ≤ e / 640 - par.β := by linarith only [hβLe, hePos]
  obtain ⟨c1, hc1, hC1⟩ := mk_rpow_absorb_cap c₀ par.β hβPos
  obtain ⟨c2, hc2, hC2⟩ := mk_rpow_absorb_cap (C_z / (256 * c₀)) (e / 5120) (by positivity)
  obtain ⟨c3, hc3, hC3⟩ := mk_rpow_absorb_cap ((128 / 33 : ℝ) * (2 / c₀)) (e / 5120) (by positivity)
  obtain ⟨c4, hc4, hC4⟩ := mk_rpow_absorb_cap (max 1 C_hist) (1 : ℝ) zero_lt_one
  obtain ⟨c5, hc5, hC5⟩ := mk_rpow_absorb_cap (128 / 33 : ℝ) (e / 1280) (by positivity)
  let capV : ℝ := min (min c1 c2) (min (min c3 c4) c5)
  have hcapPos : 0 < capV := by
    dsimp only [capV]
    exact lt_min (lt_min c1.property c2.property) (lt_min (lt_min c3.property c4.property) c5.property)
  have hcap1 : capV ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans hc1)
  refine ⟨hmQ, ⟨capV, hcapPos⟩, hcap1, fun h hh hle d hdLo hdHi b t_big hb ht_big => ?_⟩
  intro a gap
  have hh1 : h ≤ 1 := hle.trans hcap1
  have hle1 : h ≤ c1 := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle2 : h ≤ c2 := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle3 : h ≤ c3 := hle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hle4 : h ≤ c4 := hle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hle5 : h ≤ c5 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hGapEq : gap = c₀ * h ^ par.β := by dsimp only [gap, a, c₀]; ring
  have hGapPos : 0 < gap := by rw [hGapEq]; positivity
  have hGap1 : gap ≤ 1 := by rw [hGapEq]; exact hC1 h hh hle1
  have hSqrtLe : (d : ℝ) ≤ h ^ (e / 2) := by
    calc
      (d : ℝ) ≤ Real.sqrt (h ^ e) := hdHi
      _ = (h ^ e) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ = h ^ (e / 2) := by rw [← Real.rpow_mul hh.le]; congr 1; ring
  have hSqrtGe : h ^ (e / 2 + par.β) ≤ (d : ℝ) := by
    calc
      h ^ (e / 2 + par.β) = (h ^ (e + 2 * par.β)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul hh.le]; congr 1; ring
      _ = Real.sqrt (h ^ (e + 2 * par.β)) := (Real.sqrt_eq_rpow _).symm
      _ ≤ (d : ℝ) := hdLo
  have hB1 : (b : ℝ) ≤ 1 := by
    rw [hb]
    have hExpNN : 0 ≤ e / 2 - e / 640 := by linarith only [hePos]
    have hP1 : h ^ (e / 2 - e / 640) ≤ 1 := Real.rpow_le_one hh.le hh1 hExpNN
    linarith only [hP1]
  have hRatioHi : (d : ℝ) / (b : ℝ) ≤ (128 / 33 : ℝ) * h ^ (e / 640) := by
    rw [hb]
    have hSplit : h ^ (e / 2) / ((33 / 128 : ℝ) * h ^ (e / 2 - e / 640)) =
        (128 / 33 : ℝ) * h ^ (e / 640) := by
      have hSub : h ^ (e / 2) = h ^ (e / 640) * h ^ (e / 2 - e / 640) := by
        rw [← Real.rpow_add hh]; congr 1; ring
      rw [hSub]
      field_simp [(Real.rpow_pos_of_pos hh (e / 2 - e / 640)).ne']
    exact (div_le_div_of_nonneg_right hSqrtLe (by positivity)).trans_eq hSplit
  have hRatioHalf : (d : ℝ) / (b : ℝ) ≤ h ^ (e / 1280) := by
    have hC := hC5 h hh hle5
    have hSplit : h ^ (e / 640) = h ^ (e / 1280) * h ^ (e / 1280) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    calc
      (d : ℝ) / (b : ℝ) ≤ (128 / 33 : ℝ) * h ^ (e / 640) := hRatioHi
      _ = ((128 / 33 : ℝ) * h ^ (e / 1280)) * h ^ (e / 1280) := by rw [hSplit]; ring
      _ ≤ 1 * h ^ (e / 1280) := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hh.le _)
      _ = h ^ (e / 1280) := one_mul _
  have hDB : (d : ℝ) ≤ (b : ℝ) := by
    have h1 : (d : ℝ) / (b : ℝ) ≤ 1 :=
      hRatioHalf.trans (Real.rpow_le_one hh.le hh1 (by positivity))
    exact (div_le_one b.property).mp h1
  have hSpatial : C_z * ((b : ℝ) / (2 * (t_big : ℝ))) ≤ gap := by
    have hBtEq : (b : ℝ) / (2 * (t_big : ℝ)) = (1 / 256 : ℝ) * h ^ (e / 2560) := by
      rw [hb, ht_big]
      have hSub : h ^ (e / 2 - e / 640) = h ^ (e / 2560) * h ^ (e / 2 - e / 512) := by
        rw [← Real.rpow_add hh]; congr 1; ring
      rw [hSub]
      field_simp [(Real.rpow_pos_of_pos hh (e / 2 - e / 512)).ne']
      ring
    rw [hBtEq, hGapEq]
    have hPow : h ^ (e / 2560) = h ^ (e / 2560 - par.β) * h ^ par.β := by
      rw [← Real.rpow_add hh]; congr 1; ring
    have hLe5120 : h ^ (e / 2560 - par.β) ≤ h ^ (e / 5120) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 hExpZ
    have hC := hC2 h hh hle2
    have hCzMul : C_z * (1 / 256 : ℝ) * h ^ (e / 5120) ≤ c₀ := by
      have h1 : C_z / (256 * c₀) * h ^ (e / 5120) ≤ 1 := hC
      have h2 := mul_le_mul_of_nonneg_right h1 hc₀Pos.le
      rw [one_mul] at h2
      have hEq : C_z / (256 * c₀) * h ^ (e / 5120) * c₀ = C_z * (1 / 256 : ℝ) * h ^ (e / 5120) := by
        field_simp [hc₀Pos.ne']
      linarith only [h2, hEq]
    calc
      C_z * ((1 / 256 : ℝ) * h ^ (e / 2560))
          = (C_z * (1 / 256 : ℝ) * h ^ (e / 2560 - par.β)) * h ^ par.β := by rw [hPow]; ring
      _ ≤ (C_z * (1 / 256 : ℝ) * h ^ (e / 5120)) * h ^ par.β :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hLe5120 (by positivity))
              (Real.rpow_nonneg hh.le _)
      _ ≤ c₀ * h ^ par.β := mul_le_mul_of_nonneg_right hCzMul (Real.rpow_nonneg hh.le _)
  -- Paired transport-gap ratio `((d / b) * (1 + gap⁻¹)) ≤ h ^ (3 * e / 5120) ≤ 1`
  have hPairPow : ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹) ≤ h ^ (3 * e / 5120) := by
    have h1g : 1 + gap⁻¹ ≤ 2 * gap⁻¹ := by
      have hge1 : 1 ≤ gap⁻¹ := (one_le_inv₀ hGapPos).mpr hGap1
      linarith only [hge1]
    have hInvEq : 2 * gap⁻¹ = (2 / c₀) * h ^ (-par.β) := by
      rw [hGapEq, mul_inv, Real.rpow_neg hh.le]; ring
    have hMul : ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹) ≤
        ((128 / 33 : ℝ) * (2 / c₀)) * h ^ (e / 640 - par.β) := by
      have h1 := mul_le_mul hRatioHi (h1g.trans_eq hInvEq) (by positivity) (by positivity)
      have hAdd : h ^ (e / 640) * h ^ (-par.β) = h ^ (e / 640 - par.β) := by
        rw [← Real.rpow_add hh]; rfl
      calc
        ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)
            ≤ ((128 / 33 : ℝ) * h ^ (e / 640)) * ((2 / c₀) * h ^ (-par.β)) := h1
        _ = ((128 / 33 : ℝ) * (2 / c₀)) * (h ^ (e / 640) * h ^ (-par.β)) := by ring
        _ = ((128 / 33 : ℝ) * (2 / c₀)) * h ^ (e / 640 - par.β) := by rw [hAdd]
    have hExp2 : h ^ (e / 640 - par.β) ≤ h ^ (e / 1280) :=
      Real.rpow_le_rpow_of_exponent_ge hh hh1 hExpD
    have hSplit : h ^ (e / 1280) = h ^ (e / 5120) * h ^ (3 * e / 5120) := by
      rw [← Real.rpow_add hh]; congr 1; ring
    calc
      ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)
          ≤ ((128 / 33 : ℝ) * (2 / c₀)) * h ^ (e / 640 - par.β) := hMul
      _ ≤ ((128 / 33 : ℝ) * (2 / c₀)) * h ^ (e / 1280) :=
            mul_le_mul_of_nonneg_left hExp2 (by positivity)
      _ = (((128 / 33 : ℝ) * (2 / c₀)) * h ^ (e / 5120)) * h ^ (3 * e / 5120) := by rw [hSplit]; ring
      _ ≤ 1 * h ^ (3 * e / 5120) := mul_le_mul_of_nonneg_right (hC3 h hh hle3) (Real.rpow_nonneg hh.le _)
      _ = h ^ (3 * e / 5120) := one_mul _
  have hdbNN : 0 ≤ (d : ℝ) / (b : ℝ) := div_nonneg d.property.le b.property.le
  have hPairNN : 0 ≤ ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹) := mul_nonneg hdbNN (by positivity)
  have hPair1 : ((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹) ≤ 1 :=
    hPairPow.trans (Real.rpow_le_one hh.le hh1 (by positivity))
  have hStrain : C_hist * (d : ℝ) ^ 2 * (((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)) ^ S_ord ≤ h ^ (2 : ℝ) := by
    have hD2 : (d : ℝ) ^ 2 ≤ 1 := by
      have hD1 : (d : ℝ) ≤ 1 := hSqrtLe.trans (Real.rpow_le_one hh.le hh1 (by positivity))
      nlinarith [d.property]
    have hSge3 : (3 : ℝ) ≤ (S_ord : ℝ) * (3 * e / 5120) := by
      have hCeil : (5120 : ℝ) / e ≤ (Nat.ceil ((5120 : ℝ) / e) : ℝ) := Nat.le_ceil _
      have hMul : (5120 : ℝ) ≤ (Nat.ceil ((5120 : ℝ) / e) : ℝ) * e := (div_le_iff₀ hePos).mp hCeil
      have hCast : (S_ord : ℝ) = (Nat.ceil ((5120 : ℝ) / e) : ℝ) + 1 := by dsimp only [S_ord]; push_cast; ring
      rw [hCast]; nlinarith only [hMul, hePos]
    have hPowS : (((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)) ^ S_ord ≤ h ^ (3 : ℝ) := by
      calc
        (((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)) ^ S_ord
            ≤ (h ^ (3 * e / 5120)) ^ S_ord :=
              pow_le_pow_left₀ hPairNN hPairPow S_ord
        _ = h ^ ((S_ord : ℝ) * (3 * e / 5120)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; ring
        _ ≤ h ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hh hh1 hSge3
    have hCh1 : C_hist * h ^ (1 : ℝ) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_max_right 1 C_hist) (Real.rpow_nonneg hh.le _)).trans (hC4 h hh hle4)
    have hH3 : h ^ (3 : ℝ) = h ^ (1 : ℝ) * h ^ (2 : ℝ) := by
      rw [← Real.rpow_add hh]; norm_num
    calc
      C_hist * (d : ℝ) ^ 2 * (((d : ℝ) / (b : ℝ)) * (1 + gap⁻¹)) ^ S_ord
          ≤ C_hist * 1 * h ^ (3 : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hD2 hCh) hPowS (pow_nonneg hPairNN S_ord) (mul_nonneg hCh zero_le_one)
      _ = (C_hist * h ^ (1 : ℝ)) * h ^ (2 : ℝ) := by rw [mul_one, hH3]; ring
      _ ≤ 1 * h ^ (2 : ℝ) := mul_le_mul_of_nonneg_right hCh1 (Real.rpow_nonneg hh.le _)
      _ = h ^ (2 : ℝ) := one_mul _
  have hSqRes : ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1) ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord * (d : ℝ) ^ 2 := by
    have hDiffLe : ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1 - S_ord) ≤ (d : ℝ) ^ 2 := by
      have hExpGe : e + 2 * par.β ≤ ((Q_ord + 1 - S_ord : ℕ) : ℝ) * (e / 1280) := by
        have hCeil : (1280 : ℝ) * (e + 2 * par.β) / e ≤
            (Nat.ceil ((1280 : ℝ) * (e + 2 * par.β) / e) : ℝ) := Nat.le_ceil _
        have hMul : (1280 : ℝ) * (e + 2 * par.β) ≤
            (Nat.ceil ((1280 : ℝ) * (e + 2 * par.β) / e) : ℝ) * e := (div_le_iff₀ hePos).mp hCeil
        have hGe : Nat.ceil ((1280 : ℝ) * (e + 2 * par.β) / e) ≤ Q_ord + 1 - S_ord := by
          dsimp only [Q_ord]; omega
        have hGeR : (Nat.ceil ((1280 : ℝ) * (e + 2 * par.β) / e) : ℝ) ≤ ((Q_ord + 1 - S_ord : ℕ) : ℝ) :=
          Nat.cast_le.mpr hGe
        nlinarith only [hMul, hGeR, hePos]
      have hD2Ge : h ^ (e + 2 * par.β) ≤ (d : ℝ) ^ 2 := by
        calc
          h ^ (e + 2 * par.β) = (h ^ (e / 2 + par.β)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; ring
          _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hh.le _) hSqrtGe 2
      calc
        ((d : ℝ) / (b : ℝ)) ^ (Q_ord + 1 - S_ord)
            ≤ (h ^ (e / 1280)) ^ (Q_ord + 1 - S_ord) :=
              pow_le_pow_left₀ hdbNN hRatioHalf _
        _ = h ^ (((Q_ord + 1 - S_ord : ℕ) : ℝ) * (e / 1280)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; ring
        _ ≤ h ^ (e + 2 * par.β) := Real.rpow_le_rpow_of_exponent_ge hh hh1 hExpGe
        _ ≤ (d : ℝ) ^ 2 := hD2Ge
    have hSplitQ : Q_ord + 1 = S_ord + (Q_ord + 1 - S_ord) := by dsimp only [Q_ord]; omega
    rw [hSplitQ, pow_add]
    exact mul_le_mul_of_nonneg_left hDiffLe (pow_nonneg hdbNN S_ord)
  have hCutRes : (h ^ par.β) ^ (N_cut + 1) ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord := by
    have hRatioLo : h ^ (e / 640 + par.β) ≤ (d : ℝ) / (b : ℝ) := by
      have hBle : (b : ℝ) ≤ h ^ (e / 2 - e / 640) := by
        rw [hb]; linarith only [Real.rpow_nonneg hh.le (e / 2 - e / 640)]
      have hDiv : h ^ (e / 2 + par.β) / h ^ (e / 2 - e / 640) = h ^ (e / 640 + par.β) := by
        rw [← Real.rpow_sub hh]; congr 1; ring
      calc
        h ^ (e / 640 + par.β) = h ^ (e / 2 + par.β) / h ^ (e / 2 - e / 640) := hDiv.symm
        _ ≤ h ^ (e / 2 + par.β) / (b : ℝ) :=
              div_le_div_of_nonneg_left (Real.rpow_nonneg hh.le _) b.property hBle
        _ ≤ (d : ℝ) / (b : ℝ) := div_le_div_of_nonneg_right hSqrtGe b.property.le
    have hExpN : (S_ord : ℝ) * (e / 640 + par.β) ≤ ((N_cut + 1 : ℕ) : ℝ) * par.β := by
      have hCeil : ((S_ord : ℝ) * (e / 640 + par.β)) / par.β ≤
          (Nat.ceil (((S_ord : ℝ) * (e / 640 + par.β)) / par.β) : ℝ) := Nat.le_ceil _
      have hMul : (S_ord : ℝ) * (e / 640 + par.β) ≤
          (Nat.ceil (((S_ord : ℝ) * (e / 640 + par.β)) / par.β) : ℝ) * par.β :=
        (div_le_iff₀ hβPos).mp hCeil
      have hCast : ((N_cut + 1 : ℕ) : ℝ) = (Nat.ceil (((S_ord : ℝ) * (e / 640 + par.β)) / par.β) : ℝ) + 2 := by
        dsimp only [N_cut]; push_cast; ring
      rw [hCast]; nlinarith only [hMul, hβPos]
    calc
      (h ^ par.β) ^ (N_cut + 1)
          = h ^ (((N_cut + 1 : ℕ) : ℝ) * par.β) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; ring
      _ ≤ h ^ ((S_ord : ℝ) * (e / 640 + par.β)) :=
            Real.rpow_le_rpow_of_exponent_ge hh hh1 hExpN
      _ = (h ^ (e / 640 + par.β)) ^ S_ord := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]; congr 1; ring
      _ ≤ ((d : ℝ) / (b : ℝ)) ^ S_ord :=
            pow_le_pow_left₀ (Real.rpow_nonneg hh.le _) hRatioLo S_ord
  exact ⟨hGapPos, hGap1, hDB, hB1, hSpatial, hPair1, hStrain, hSqRes, hCutRes⟩

/-- **Multi-Sheet Resonance-Free Sub-Ball Selection**:
Given `k` sheets with add-Haar measures `μ j`, spectral-failure prices `B_ord * (ε / a)`, and
Lipschitz/model bounds on `ball z₀ t ×ˢ closedBall 0 1`, produces pure Stage-A constants
`c_sep > 0`, `c_sub ∈ (0, 1/2]`, `c_gap > 0`, and per-room centers `θ₀ j ∈ closedBall 0 (1/2)`
satisfying uniform spectral separation `c_gap * a` across `ball z₀ t ×ˢ closedBall (θ₀ j) ρ_sub`
for every `0 < ρ_sub ≤ c_sub`! -/
theorem exists_multiSheet_resonanceFree_subBall {k : ℕ} {X : Type*} [PseudoMetricSpace X]
    {V : Fin k → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    [∀ j, FiniteDimensional ℝ (V j)] [∀ j, MeasurableSpace (V j)] [∀ j, BorelSpace (V j)]
    (μ : ∀ j : Fin k, Measure (V j)) [∀ j, (μ j).IsAddHaarMeasure]
    (B_ord M_minus L_θ : ℝ) (B_res : ℕ)
    (hBord : 0 < B_ord) (hMpos : 0 < M_minus) (hLθ : 0 ≤ L_θ) :
    ∃ c_sep c_sub c_gap : ℝ,
      0 < c_sep ∧ 0 < c_sub ∧ c_sub ≤ 1 / 2 ∧ 0 < c_gap ∧
      ∀ (z₀ : X) (t a : ℝ), 0 < t → 0 < a →
      ∀ (ratio plus minus : ∀ j : Fin k, X × V j → ℝ) (L_z : ℝ),
        (∀ j, (μ j) (spectralFailure (fun θ => ratio j (z₀, θ)) (c_sep * a) ∩
            closedBall (0 : V j) (1 / 2)) ≤ ENNReal.ofReal (B_ord * c_sep)) →
        (∀ j, ∀ p ∈ ball z₀ t ×ˢ closedBall (0 : V j) 1,
          minus j p < 0 ∧ M_minus ≤ |minus j p| ∧ ratio j p = plus j p / |minus j p|) →
        (∀ j, ∀ z ∈ ball z₀ t, ∀ θ₀ ∈ closedBall (0 : V j) (1 / 2), ∀ θ ∈ closedBall θ₀ c_sub,
          |ratio j (z, θ) - ratio j (z₀, θ₀)| ≤ L_z * t + L_θ * a * dist θ θ₀) →
        L_z * t ≤ (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) →
        ∃ θ₀ : ∀ j : Fin k, V j,
          (∀ j, θ₀ j ∈ closedBall (0 : V j) (1 / 2)) ∧
          ∀ ρ_sub : ℝ, 0 < ρ_sub → ρ_sub ≤ c_sub →
            (∀ j, closedBall (θ₀ j) ρ_sub ⊆ closedBall (0 : V j) 1) ∧
            ∀ j, ∀ p ∈ ball z₀ t ×ˢ closedBall (θ₀ j) ρ_sub, ∀ u ≤ B_res, ∀ v ≤ B_res,
              c_gap * a ≤ |((u : ℝ) + 1) * plus j p + ((v : ℝ) + 1) * minus j p| ∧
              ((u : ℝ) + 1) * plus j p + ((v : ℝ) + 1) * minus j p ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkPos
  · refine ⟨1, 1 / 2, 1, zero_lt_one, by norm_num, le_rfl, zero_lt_one,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun j => j.elim0, fun j => j.elim0,
        fun _ _ _ => ⟨fun j => j.elim0, fun j => j.elim0⟩⟩⟩
  have hBallPos (j : Fin k) : 0 < (μ j).real (closedBall (0 : V j) (1 / 2)) := by
    have hOpen : 0 < (μ j) (ball (0 : V j) (1 / 2)) :=
      isOpen_ball.measure_pos (μ j) ⟨0, mem_ball_self (by norm_num)⟩
    have hLe : (μ j) (ball (0 : V j) (1 / 2)) ≤ (μ j) (closedBall (0 : V j) (1 / 2)) :=
      measure_mono ball_subset_closedBall
    have hNe0 : (μ j) (closedBall (0 : V j) (1 / 2)) ≠ 0 := (lt_of_lt_of_le hOpen hLe).ne'
    have hFin : (μ j) (closedBall (0 : V j) (1 / 2)) ≠ ⊤ :=
      (isCompact_closedBall (0 : V j) (1 / 2)).measure_lt_top.ne
    exact ENNReal.toReal_pos hNe0 hFin
  have hNonempty : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hkPos⟩, Finset.mem_univ _⟩
  let m_min : ℝ := Finset.univ.inf' hNonempty (fun j : Fin k => (μ j).real (closedBall (0 : V j) (1 / 2)))
  have hmMinPos : 0 < m_min :=
    (Finset.lt_inf'_iff hNonempty).mpr fun j _ => hBallPos j
  have hmMinLe (j : Fin k) : m_min ≤ (μ j).real (closedBall (0 : V j) (1 / 2)) :=
    Finset.inf'_le _ (Finset.mem_univ j)
  let c_sep : ℝ := m_min / (2 * B_ord)
  have hcSepPos : 0 < c_sep := by dsimp only [c_sep]; positivity
  let c_sub : ℝ := min (1 / 2 : ℝ) (c_sep / (4 * (L_θ + 1) * ((B_res : ℝ) + 1) ^ 3))
  have hcSubPos : 0 < c_sub := lt_min (by norm_num) (by positivity)
  have hcSubHalf : c_sub ≤ 1 / 2 := min_le_left _ _
  let c_gap : ℝ := M_minus * (c_sep / (2 * ((B_res : ℝ) + 1) ^ 2))
  have hcGapPos : 0 < c_gap := by dsimp only [c_gap]; positivity
  refine ⟨c_sep, c_sub, c_gap, hcSepPos, hcSubPos, hcSubHalf, hcGapPos, ?_⟩
  intro z₀ t a _ht ha ratio plus minus L_z hFail hModel hLip hLz
  have hPick (j : Fin k) : ∃ θ₀ ∈ closedBall (0 : V j) (1 / 2),
      SpectralSeparated (ratio j (z₀, θ₀)) (c_sep * a) := by
    have hEqFail : (B_ord / a) * (c_sep * a) = B_ord * c_sep := by field_simp [ha.ne']
    have hLt : (B_ord / a) * (c_sep * a) < (μ j).real (closedBall (0 : V j) (1 / 2)) := by
      rw [hEqFail]
      have hHalf : B_ord * c_sep = m_min / 2 := by dsimp only [c_sep]; field_simp [hBord.ne']
      linarith only [hHalf, hmMinPos, hmMinLe j]
    exact exists_spectralSeparated_in_closedBall (μ j) (fun θ => ratio j (z₀, θ))
      (div_nonneg hBord.le ha.le) (mul_nonneg hcSepPos.le ha.le)
      (by rw [hEqFail]; exact hFail j) hLt
  choose θ₀ hθ₀Mem hθ₀Sep using hPick
  refine ⟨θ₀, hθ₀Mem, fun ρ_sub hρPos hρLe => ?_⟩
  have hSubUnit (j : Fin k) : closedBall (θ₀ j) ρ_sub ⊆ closedBall (0 : V j) 1 := by
    intro θ hθ
    rw [mem_closedBall, dist_zero_right]
    have h1 : ‖θ₀ j‖ ≤ 1 / 2 := by simpa only [mem_closedBall, dist_zero_right] using hθ₀Mem j
    have h2 : dist θ (θ₀ j) ≤ ρ_sub := mem_closedBall.mp hθ
    have h3 : ‖θ - θ₀ j‖ ≤ 1 / 2 := (dist_eq_norm θ (θ₀ j) ▸ h2).trans (hρLe.trans hcSubHalf)
    calc
      ‖θ‖ = ‖(θ - θ₀ j) + θ₀ j‖ := by abel_nf
      _ ≤ ‖θ - θ₀ j‖ + ‖θ₀ j‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add h3 h1
      _ = 1 := by norm_num
  refine ⟨hSubUnit, fun j => ?_⟩
  have hSmall : L_z * t + (L_θ * a) * ρ_sub ≤ (c_sep * a) / (2 * ((B_res : ℝ) + 1) ^ 3) := by
    have hSub2 : ρ_sub ≤ c_sep / (4 * (L_θ + 1) * ((B_res : ℝ) + 1) ^ 3) :=
      hρLe.trans (min_le_right _ _)
    have hAng : (L_θ * a) * ρ_sub ≤ (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) := by
      have hDiv : L_θ / (L_θ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      calc
        (L_θ * a) * ρ_sub
            ≤ (L_θ * a) * (c_sep / (4 * (L_θ + 1) * ((B_res : ℝ) + 1) ^ 3)) :=
              mul_le_mul_of_nonneg_left hSub2 (by positivity)
        _ = (L_θ / (L_θ + 1)) * ((c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3)) := by
              field_simp [(by positivity : (0 : ℝ) < L_θ + 1).ne',
                (by positivity : (0 : ℝ) < ((B_res : ℝ) + 1) ^ 3).ne']
        _ ≤ 1 * ((c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3)) :=
              mul_le_mul_of_nonneg_right hDiv (by positivity)
        _ = (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) := one_mul _
    have hHalfSum : (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) + (c_sep * a) / (4 * ((B_res : ℝ) + 1) ^ 3) =
        (c_sep * a) / (2 * ((B_res : ℝ) + 1) ^ 3) := by
      field_simp [(by positivity : (0 : ℝ) < ((B_res : ℝ) + 1) ^ 3).ne']; ring
    linarith only [hLz, hAng, hHalfSum]
  have hRes := resonanceFree_subBall_uniform_floor z₀ t (θ₀ j) ρ_sub (ratio j) (plus j) (minus j)
    (M_minus := M_minus) (ε := c_sep * a) (L_z := L_z) (L_θ := L_θ * a) B_res
    hMpos (mul_pos hcSepPos ha) (hθ₀Sep j)
    (fun p hp => hModel j p ⟨hp.1, hSubUnit j hp.2⟩)
    (fun z hz θ hθ => by
      have hθSub : θ ∈ closedBall (θ₀ j) c_sub := closedBall_subset_closedBall hρLe hθ
      exact (hLip j z hz (θ₀ j) (hθ₀Mem j) θ hθSub).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mem_closedBall.mp hθ) (mul_nonneg hLθ ha.le))))
    hSmall
  intro p hp u hu v hv
  have hEq : M_minus * (c_sep * a / (2 * ((B_res : ℝ) + 1) ^ 2)) = c_gap * a := by
    dsimp only [c_gap]; ring
  simpa only [hEq] using hRes p hp u hu v hv

/-- **Open-Strata Affine Pushforward & Joint-LLL Pullback**:
Pushes base open strata `U_base : Fin slots → Set (subBallProdBody V)` (with reserve `r_base`)
through `subBallProdSubtype θ₀ ρ_sub` into open sub-ball strata `U_sub j` with Haar reserve
`ENNReal.ofReal (ρ_sub ^ D * r_base)`, AND pulls ANY Joint-LLL node `node j ∈ U_sub j` back to
`draw_base j ∈ U_base j` satisfying `(node j).val = subBallProdAffine θ₀ ρ_sub (draw_base j).val`! -/
theorem subBall_openStrata_reserve_and_pullback {m slots : ℕ} {V : Fin m → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    [∀ j, MeasurableSpace (V j)] [∀ j, BorelSpace (V j)] [∀ j, FiniteDimensional ℝ (V j)]
    (μ : ∀ j, Measure (V j)) [∀ j, (μ j).IsAddHaarMeasure]
    (θ₀ : ∀ j, V j) {ρ : ℝ} (hθ : ∀ j, ‖θ₀ j‖ ≤ 1 / 2) (hρpos : 0 < ρ) (hρle : ρ ≤ 1 / 2)
    (U_base : Fin slots → Set (subBallProdBody V)) (r_base : ℝ) (_hrBase : 0 ≤ r_base)
    (hOpen : ∀ s, IsOpen (U_base s))
    (hMass : ∀ s, ENNReal.ofReal r_base ≤
      compactMaterialHaar (subBallProdBody V) (Measure.pi fun j => (μ j).prod (volume : Measure ℝ)) (U_base s)) :
    let μ_prod : Measure (∀ j, V j × ℝ) := Measure.pi fun j => (μ j).prod (volume : Measure ℝ)
    let ν : Measure (subBallProdBody V) := compactMaterialHaar (subBallProdBody V) μ_prod
    let φ := subBallProdSubtype θ₀ hθ hρpos hρle
    let U_sub : Fin slots → Set (subBallProdBody V) :=
      fun s => φ '' (U_base s ∩ {t | t.val ∈ subBallProdInterior V})
    let dimTotal : ℕ := ∑ j : Fin m, Module.finrank ℝ (V j)
    (∀ s, IsOpen (U_sub s)) ∧
    (∀ s, ENNReal.ofReal (ρ ^ dimTotal * r_base) ≤ ν (U_sub s)) ∧
    (∀ s, ∀ y ∈ U_sub s, ∀ j, (y.val j).1 ∈ closedBall (θ₀ j) ρ) ∧
    (∀ node : Fin slots → subBallProdBody V, (∀ s, node s ∈ U_sub s) →
      ∃ draw_base : Fin slots → subBallProdBody V,
        ∀ s, draw_base s ∈ U_base s ∧ (node s).val = subBallProdAffine θ₀ ρ (draw_base s).val) := by
  intro μ_prod ν φ U_sub dimTotal
  have hSpec (s : Fin slots) :=
    subBallProdSubtype_isOpen_image_interior θ₀ hθ hρpos hρle (U_base s) (hOpen s)
  have hMeas (s : Fin slots) :=
    subBallProdSubtype_measure_image_interior μ θ₀ hθ hρpos hρle (U_base s) (hOpen s).measurableSet
  refine ⟨fun s => (hSpec s).1, fun s => ?_, fun s => (hSpec s).2.1, fun node hNode => ?_⟩
  · rw [hMeas s, ENNReal.ofReal_mul (pow_nonneg hρpos.le dimTotal)]
    exact mul_le_mul' le_rfl (hMass s)
  · choose draw_base hDraw hEq using fun s => (hSpec s).2.2 (node s) (hNode s)
    exact ⟨draw_base, fun s => ⟨hDraw s, (congrArg Subtype.val (hEq s)).symm⟩⟩

end MultiSheetSubBall

/-! ## Section 3: Transported Mean `MaterialGridMeanData` Assembly -/

section TransportMeanAssembly

variable {n q : ℕ} {M «ι» : Type*} {S : Type} {J : Type*} {F : Type*}
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [T2Space M] [Fintype «ι»]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [Fintype J] [DecidableEq J] [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Weight" => MixedPhysicalWeight Key n M

/-- Converts `WeightedJetBound (m + 3) w O f B` (at any width `w ≥ δ`) directly into
`meanObservationPrice f z m δ ≤ ((m + 3 : ℕ) : ℝ) * B * max 1 w⁻¹`! -/
theorem weightedJetBound_to_meanObservationPrice {O : Set X} {w : Pos} {m : ℕ} {f : X → Y} {B : ℝ}
    (hJet : WeightedJetBound (m + 3) w O f B) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδw : δ ≤ (w : ℝ))
    {z : X} (hz : z ∈ O) :
    meanObservationPrice f z m δ ≤ ((m + 3 : ℕ) : ℝ) * B * max 1 (w : ℝ)⁻¹ := by
  have hB0 : 0 ≤ B := hJet.1
  have hMax1 : 1 ≤ max 1 (w : ℝ)⁻¹ := le_max_left _ _
  have hMaxInv : (w : ℝ)⁻¹ ≤ max 1 (w : ℝ)⁻¹ := le_max_right _ _
  have hPosM : (1 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 3 by omega)
  unfold meanObservationPrice
  refine max_le ?_ ?_
  · have h0 := hJet.2 0 (Nat.zero_le _) z hz
    rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
    calc
      ‖f z‖ ≤ B := h0
      _ = 1 * B * 1 := by ring
      _ ≤ ((m + 3 : ℕ) : ℝ) * B * max 1 (w : ℝ)⁻¹ :=
            mul_le_mul (mul_le_mul_of_nonneg_right hPosM hB0) hMax1 zero_le_one (by positivity)
  · have hEach (j : Fin (m + 3)) :
        δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖ ≤ B * max 1 (w : ℝ)⁻¹ := by
      have hj := hJet.2 (j.val + 1) (by omega) z hz
      rw [norm_iteratedFDeriv_fderiv]
      have hPow : δ ^ j.val ≤ (w : ℝ) ^ j.val := pow_le_pow_left₀ hδ0 hδw j.val
      have hSplit : (w : ℝ) ^ j.val * ‖iteratedFDeriv ℝ (j.val + 1) f z‖ =
          ((w : ℝ) ^ (j.val + 1) * ‖iteratedFDeriv ℝ (j.val + 1) f z‖) * (w : ℝ)⁻¹ := by
        rw [pow_succ]; field_simp [w.property.ne']
      calc
        δ ^ j.val * ‖iteratedFDeriv ℝ (j.val + 1) f z‖
            ≤ (w : ℝ) ^ j.val * ‖iteratedFDeriv ℝ (j.val + 1) f z‖ :=
              mul_le_mul_of_nonneg_right hPow (norm_nonneg _)
        _ = ((w : ℝ) ^ (j.val + 1) * ‖iteratedFDeriv ℝ (j.val + 1) f z‖) * (w : ℝ)⁻¹ := hSplit
        _ ≤ B * (w : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hj (inv_nonneg.mpr w.property.le)
        _ ≤ B * max 1 (w : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hMaxInv hB0
    calc
      ∑ j : Fin (m + 3), δ ^ j.val * ‖iteratedFDeriv ℝ j.val (fderiv ℝ f) z‖
          ≤ ∑ _j : Fin (m + 3), B * max 1 (w : ℝ)⁻¹ := Finset.sum_le_sum fun j _ => hEach j
      _ = ((m + 3 : ℕ) : ℝ) * B * max 1 (w : ℝ)⁻¹ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Zero-`Coefficients/` Stage-0 `MaterialGridMeanData` Assembler**:
Builds an actual `MaterialGridMeanData ... U V Z 0` directly from:
- Room mean fields `summands : Fin count → QuarticMeanField n M`,
- Active-room overlap count `overlap` and per-room `WeightedJetBound (grade 0 + 3) w (obs a)`
  (`B_room`), plus total sum `WeightedJetBound (grade 0 + 3) w (obs a)` (`B_tot`),
- Per-observation `NormalMeanReading` + split `(continuum, left, right)` with `left + right ≤ errVal * (‖u‖ * ‖v‖)`,
- Stage-A absorption inequalities (`√h ^ 2 * val ≤ ...`, `√h ^ 2 * errVal ≤ ...`, `overlap * B_room ≤ (rawCost.mean 0).coefficient`). -/
def transport_stage0_materialGridMeanData_of_neumann_and_quadrature
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (β : Module.Basis J ℝ (StrongDual ℝ X)) (basis : Module.Basis J ℝ F)
    (site : MixedPhysicalSite Key «ι» n M) (phase : Key → M → ℝ) (wave : Key → ℝ)
    (r m : ℕ) (rawRates : Fin 3 → MixedInverseRates) (rawCost : NativeGridSeedCosts)
    (U V Z : Weight)
    (count : ℕ) (summands : Fin count → QuarticMeanField n M)
    (w : Pos) (hw1 : (w : ℝ) ≤ 1)
    (hδw : (site.withMaterialPhases phase wave).δ ≤ (w : ℝ))
    (hCoarseW : Real.sqrt (site.amplitude ^ blockExponent r) ≤ (w : ℝ))
    (hwInvLe : (w : ℝ)⁻¹ ≤ (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ))
    (B_tot B_room errVal : ℝ) (overlap : ℕ)
    (_hBtot0 : 0 ≤ B_tot) (hBroom0 : 0 ≤ B_room)
    (hTotJet : ∀ a : «ι», WeightedJetBound (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3)
      w (site.obs a) ((finiteNormalMean Finset.univ summands).field ∘ ((site.chart a).symm : X → M)) B_tot)
    (hRoomJet : ∀ a : «ι», ∀ z ∈ site.obs a,
      let active := Finset.univ.filter (fun u : Fin count => (site.chart a).symm z ∈ tsupport (summands u).field)
      active.card ≤ overlap ∧
      ∀ u ∈ active, ∀ t ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 2,
        (w : ℝ) ^ (t + 1) * ‖iteratedFDeriv ℝ (t + 1) ((summands u).field ∘ ((site.chart a).symm : X → M)) z‖ ≤ B_room)
    (hRem : ∀ a z, z ∈ (site.withMaterialPhases phase wave).obs a →
      ∀ k ≤ quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0, ∀ u v : X,
        ∃ (O : Set X) (read : Fin count → X → X → X → ℝ) (continuum : X → ℝ) (left right : ℝ),
          IsOpen O ∧ z ∈ O ∧
          (∀ t ∈ Finset.univ, NormalMeanReading (site.withMaterialPhases phase wave).G
            ((site.withMaterialPhases phase wave).chart a) (site.withMaterialPhases phase wave).slope
            (summands t) O (read t)) ∧
          left + right ≤ errVal * (‖u‖ * ‖v‖) ∧
          Nonempty (QuarticComponentJet (fun x =>
            (mixedChartLift (site.withMaterialPhases phase wave) U V Z 0).formalMean a
              ((site.withMaterialPhases phase wave).chart a) u v x - continuum x)
            z k (site.withMaterialPhases phase wave).δ left) ∧
          Nonempty (QuarticComponentJet (fun x => continuum x - ∑ t, read t u v x)
            z k (site.withMaterialPhases phase wave).δ right))
    (hPaidPos : site.amplitude * (((quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3 : ℕ) : ℝ) * B_tot * (w : ℝ)⁻¹) ≤
      (rawCost.meanMovement 0 : ℝ) * (site.amplitude ^ ((1 : ℝ) - 1 / 40) * (site.withMaterialPhases phase wave).δ ^ (-3 / 2 : ℝ)))
    (hPaidErr : site.amplitude * errVal ≤ (rawCost.meanError 0 : ℝ) * site.amplitude ^ (2 + 1 / 8 : ℝ))
    (hMeanCoeff : (overlap : ℝ) * B_room ≤ ((rawCost.mean 0).coefficient : ℝ)) :
    MaterialGridMeanData (q := q) j β basis site phase wave r m rawRates rawCost U V Z 0 where
  count := count
  summands := summands
  value := fun _ _ => ((quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0 + 3 : ℕ) : ℝ) * B_tot * (w : ℝ)⁻¹
  error := fun _ _ _ => errVal
  movement := fun a z hz => by
    have hδ0 : 0 ≤ (site.withMaterialPhases phase wave).δ :=
      (Real.rpow_pos_of_pos site.positive _).le
    have hMax : max 1 (w : ℝ)⁻¹ = (w : ℝ)⁻¹ :=
      max_eq_right ((one_le_inv₀ w.property).mpr hw1)
    change meanObservationPrice ((finiteNormalMean Finset.univ summands).field ∘ ((site.chart a).symm : X → M)) z
      (quarticFeedbackBase m (nativeGridFeedbackDepth n r) 0) (site.withMaterialPhases phase wave).δ ≤ _
    simpa only [hMax] using weightedJetBound_to_meanObservationPrice (hTotJet a) hδ0 hδw hz
  remaining := hRem
  paidPosition := fun a z _ => by
    have hSq : (Real.sqrt site.amplitude) ^ 2 = site.amplitude := Real.sq_sqrt site.positive.le
    simpa only [Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.cast_one, hSq,
      show ((1 : ℝ) + 1) / 2 - 1 / 40 = (1 : ℝ) - 1 / 40 by norm_num,
      show -3 * (1 : ℝ) / 2 = (-3 / 2 : ℝ) by norm_num] using hPaidPos
  paidError := fun a z _ k _ => by
    have hSq : (Real.sqrt site.amplitude) ^ 2 = site.amplitude := Real.sq_sqrt site.positive.le
    simpa only [Fin.val_succ, Fin.val_zero, Nat.zero_add, hSq] using hPaidErr
  jets := by
    intro l hl a z hz
    have hl0 : l = 0 := Fin.ext (by
      have hVal := congrArg Fin.val hl
      simpa only [Fin.val_castSucc, Fin.val_zero] using hVal)
    subst hl0
    let Lsite := site.withMaterialPhases phase wave
    let active := Finset.univ.filter (fun u : Fin count => (site.chart a).symm z ∈ tsupport (summands u).field)
    let fee : Fin count → ℝ := fun u => if u ∈ active then B_room * (w : ℝ)⁻¹ else 0
    refine ⟨fee, ?_, ?_⟩
    · have hSum : ∑ u : Fin count, fee u = (active.card : ℝ) * (B_room * (w : ℝ)⁻¹) := by
        dsimp only [fee]
        rw [← Finset.sum_filter]
        have hF : Finset.univ.filter (fun u : Fin count => u ∈ active) = active := by
          ext u; simp
        rw [hF, Finset.sum_const, nsmul_eq_mul]
      have hSumNN : 0 ≤ ∑ u : Fin count, fee u := by
        rw [hSum]; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hBroom0 (inv_nonneg.mpr w.property.le))
      have hCardLe : (active.card : ℝ) ≤ (overlap : ℝ) := by exact_mod_cast (hRoomJet a z hz).1
      have hτNN : 0 ≤ (nativeGridFeedbackParameters (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m
          (fun i : Fin 3 => (rawRates i).buffered)
          (rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
          (nativeGridCountRate «ι» n)).β +
        (nativeGridFeedbackParameters (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m
          (fun i : Fin 3 => (rawRates i).buffered)
          (rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
          (nativeGridCountRate «ι» n)).η :=
        add_nonneg (PhysicalFeedbackParameters.beta_pos _).le (PhysicalFeedbackParameters.eta_pos _).le
      have hLossGe1 : 1 ≤ site.amplitude ^ (-((rawCost.mean 0).loss : ℝ) *
          ((nativeGridFeedbackParameters (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m
            (fun i : Fin 3 => (rawRates i).buffered)
            (rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
            (nativeGridCountRate «ι» n)).β +
          (nativeGridFeedbackParameters (κ := Key) («ι» := «ι») (q := q) (M := M) j β basis r m
            (fun i : Fin 3 => (rawRates i).buffered)
            (rawCost.physicalAtlasPrices site.atlas site.window site.closed site.inside r m)
            (nativeGridCountRate «ι» n)).η)) := by
        rw [← Real.rpow_zero site.amplitude]
        exact Real.rpow_le_rpow_of_exponent_ge site.positive site.small
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (NNReal.coe_nonneg _)) hτNN)
      refine ⟨hSumNN, ?_⟩
      rw [hSum]
      unfold ForcingSeedRate.value
      simp only [Fin.val_zero, Nat.zero_add, Nat.cast_one, show -3 * (1 : ℝ) / 2 = (-3 / 2 : ℝ) by norm_num]
      calc
        (active.card : ℝ) * (B_room * (w : ℝ)⁻¹)
            = ((active.card : ℝ) * B_room) * (w : ℝ)⁻¹ := by ring
        _ ≤ ((overlap : ℝ) * B_room) * Lsite.δ ^ (-3 / 2 : ℝ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hCardLe hBroom0) hwInvLe
                (inv_nonneg.mpr w.property.le) (mul_nonneg (Nat.cast_nonneg _) hBroom0)
        _ ≤ ((rawCost.mean 0).coefficient : ℝ) * Lsite.δ ^ (-3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hMeanCoeff (Real.rpow_nonneg (Real.rpow_pos_of_pos site.positive _).le _)
        _ = ((rawCost.mean 0).coefficient : ℝ) * 1 * Lsite.δ ^ (-3 / 2 : ℝ) := by ring
        _ ≤ ((rawCost.mean 0).coefficient : ℝ) *
              site.amplitude ^ (-((rawCost.mean 0).loss : ℝ) * _) * Lsite.δ ^ (-3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hLossGe1 (NNReal.coe_nonneg _))
                (Real.rpow_nonneg (Real.rpow_pos_of_pos site.positive _).le _)
    · intro u t ht
      by_cases hu : u ∈ active
      · dsimp only [fee]
        simp only [hu, ↓reduceIte]
        have hBd := (hRoomJet a z hz).2 u hu t ht
        have hPow : (Real.sqrt (site.amplitude ^ blockExponent r)) ^ t ≤ (w : ℝ) ^ t :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hCoarseW t
        have hSplit : (w : ℝ) ^ t * ‖iteratedFDeriv ℝ (t + 1) ((summands u).field ∘ ((site.chart a).symm : X → M)) z‖ =
            ((w : ℝ) ^ (t + 1) * ‖iteratedFDeriv ℝ (t + 1) ((summands u).field ∘ ((site.chart a).symm : X → M)) z‖) *
              (w : ℝ)⁻¹ := by
          rw [pow_succ]; field_simp [w.property.ne']
        calc
          (Real.sqrt (site.amplitude ^ blockExponent r)) ^ t *
              ‖iteratedFDeriv ℝ (t + 1) ((summands u).field ∘ ((site.chart a).symm : X → M)) z‖
              ≤ (w : ℝ) ^ t * ‖iteratedFDeriv ℝ (t + 1) ((summands u).field ∘ ((site.chart a).symm : X → M)) z‖ :=
                mul_le_mul_of_nonneg_right hPow (norm_nonneg _)
          _ = ((w : ℝ) ^ (t + 1) * ‖iteratedFDeriv ℝ (t + 1) ((summands u).field ∘ ((site.chart a).symm : X → M)) z‖) *
                (w : ℝ)⁻¹ := hSplit
          _ ≤ B_room * (w : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hBd (inv_nonneg.mpr w.property.le)
      · dsimp only [fee]
        simp only [hu, ↓reduceIte]
        have hNotMem : (site.chart a).symm z ∉ tsupport (summands u).field := by
          intro hmem
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        have hZeroM : (summands u).field =ᶠ[𝓝 ((site.chart a).symm z)] (0 : M → Y) :=
          notMem_tsupport_iff_eventuallyEq.mp hNotMem
        have hzTgt : z ∈ (site.chart a).target :=
          nativeOuterCutoff_support_in_chart (site.atlas.supportCutoff a) (site.center a) site.scale hz
        have hZeroC : ((summands u).field ∘ ((site.chart a).symm : X → M)) =ᶠ[𝓝 z] (fun _ : X => (0 : Y)) :=
          ((site.chart a).continuousAt_symm hzTgt).eventually hZeroM
        have hDerivZero : iteratedFDeriv ℝ (t + 1) ((summands u).field ∘ ((site.chart a).symm : X → M)) z = 0 := by
          rw [(hZeroC.iteratedFDeriv ℝ (t + 1)).eq_of_nhds,
            iteratedFDeriv_const_of_ne (Nat.succ_ne_zero t) (0 : Y), Pi.zero_apply]
        change Real.sqrt (site.amplitude ^ blockExponent r) ^ t *
            ‖iteratedFDeriv ℝ (t + 1) ((summands u).field ∘ ((site.chart a).symm : X → M)) z‖ ≤ 0
        rw [hDerivZero, norm_zero, mul_zero]

end TransportMeanAssembly

/-! ## Section 4: Universal-Box `NativePacketBound`, `QuarticWeightPrices 0 0` & `Stage0MarginPrices` -/

section TransportPrimaryPrices

variable {n : ℕ} {M «ι» : Type*} [TopologicalSpace M]
  [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M] [Fintype «ι»]

local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ, X)
local notation "IY" => 𝓘(ℝ, Y)
local notation "Tensor" => TensorSection (I := IM) (M := M)

/-- **Pure Stage-A `NativePacketBound` Transfer for `univGrowingMenu`**:
Specializes `univGrowingMenu.spatial_raw_prices` + `spatialPrimary_observed_native` into ONE pure
Stage-A constant `P_tr` independent of the late room and `h`! -/
theorem univGrowingMenu_observed_native_bound [T2Space M] {J : Type*} [Fintype J]
    (χ : X → ℝ) (compactχ : HasCompactSupport χ) (smoothχ : ContDiff ℝ ∞ χ)
    (coord : Fin n → X →L[ℝ] ℝ) (grade : J → ℕ) (powers : J → Fin n → ℕ)
    (M_w M_wt M_ξ M_d c_pd M_ch M_c : ℝ) (hc_pd : 0 < c_pd) (_hMξ : 0 ≤ M_ξ) (g : ℕ)
    (site : MixedPhysicalSite Key «ι» n M) (s : «ι») (m : MarkParam J n)
    (hm : m ∈ (univGrowingMenu J n χ compactχ smoothχ coord grade powers
      M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd).parameters)
    (o : X) (d : Pos) (hd1 : (d : ℝ) ≤ 1) (hBand : site.δ ≤ (d : ℝ) ^ 2)
    (ν : ℝ) (hν : 0 ≤ ν)
    (fit : primaryCutoffBody (fun y : X => χ (site.amplitude ^ ν • y)) o d ⊆ (site.chart s).target)
    (window : (site.chart s).symm '' primaryCutoffBody (fun y : X => χ (site.amplitude ^ ν • y)) o d ⊆ site.window s)
    (b : «ι») (z : X) (hz : z ∈ site.obs b) :
    let U := univGrowingMenu J n χ compactχ smoothχ coord grade powers M_w M_wt M_ξ M_d c_pd M_ch M_c hc_pd
    let ρ : Pos := ⟨site.amplitude ^ ν, Real.rpow_pos_of_pos site.positive _⟩
    let B := U.material site s m o d ρ fit window
    let T := site.atlas.integerPacketTransitionCost site.window site.closed site.inside g
    let P_tr := packetTransitionPrice T g * spatialPrimaryNativePrice g M_ξ (U.positionPrice (g + 1))
    let budget := if (site.chart b).symm z ∈ B.chart.symm '' B.body then P_tr else 0
    NativePacketBound (site.chart b) z g site.δ (B.onManifold B.nativeReal) budget ∧
      NativePacketBound (site.chart b) z g site.δ (B.onManifold B.nativeImag) budget := by
  intro U ρ B T P_tr budget
  obtain ⟨raw, hProf, hFreq, hSpat⟩ := U.spatial_raw_prices site s m hm o d ν hν fit window g
  have hRaw := spatialPrimary_observed_native site B raw (by rw [hSpat]; exact hd1) hBand b z hz
  have hFreqLe : ‖raw.frequency‖ ≤ M_ξ := by
    rw [hFreq]
    change ‖InnerProductSpace.toDual ℝ (E n) m.1.2.2‖ ≤ M_ξ
    rw [LinearIsometryEquiv.norm_map]
    simpa only [mem_closedBall, dist_zero_right] using hm.1.2.2
  have hT0 : 0 ≤ T := zero_le_one.trans
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside g).1
  have hTr0 : 0 ≤ packetTransitionPrice T g := by unfold packetTransitionPrice; positivity
  have hPLe : packetTransitionPrice T g * spatialPrimaryNativePrice g ‖raw.frequency‖ raw.profile ≤ P_tr := by
    dsimp only [P_tr]
    rw [hProf]
    refine mul_le_mul_of_nonneg_left ?_ hTr0
    unfold spatialPrimaryNativePrice
    have hf : (max 1 ‖raw.frequency‖) ^ (g + 1) ≤ (max 1 M_ξ) ^ (g + 1) :=
      pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hFreqLe) (g + 1)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) (NNReal.coe_nonneg _))
      (by norm_num)
  by_cases hAct : (site.chart b).symm z ∈ B.chart.symm '' B.body
  · simp only [budget, hAct, ↓reduceIte] at hRaw ⊢
    exact ⟨⟨hRaw.1.1.trans hPLe, fun j hj => (hRaw.1.2 j hj).trans hPLe⟩,
      ⟨hRaw.2.1.trans hPLe, fun j hj => (hRaw.2.2 j hj).trans hPLe⟩⟩
  · simpa only [budget, hAct, ↓reduceIte] using hRaw

private theorem transport_three_halves_beta_bounds {stage : ℕ}
    (par : PhysicalFeedbackParameters n stage) :
    (3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100 ≤ 1 / 80 ∧
    (3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100 ≤ 1 / 40 ∧
    (3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 4 ≤ 3 / 8 := by
  have hdet := par.determinant_loss
  unfold physicalFeedbackMargin at hdet
  have hblk : blockExponent stage / 32 ≤ 1 / 80 := blockExponent_div_32_le stage
  have hsmall : (3 / 2 : ℝ) * (n : ℝ) * par.β ≤ 1 / 1000 := by
    linarith only [hdet, hblk, par.eta_pos, par.beta_pos]
  exact ⟨by linarith only [hsmall], by linarith only [hsmall], by linarith only [hsmall]⟩

omit [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M] in
private theorem transport_zero_native (e : OpenPartialHomeomorph M X) (z : X) (m : ℕ) (δ : ℝ) :
    NativePacketBound e z m δ (0 : M → Y) 0 := by
  refine ⟨by simp, ?_⟩
  intro j _
  change δ ^ j * ‖iteratedFDerivWithin ℝ (j + 1) (fun _ : X => (0 : Y)) e.target z‖ ≤ 0
  simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]

private theorem transport_zero_strain (F : M → Y) (hF : ContMDiff IM IY ∞ F) (σ : ℝ) :
    linearStrain (I := IM) σ F (0 : M → Y) = 0 := by
  funext x; ext u v
  change σ⁻¹ * metricCrossTerm (I := IM) F (fun _ : M => (0 : Y)) x u v = 0
  rw [← deriv_actual_metric_path F _ hF contMDiff_const]
  simp

private theorem transport_zero_jet (z : X) (k : ℕ) (δ : ℝ) :
    Nonempty (QuarticComponentJet (fun _ : X => (0 : ℝ)) z k δ 0) := by
  refine ⟨⟨univ, isOpen_univ, mem_univ _, contDiffWithinAt_const, ?_⟩⟩
  cases k with
  | zero => simp
  | succ j => simp [iteratedFDerivWithin_const_of_ne (Nat.succ_ne_zero j)]

private theorem transport_degree_margin_core {stage : ℕ} {h C_nat S_sum eps : ℝ}
    (par : PhysicalFeedbackParameters n stage) (hh : 0 < h) (h1 : h ≤ 1)
    (hExp : (3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100 ≤ eps)
    (hSum : S_sum ≤ C_nat * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)))
    (hAbsorb : C_nat * h ^ (1 / 100 : ℝ) ≤ 1) :
    Real.sqrt h * S_sum ≤ h ^ ((1 : ℝ) / 2 - eps) := by
  have hPowGe : h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) ≤
      h ^ ((1 : ℝ) / 2 - eps) :=
    Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith only [hExp])
  have hAdd : h ^ (1 / 2 : ℝ) * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)) =
      h ^ (1 / 100 : ℝ) * h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) := by
    rw [← Real.rpow_add hh, ← Real.rpow_add hh]; congr 1; ring
  calc
    Real.sqrt h * S_sum
        ≤ Real.sqrt h * (C_nat * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β))) :=
          mul_le_mul_of_nonneg_left hSum (Real.sqrt_nonneg h)
    _ = C_nat * (h ^ (1 / 2 : ℝ) * h ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β))) := by
          rw [Real.sqrt_eq_rpow]; ring
    _ = (C_nat * h ^ (1 / 100 : ℝ)) *
          h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) := by
          rw [hAdd]; ring
    _ ≤ 1 * h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) :=
          mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hh.le _)
    _ = h ^ ((1 : ℝ) / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 100)) := one_mul _
    _ ≤ h ^ ((1 : ℝ) / 2 - eps) := hPowGe

private theorem transport_strain_error_absorb {stage : ℕ} {h C_err E_sum : ℝ}
    (par : PhysicalFeedbackParameters n stage) (hh : 0 < h) (h1 : h ≤ 1)
    (hSum : E_sum ≤ C_err * h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β))
    (hAbsorb : C_err * h ^ (1 / 4 : ℝ) ≤ 1) :
    Real.sqrt h * E_sum ≤ 1 * h ^ (2 + 1 / 8 : ℝ) := by
  have hExp := (transport_three_halves_beta_bounds par).2.2
  rw [one_mul]
  have hPowGe : h ^ (5 / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 4)) ≤ h ^ (2 + 1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hh h1 (by linarith only [hExp])
  have hAdd : h ^ (1 / 2 : ℝ) * h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β) =
      h ^ (1 / 4 : ℝ) * h ^ (5 / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 4)) := by
    rw [← Real.rpow_add hh, ← Real.rpow_add hh]; congr 1; ring
  calc
    Real.sqrt h * E_sum
        ≤ Real.sqrt h * (C_err * h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β)) :=
          mul_le_mul_of_nonneg_left hSum (Real.sqrt_nonneg h)
    _ = C_err * (h ^ (1 / 2 : ℝ) * h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β)) := by
          rw [Real.sqrt_eq_rpow]; ring
    _ = (C_err * h ^ (1 / 4 : ℝ)) * h ^ (5 / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 4)) := by
          rw [hAdd]; ring
    _ ≤ 1 * h ^ (5 / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 4)) :=
          mul_le_mul_of_nonneg_right hAbsorb (Real.rpow_nonneg hh.le _)
    _ = h ^ (5 / 2 - ((3 / 2 : ℝ) * (n : ℝ) * par.β + 1 / 4)) := one_mul _
    _ ≤ h ^ (2 + 1 / 8 : ℝ) := hPowGe

private def transport_homogeneous_slot
    (site : MixedPhysicalSite Key «ι» n M) (W : QuarticWeight n M)
    (hMean : W.mean = 0) (hWaveNe : ∀ a, W.wavelength a ≠ 0)
    (b : «ι») (z : X) (k : ℕ) (err : Fin W.count → ℝ)
    (hStrain : ∀ a u v, Nonempty (QuarticComponentJet (fun y =>
      quarticPacketComponent (site.chart b) u v
        (linearStrain (I := IM) site.σ site.reference (W.realField a)) y)
      z k site.δ (err a * (‖u‖ * ‖v‖))))
    (u v : X) :
    QuarticWeightSlot W (0 : Tensor) site.reference site.σ site.δ (site.chart b) u v z k (∑ a, err a) := by
  let P : QuarticMeanField n M := ⟨W.mean, W.meanSmooth⟩
  let V : Fin W.count → QuarticModeField n M := fun a =>
    ⟨W.realField a, W.imagField a, W.realSmooth a⟩
  let Ddata : QuarticComponentData n «ι» W.count :=
    { wavelength := W.wavelength
      carrier := fun _ _ _ => (1 : ℂ)
      principal := fun _ _ _ _ _ => 0
      meanValue := fun _ _ => 0
      packetValue := fun _ _ _ => 0
      meanError := fun _ _ _ => 0
      packetError := fun _ _ _ a => err a }
  have hFromEq : QuarticWeight.fromComponents Ddata.wavelength P V = W := by cases W; rfl
  have hMeanJet : QuarticComponentJet (fun y =>
      quarticPacketComponent (site.chart b) u v (0 : Tensor) y -
      quarticPacketComponent (site.chart b) u v (linearStrain (I := IM) site.σ site.reference P.field) y -
      ∑ a, (Ddata.carrier b a y * Ddata.principal b a u v y).re) z k site.δ (Ddata.meanError b z k * (‖u‖ * ‖v‖)) := by
    have hEq : (fun y =>
        quarticPacketComponent (site.chart b) u v (0 : Tensor) y -
        quarticPacketComponent (site.chart b) u v (linearStrain (I := IM) site.σ site.reference P.field) y -
        ∑ a, (Ddata.carrier b a y * Ddata.principal b a u v y).re) = fun _ : X => (0 : ℝ) := by
      funext y
      change quarticPacketComponent (site.chart b) u v 0 y -
        quarticPacketComponent (site.chart b) u v (linearStrain (I := IM) site.σ site.reference W.mean) y -
        ∑ _a : Fin W.count, ((1 : ℂ) * 0).re = 0
      rw [hMean, transport_zero_strain site.reference site.smooth site.σ]
      simp [quarticPacketComponent]
    rw [hEq]
    simpa only [Ddata, zero_mul] using (transport_zero_jet z k site.δ).some
  have hσNe : site.σ ≠ 0 := mul_ne_zero site.scale.property.ne' site.slope_ne
  have hModes (a : Fin W.count) :
      QuarticModeGerm (V a) site.reference (site.chart b) u v z k site.σ site.δ (Ddata.wavelength a)
        (Ddata.packetError b z k a * (‖u‖ * ‖v‖)) (Ddata.carrier b a) (Ddata.principal b a u v) :=
    (primaryModeGerm_of_homogeneous_strain (V a) site.reference site.smooth (site.chart b) u v z k
      site.σ site.δ (W.wavelength a) (err a * (‖u‖ * ‖v‖)) hσNe (hWaveNe a)
      (fun _ => (1 : ℂ)) (fun _ => one_ne_zero) (hStrain a u v).some).some
  have hSlot := quarticWeightSlot_of_componentGerms Ddata b (0 : Tensor)
    site.reference (site.chart b) site.σ site.δ u v z k P V hMeanJet hModes
  rw [hFromEq] at hSlot
  simpa only [Ddata, zero_add] using hSlot

/-- **Zero-`Coefficients/` Band-0 `QuarticWeightPrices 0 0 ... 1 1` Assembler** for transported primaries. -/
def transport_quarticWeightPrices_stage0 {stage : ℕ}
    (site : MixedPhysicalSite Key «ι» n M) (par : PhysicalFeedbackParameters n stage)
    (W : QuarticWeight n M) (m : ℕ) (b : «ι») (z : X)
    (hMean : W.mean = 0) (hWaveNe : ∀ a, W.wavelength a ≠ 0)
    (packetPrice : Fin W.count → ℝ)
    (hNative : ∀ a, NativePacketBound (site.chart b) z (m + 2) site.δ (W.realField a) (packetPrice a))
    (C_nat : ℝ) (hVelSum : ∑ a, packetPrice a ≤ C_nat * site.amplitude ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)))
    (hVelAbsorb : C_nat * site.amplitude ^ (1 / 100 : ℝ) ≤ 1)
    (err : ℕ → Fin W.count → ℝ)
    (hStrain : ∀ k ≤ m, ∀ a u v, Nonempty (QuarticComponentJet (fun y =>
      quarticPacketComponent (site.chart b) u v
        (linearStrain (I := IM) site.σ site.reference (W.realField a)) y)
      z k site.δ (err k a * (‖u‖ * ‖v‖))))
    (C_err : ℝ) (hErrSum : ∀ k ≤ m, ∑ a, err k a ≤ C_err * site.amplitude ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β))
    (hErrAbsorb : C_err * site.amplitude ^ (1 / 4 : ℝ) ≤ 1) :
    QuarticWeightPrices 0 (0 : Tensor) W site.reference (site.chart b) z m
      (Real.sqrt site.amplitude) site.σ site.amplitude site.δ 1 1 where
  meanPrice := 0
  packetPrice := packetPrice
  errorPrice := fun k => ∑ a, err k a
  mean := by rw [hMean]; exact transport_zero_native (site.chart b) z (m + 2) site.δ
  packet := hNative
  degree := by
    rw [Fin.val_zero, zero_add, pow_one, abs_of_nonneg (Real.sqrt_nonneg _), zero_add,
      Nat.cast_zero, zero_add, mul_zero, zero_div, Real.rpow_zero, mul_one, one_mul]
    exact transport_degree_margin_core par site.positive site.small
      (transport_three_halves_beta_bounds par).2.1 hVelSum hVelAbsorb
  error := fun k hk => by
    rw [Fin.val_zero, zero_add, pow_one, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact transport_strain_error_absorb par site.positive site.small (hErrSum k hk) hErrAbsorb
  slot := fun k hk u v => ⟨transport_homogeneous_slot site W hMean hWaveNe b z k (err k) (hStrain k hk) u v⟩

/-- **Zero-`Coefficients/` Band-1 `Stage0MarginPrices ... 1 1 (1/80)` Assembler** for transported primaries. -/
def transport_stage0MarginPrices {stage : ℕ}
    (site : MixedPhysicalSite Key «ι» n M) (par : PhysicalFeedbackParameters n stage)
    (W : QuarticWeight n M) (m : ℕ) (b : «ι») (z : X)
    (hMean : W.mean = 0) (hWaveNe : ∀ a, W.wavelength a ≠ 0)
    (packetPrice : Fin W.count → ℝ)
    (hNative : ∀ a, NativePacketBound (site.chart b) z (m + 2) site.δ (W.realField a) (packetPrice a))
    (C_nat : ℝ) (hVelSum : ∑ a, packetPrice a ≤ C_nat * site.amplitude ^ (-((3 / 2 : ℝ) * (n : ℝ) * par.β)))
    (hVelAbsorb : C_nat * site.amplitude ^ (1 / 100 : ℝ) ≤ 1)
    (err : ℕ → Fin W.count → ℝ)
    (hStrain : ∀ k ≤ m, ∀ a u v, Nonempty (QuarticComponentJet (fun y =>
      quarticPacketComponent (site.chart b) u v
        (linearStrain (I := IM) site.σ site.reference (W.realField a)) y)
      z k site.δ (err k a * (‖u‖ * ‖v‖))))
    (C_err : ℝ) (hErrSum : ∀ k ≤ m, ∑ a, err k a ≤ C_err * site.amplitude ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β))
    (hErrAbsorb : C_err * site.amplitude ^ (1 / 4 : ℝ) ≤ 1) :
    Stage0MarginPrices W site.reference (site.chart b) z m site.σ site.amplitude site.δ 1 1 (1 / 80 : ℝ) where
  meanPrice := 0
  packetPrice := packetPrice
  errorPrice := fun k => ∑ a, err k a
  mean := by rw [hMean]; exact transport_zero_native (site.chart b) z (m + 2) site.δ
  packet := hNative
  degree := by
    rw [zero_add, one_mul]
    exact transport_degree_margin_core par site.positive site.small
      (transport_three_halves_beta_bounds par).1 hVelSum hVelAbsorb
  error := fun k hk => transport_strain_error_absorb par site.positive site.small (hErrSum k hk) hErrAbsorb
  slot := fun k hk u v => ⟨transport_homogeneous_slot site W hMean hWaveNe b z k (err k) (hStrain k hk) u v⟩

/-- Active-mode sum helper converting a per-mode `h^2` strain bound into `hErrSum`
`∑ a, err a ≤ (C_cov * M_mag * Q) * h ^ (2 - (3 / 2) * n * par.β)`. -/
theorem transport_active_strain_sum_of_mode_bound {stage N : ℕ} {h C_cov M_mag Q : ℝ}
    (par : PhysicalFeedbackParameters n stage) (hh : 0 < h)
    (hM : 0 ≤ M_mag) (hQ : 0 ≤ Q)
    (occ : Finset (Fin N))
    (hCard : (occ.card : ℝ) ≤ C_cov * h ^ (-(2 * (n : ℝ) * par.β)))
    (mag : Fin N → ℝ) (hMag : ∀ a, mag a ≤ M_mag * h ^ ((n : ℝ) * par.β / 2)) :
    (∑ a : Fin N, if a ∈ occ then mag a * (Q * h ^ (2 : ℝ)) else 0) ≤
      (C_cov * M_mag * Q) * h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β) := by
  have hQ2 : 0 ≤ Q * h ^ (2 : ℝ) := mul_nonneg hQ (Real.rpow_nonneg hh.le _)
  have hSumEq : (∑ a : Fin N, if a ∈ occ then mag a * (Q * h ^ (2 : ℝ)) else 0) =
      ∑ a ∈ occ, mag a * (Q * h ^ (2 : ℝ)) := by
    rw [← Finset.sum_filter]; congr 1; ext a; simp
  have hPow : h ^ (-(2 * (n : ℝ) * par.β)) * (h ^ ((n : ℝ) * par.β / 2) * h ^ (2 : ℝ)) =
      h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β) := by
    rw [← Real.rpow_add hh, ← Real.rpow_add hh]; congr 1; ring
  rw [hSumEq]
  calc
    ∑ a ∈ occ, mag a * (Q * h ^ (2 : ℝ))
        ≤ ∑ _a ∈ occ, (M_mag * h ^ ((n : ℝ) * par.β / 2)) * (Q * h ^ (2 : ℝ)) :=
          Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hMag a) hQ2
    _ = (occ.card : ℝ) * ((M_mag * Q) * (h ^ ((n : ℝ) * par.β / 2) * h ^ (2 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (C_cov * h ^ (-(2 * (n : ℝ) * par.β))) *
          ((M_mag * Q) * (h ^ ((n : ℝ) * par.β / 2) * h ^ (2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = (C_cov * M_mag * Q) * (h ^ (-(2 * (n : ℝ) * par.β)) *
          (h ^ ((n : ℝ) * par.β / 2) * h ^ (2 : ℝ))) := by ring
    _ = (C_cov * M_mag * Q) * h ^ (2 - (3 / 2 : ℝ) * (n : ℝ) * par.β) := by rw [hPow]

/-- Pure Stage-A amplitude cap absorbing BOTH `C_nat * h ^ (1 / 100) ≤ 1` and `C_err * h ^ (1 / 4) ≤ 1`. -/
theorem exists_transport_margin_absorption_cap (C_nat C_err : ℝ) :
    ∃ cap : Pos, (cap : ℝ) ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h ≤ (cap : ℝ) →
        C_nat * h ^ (1 / 100 : ℝ) ≤ 1 ∧ C_err * h ^ (1 / 4 : ℝ) ≤ 1 := by
  obtain ⟨c1, hc1, h1⟩ := mk_rpow_absorb_cap C_nat (1 / 100 : ℝ) (by norm_num)
  obtain ⟨c2, hc2, h2⟩ := mk_rpow_absorb_cap C_err (1 / 4 : ℝ) (by norm_num)
  refine ⟨⟨min c1 c2, lt_min c1.property c2.property⟩, (min_le_left _ _).trans hc1,
    fun h hh hle => ⟨h1 h hh (hle.trans (min_le_left _ _)), h2 h hh (hle.trans (min_le_right _ _))⟩⟩

end TransportPrimaryPrices

#print axioms normalizedCoefficients_get_eq_head
#print axioms exists_normalizedCoefficients_gradeMatched_jet_bound
#print axioms exists_normalizeHistory_gradeMatched_bound
#print axioms globalNativeTaylorMark_mem_compactMarkBox_weighted
#print axioms transport_gap_absorption_cap
#print axioms exists_multiSheet_resonanceFree_subBall
#print axioms subBall_openStrata_reserve_and_pullback
#print axioms weightedJetBound_to_meanObservationPrice
#print axioms transport_stage0_materialGridMeanData_of_neumann_and_quadrature
#print axioms univGrowingMenu_observed_native_bound
#print axioms transport_quarticWeightPrices_stage0
#print axioms transport_stage0MarginPrices
#print axioms transport_active_strain_sum_of_mode_bound
#print axioms exists_transport_margin_absorption_cap

end CriticalEmbedding.Feedback.Neon2TransportRoomSolver
