import CriticalEmbedding.Coefficients.NativePreterminalGramElection
import CriticalEmbedding.Coefficients.NativePrefixChartMaterials

/-! Prices of the carried coordinate columns on the actual preterminal
history. Every stage, both fitted differentials, and the finite graph
used by the horizontal polar are taken from the original placement. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Manifold Function GlobalEmbedding.Paper
open Installation Installation.NativeAccelerationJets Installation.FiniteInstallationFamily
  Installation.FiniteStageMetricBudget
  Convergence Convergence.Smoothing Stress
open scoped Classical BigOperators ContDiff Topology InnerProductSpace

variable {n m d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M]
  {«ι» : Type*} [Fintype «ι»] {Reg Res Mode : Type*}
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E d
local notation "IM" => 𝓘(ℝ,X)
local notation "N" => criticalDim n
local notation "Eₙ" => CriticalEmbedding.E N

variable {atlas : BufferedScalarAtlas «ι» n M} (U : PrefixChartCollars atlas m)
  (data : Recipe M m 4) (J : ℕ) (room : d+(m+1)=criticalDim n) (f : M → CriticalEmbedding.E d)

private theorem prefix_domain_first (i : «ι») (a : ℕ) (ha : a≤m) :
    U.domain i a⊆U.domain i 0 := by
  induction a with
  | zero => exact Subset.rfl
  | succ a ih =>
    let t : Fin m := ⟨a,by omega⟩
    exact ((U.next_inside i t).trans (U.stage_inside i t)).trans (ih (by omega))

private theorem prefix_previous_le (base : FiniteInstallationFamily.Scale) (r : Fin m → FiniteInstallationFamily.Scale)
    (down : ∀ i,(r i:ℝ)≤previousWidth base r i.val) (j : ℕ) (hj : j≤m) :
    (previousWidth base r j:ℝ)≤base := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    let t : Fin m := ⟨j,by omega⟩
    rw [show j+1=t.val+1 from rfl,previousWidth_succ]
    exact (down t).trans (ih (by omega))

variable (upper lower P C H : ℝ)

/-- For any later table whose original coordinate bill is H, obtain the
actual carried bill before choosing a graph or a single radius. -/
theorem paid_prefix_slot_transport
    (hf : ContMDiff IM 𝓘(ℝ,Y) ∞ f) (inj : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Y) f x))
    (ordinary : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase j))
    (pulseSmooth : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (weightReg : ∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.weight i))
    (weightBound : ∀ i x,|data.weight i x|≤1) (hl : 0<lower) (hP : 0≤P) (hC : 0≤C) (hH : 0≤H) :
    ∃ cost : «ι» → ℝ,(∀ l,0<cost l) ∧ ∀ (u : M → Y) (height : M → CriticalEmbedding.E (m+1)) (δ : ℝ)
      (hu : ContMDiff IM 𝓘(ℝ,Y) ∞ u) (iu : ∀ x,Injective (mfderiv IM 𝓘(ℝ,Y) u x))
      (hh : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (m+1)) ∞ height) (door : ProjectionDoor (n := n) f u)
      (weak : Fin 4 → M → Y) (mem : ∀ i x,data.weight i x≠0 → weak i x∈normalSpace (I:=IM) f x)
      (unit : ∀ i x,data.weight i x≠0 → inner ℝ (weak i x) (weak i x)=1),
      let init := initialHeightGraph room δ u height
      let bank := actualHeightColumns room data f u height δ iu door weak mem
      ContMDiff IM 𝓘(ℝ,Eₙ) ∞ init → ∃ cutoff> (0:ℝ),cutoff≤1 ∧
      ∀ (base : FiniteInstallationFamily.Scale),(base:ℝ)≤cutoff → ∀ (r : Fin m → FiniteInstallationFamily.Scale) (p tEnd : FiniteInstallationFamily.Scale)
        (t : Fin (m+1) → ℝ) (τ target A err : ℝ),
        NativePrefixPayment U data bank init J t τ target A base r p tEnd →
        FixedPrefixChartPrices U data bank init J t τ target A base r p upper lower P C err →
        let L := A/(base:ℝ)
        let μ := fun i => L*(r i:ℝ)
        let st := realize (n:=n) data bank init r μ p (L*(p:ℝ))
        ∃ doors : ∀ j≤m,ProjectionDoor (n:=n) (st j).F (st (j+1)).F,
        let Q := sameHistoryTerminalWeakIsometry room data f u height δ hu hh iu door weak mem weightBound unit
          r μ p (L*(p:ℝ)) doors
        ∀ (l : «ι») (rows : Finset Res)
          (T : TerminalFourierData Reg Res Mode X (fun y => normalSpace (I:=IM) f ((atlas.chart l).symm y)))
          (S : Set X), S⊆U.patch l →
          let loc := realize (n:=n) (data.inChart (atlas.chart l)) (bank.inChart (atlas.chart l))
            (init ∘ ((atlas.chart l).symm : X → M)) r μ p (L*(p:ℝ)) (m+1)
          let slot := fun (i : ↥rows) (tag : Bool × Fin 2) (y : X) =>
            if tag.1 then T.sinAccel i y tag.2 else T.cosAccel i y tag.2
          (∀ i tag c,JetBudget (J+1) p (U.patch l) S (fun y => (slot i tag y : Y) c) H) →
          ∀ i tag, JetBudget (J+1) p (U.patch l) S
            (loc.read (fun y => actualHeightWeakReader room f u door ((atlas.chart l).symm y) (slot i tag y))) (cost l) ∧
            JetBudget (J+1) p (U.patch l) S (fun y => Q ((atlas.chart l).symm y) (slot i tag y)) (cost l) := by
  classical
  let ordinaryPhase (l : «ι») := (data.inChart (atlas.chart l)).phase
  let finalPhase (l : «ι») := (data.inChart (atlas.chart l)).pulsePhase
  have sm (l : «ι») (i : Fin m) : ContDiffOn ℝ ∞ (ordinaryPhase l i) (U.domain l 0) :=
    ((ordinary i).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart l))).contDiffOn.mono
      (U.domain_target l 0)
  have ps (l : «ι») : ContDiffOn ℝ ∞ (finalPhase l) (U.domain l m) :=
    (pulseSmooth.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart l))).contDiffOn.mono
      (U.domain_target l m)
  obtain ⟨bill,positive,buy⟩ := exists_same_history_residual_slot_prices
    (Reg:=Reg) (Res:=Res) (Mode:=Mode) (k:=4) J room atlas.chart atlas.smoothChart U.initial
    (fun l => (atlas.chart l).target) U.initial_compact (fun l => (atlas.chart l).open_target)
    U.initial_target (fun _ => Subset.rfl) ordinaryPhase finalPhase U.domain U.compactStage U.domain_open
    U.stage_compact U.stage_inside U.next_inside U.starts_inside sm U.pulse U.patch U.pulse_compact
    U.pulse_domain ps U.patch_open U.patch_pulse upper lower P C 2 hl hP hC (by norm_num)
  let sumCost (l : «ι») := ∑ _i : Fin d,(2:ℝ)^(J+1)*H*bill l
  have snn (l : «ι») : 0≤sumCost l := Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (mul_nonneg (by positivity) hH) (positive l).le)
  obtain ⟨wmax,hwmax,wone,weights⟩ := U.pulse_weight_prices data.weight weightReg weightBound (J+1)
  refine ⟨fun l => 1+sumCost l,fun l => add_pos_of_pos_of_nonneg zero_lt_one (snn l),?_⟩
  intro u height δ hu iu hh door weak mem unit init bank hinit
  obtain ⟨umax,humax,uone,columns⟩ := buy f u height δ hf inj hu iu hh door hinit
  refine ⟨min umax wmax,lt_min humax hwmax,(min_le_left _ _).trans uone,?_⟩
  intro base hbase r p tEnd t τ target A err payment prices L μ st
  have cancel (a : ℝ) : L*((base:ℝ)*a)=A*a := by
    dsimp only [L]
    rw [←mul_assoc,div_mul_cancel₀ _ base.property.ne']
  have ord : μ=(fun i : Fin m => A*prefixRatio t (Fin.castSucc i)) := funext fun i => by
    change L*(r i:ℝ)=_
    rw [payment.ordinary_width i,cancel]
  have pulse : L*(p:ℝ)=A*prefixRatio t (Fin.last m) := by rw [payment.pulse_width,cancel]
  have doors : ∀ j≤m,ProjectionDoor (n:=n) (st j).F (st (j+1)).F := by
    dsimp only [st]
    rw [ord,pulse]
    exact payment.doors
  refine ⟨doors,?_⟩
  intro Q l rows T S obs loc slot coords i tag
  obtain ⟨cap,read⟩ := prices.2
  have scale := prefix_previous_le base r payment.ordinary_nesting m le_rfl
  have carried := columns base (hbase.trans (min_le_left _ _)) data weak mem weightBound unit r p L err
    payment.ordinary_nesting payment.pulse_nesting doors (fun l => by
      have stage := prices.1 l
      have h := (read l).2
      rw [←ord,←pulse] at h
      refine ⟨rfl,rfl,stage,?_,?_,?_,?_,?_⟩
      · simpa only [realize,if_neg (Nat.not_succ_le_self m)] using h.post_smooth
      · simpa only [realize,if_neg (Nat.not_succ_le_self m)] using h.first_bound
      · simpa only [realize,if_neg (Nat.not_succ_le_self m)] using h.derivative_gap
      · intro a
        have bought := (weights base (hbase.trans (min_le_right _ _)) l 2 le_rfl).1 a
        have inc := prefix_domain_first U l m le_rfl
        refine ⟨bought.1.mono inc,bought.2.1,?_⟩
        intro j hj x hx
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (previousWidth base r m).property.le scale j)
          (norm_nonneg _)).trans (bought.2.2 j hj x (inc (U.pulse_domain l (U.patch_pulse l hx))))
      · simpa only [realize,if_neg (Nat.not_succ_le_self m)] using h.after)
  have output := carried l rows T S obs (fun _ _ _ => H) coords i tag
  have pay : sumCost l≤1+sumCost l := le_add_of_nonneg_left zero_le_one
  exact ⟨output.1.le pay,output.2.le pay⟩

#print axioms paid_prefix_slot_transport
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
