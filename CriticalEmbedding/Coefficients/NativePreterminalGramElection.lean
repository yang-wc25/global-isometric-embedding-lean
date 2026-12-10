import CriticalEmbedding.Coefficients.NativeFundedPostFrame
import CriticalEmbedding.Coefficients.NativeFundedSeedStarts
import CriticalEmbedding.Coefficients.NativePrefixChartReadings
import CriticalEmbedding.Endpoint.NativeInstallationEntry

/-! The finite-family estimates select the ordinary and pulse ratios
before the responding map. On the actual buffered atlas they return
the signed prefix Gram price in the coordinates of the correction
entry, together with the successive projection doors. -/

noncomputable section
open Function Set Manifold Topology Bundle GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.NativeAccelerationJets Installation.PolarGap
  Installation.FiniteInstallationFamily Installation.FiniteStageMetricBudget Endpoint
  Convergence Convergence.Smoothing

variable {n m k : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {«ι» : Type*} [Fintype «ι»]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
variable {atlas : BufferedScalarAtlas «ι» n M} (U : PrefixChartCollars atlas m)
  (data : Recipe M m k) (bank : InitialColumns M (criticalDim n) m k) (F : M → Y)
  (J : ℕ) (t : Fin (m+1) → ℝ) (τ target A : ℝ) (base : Scale)
  (width : Fin m → Scale) (pulse terminal : Scale)
local notation "ratio" => (fun i : Fin m => prefixRatio t i.castSucc)
local notation "pRatio" => prefixRatio t (Fin.last m)
local notation "tRatio" => totalRatio τ t
local notation "slopes" => (fun i : Fin m => A*ratio i)
local notation "pSlope" => (A*pRatio)
local notation "tSlope" => (A*tRatio)
local notation "sequence₀" => realize (n := n) data bank F width slopes pulse pSlope

/-- Quantitative output for the literal map in the critical target. -/
structure NativePrefixPayment : Prop where
  ordinary_width : ∀ i,(width i:ℝ)=(base:ℝ)*ratio i
  pulse_width : (pulse:ℝ)=(base:ℝ)*pRatio
  terminal_width : (terminal:ℝ)=(base:ℝ)*tRatio
  terminal_to_pulse : (terminal:ℝ)=(pulse:ℝ)*τ
  ordinary_nesting : ∀ i,(width i:ℝ)≤previousWidth base width i.val
  pulse_nesting : (pulse:ℝ)≤previousWidth base width m
  terminal_below_pulse : (terminal:ℝ)≤pulse
  terminal_below_base : (terminal:ℝ)≤base
  smooth_immersed : ∀ j,ContMDiff IM 𝓘(ℝ,Y) ∞ (sequence₀ j).F ∧
    ∀ x,Injective (mfderiv IM 𝓘(ℝ,Y) (sequence₀ j).F x)
  doors : ∀ j≤m,ProjectionDoor (n := n) (sequence₀ j).F (sequence₀ (j+1)).F
  carries : ∀ j,Carries (n := n) F (sequence₀ j)
  prefix_gram : ∀ i,JetBudget J pulse (U.patch i) (U.patch i)
    (nativePrefixGramError data bank F width slopes pulse pSlope (atlas.chart i)) (target*tSlope^2)
  chart_readings : ∃ upper : ℝ,∃ lower>0,∃ C>0,∃ cap : ℝ,∀ i,
    cap≤τ^2*target/((m:ℝ)+2) ∧ PrefixChartReadings data bank F (atlas.chart i) (U.patch i)
      J width pulse slopes pSlope (A/(base:ℝ)) upper lower C cap

/-- This is the list of native bounds required at the initial radius.
The ordinary start uses the actual weighted weak columns. -/
def PrefixInitialData (upper lower R error : ℝ) : Prop :=
  ∀ i,let c := atlas.chart i
    let d := data.inChart c
    let b := bank.inChart c
    let O := U.domain i 0
    OrdinaryStart J d b (fun j x => d.weight j x • b.weak j x) (F ∘ (c.symm : X → M)) O base
        (A/(base:ℝ)) upper lower R error ∧
      (∀ j,ContDiffOn ℝ ∞ (d.weight j) O ∧ WeightedJetBound (J+3) base O (d.weight j) R) ∧
      ContDiffOn ℝ ∞ d.pulseAmplitude O ∧ WeightedJetBound (J+3) base O d.pulseAmplitude R ∧
      ∀ x∈U.patch i,∑ j,d.weight j x=1

/-- The same two preterminal prices bound the entire array of ordinary
shape estimates and all chart readings of the final pulse. -/
def FixedPrefixChartPrices (upper lower P C error : ℝ) : Prop :=
  (∀ i j,j≤m → let e := atlas.chart i
    let d := data.inChart e
    let b := bank.inChart e
    OrdinaryPrefixBound J j d b (fun a y => d.weight a y • b.weak a y)
      (F ∘ (e.symm : X → M)) (U.domain i) base width (A/(base:ℝ)) upper lower error P) ∧
  ∃ cap : ℝ,∀ i,cap≤τ^2*target/((m:ℝ)+2) ∧
    PrefixChartReadings data bank F (atlas.chart i) (U.patch i) J width pulse slopes pSlope
      (A/(base:ℝ)) upper lower C cap

/-- Displacements in the physical units of the incoming graph, on every
prefix of this very realization. The position estimate retains the
absolute base width. -/
def PrefixC1Displacement (fee : ℝ) : Prop :=
  ∀ j : ℕ, (∀ x,‖(sequence₀ j).F x-F x‖≤fee*A*(base:ℝ)) ∧
    ∀ i y,y∈U.patch i → ‖fderiv ℝ ((sequence₀ j).F ∘ ((atlas.chart i).symm : X → M)) y-
      fderiv ℝ (F ∘ ((atlas.chart i).symm : X → M)) y‖≤fee*A

private theorem first_jet_price {r : Scale} {O : Set X} {F : X → ℝ} {R : ℝ} {j : ℕ}
    (hj : 1≤j) (h : WeightedJetBound j r O F R) : WeightedJetBound 1 r O F R :=
  ⟨h.1,fun k hk y hy => h.2 k (hk.trans hj) y hy⟩

theorem PrefixChartCollars.patch_subset_domain (i : «ι») {j : ℕ} (hj : j≤m) :
    U.patch i⊆U.domain i j := by
  have down (k : ℕ) (hjk : j≤k) (hkm : k≤m) : U.domain i k⊆U.domain i j := by
    induction k with
    | zero =>
      have z : j=0 := by omega
      subst j
      exact Subset.rfl
    | succ k ih =>
      by_cases eq : j=k+1
      · subst j
        exact Subset.rfl
      · let a : Fin m := ⟨k,by omega⟩
        exact ((U.next_inside i a).trans (U.stage_inside i a)).trans (ih (by omega) (by omega))
  exact (U.patch_pulse i).trans ((U.pulse_domain i).trans (down m hj le_rfl))

/-- The ordinary reserve, the pulse price and the upper amplitude are
fixed before the desired terminal error or terminal/pulse ratio. -/
theorem elect_native_preterminal_early_height
    (phase : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase j))
    (phasePulse : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (upper lower R : ℝ) (hl : 0<lower) (hR : 0≤R) :
    ∃ P> (0:ℝ),∃ C>0,∃ fee>0,∃ maxA>0,∀ target>0,∀ τ∈Ioc (0:ℝ) 1,
      ∃ t : Fin (m+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ err> (0:ℝ),
        ∀ A∈Ioc 0 (min 1 maxA),∀ (bank : InitialColumns M (criticalDim n) m k) (F : M → Y),
        bank.Valid (n := n) data F → ∀ base : Scale,(base:ℝ)≤1 →
        PrefixInitialData U data bank F J A base upper lower R err →
        ∃ (width : Fin m → Scale) (pulse terminal : Scale),
          NativePrefixPayment U data bank F J t τ target A base width pulse terminal ∧
          FixedPrefixChartPrices U data bank F J t τ target A base width pulse upper lower P C err ∧
          PrefixC1Displacement U data bank F t A base width pulse fee := by
  let ph (i : «ι») := (data.inChart (atlas.chart i)).phase
  let ps (i : «ι») := (data.inChart (atlas.chart i)).pulsePhase
  have inverse (i : «ι») := contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart i)
  have sm (i : «ι») (j : Fin m) : ContDiffOn ℝ ∞ (ph i j) (U.domain i 0) :=
    ((phase j).comp_contMDiffOn (inverse i)).contDiffOn.mono (U.domain_target i 0)
  have sp (i : «ι») : ContDiffOn ℝ ∞ (ps i) (U.domain i m) :=
    (phasePulse.comp_contMDiffOn (inverse i)).contDiffOn.mono (U.domain_target i m)
  obtain ⟨P,hP,C,hC,amax,ha,all⟩ :=
    covered_history_early_prices (dv := criticalDim n) (k := k) J ph ps
      atlas.chart atlas.smoothChart U.domain U.compactStage U.domain_open U.stage_compact U.stage_inside
      U.next_inside (fun i => U.domain_target i 0) sm U.pulse U.pulse_compact U.pulse_domain sp
      U.patch U.patch_open U.patch_pulse U.covers upper lower R hl hR
  obtain ⟨fee,hfee,close⟩ := exists_finite_history_c1_closeness (dv:=criticalDim n) (k:=k)
    ph ps atlas.chart U.domain U.compactStage U.domain_open U.stage_compact U.stage_inside U.next_inside
    sm U.pulse U.pulse_compact U.pulse_domain sp U.patch U.patch_open U.patch_pulse U.covers upper lower R P hl hR hP.le
  refine ⟨P,hP,C,hC,fee,hfee,amax,ha,?_⟩
  intro target goal τ tau
  obtain ⟨t,ht,error,he,install⟩ := all target τ goal tau.1 tau.2
  refine ⟨t,ht,error,he,?_⟩
  intro A hA bank F valid base hbase start
  obtain ⟨r,p,e,hr,hp,htm,divides,steps,_,pulseStepBound,down,solve⟩ :=
    install A error hA.1 hA.2 le_rfl data (fun _ => rfl) (fun _ => rfl) bank F valid base hbase
  obtain ⟨smooth,doors,carried,paid⟩ := solve start
  let L := A/(base:ℝ)
  have cancel (x : ℝ) : L*((base:ℝ)*x)=A*x := by
    dsimp only [L]
    rw [←mul_assoc,div_mul_cancel₀ _ base.property.ne']
  have ordinary : (fun i : Fin m => L*(r i:ℝ))=(fun i : Fin m => A*prefixRatio t i.castSucc) := by
    funext i
    rw [hr i,cancel]
  have pulseSlope : L*(p:ℝ)=A*prefixRatio t (Fin.last m) := by rw [hp,cancel]
  have termSlope : L*(e:ℝ)=A*totalRatio τ t := by rw [htm,cancel]
  have bound : prefixRatio t (Fin.last m)≤1 := Finset.prod_le_one₀
    (fun i _ => (ht i).1.le) (fun i _ => (ht i).2)
  have pb : (p:ℝ)≤base := hp.trans_le (by simpa only [mul_one] using mul_le_mul_of_nonneg_left bound base.property.le)
  let cap := C*(accumulated base r L error m+(p:ℝ)/(previousWidth base r m:ℝ)+L*(p:ℝ))
  have allCharts (i : «ι») : cap≤τ^2*target/((m:ℝ)+2) ∧ PrefixChartReadings data bank F
      (atlas.chart i) (U.patch i) J r p (fun j => A*prefixRatio t j.castSucc)
      (A*prefixRatio t (Fin.last m)) L upper lower C cap := by
    obtain ⟨⟨before,after,stages,shape,_,first,regular,gap,inventory⟩,small,_⟩ := paid i
    have chartRead : PrefixChartReadings data bank F (atlas.chart i) (U.patch i) J r p
        (fun j => L*(r j:ℝ)) (L*(p:ℝ)) L upper lower C cap := by
      apply prefixChartReadings_of_realization (r₀ := base) (P := P) (e₀ := error) (Ω := U.domain i)
      · exact (U.patch_pulse i).trans (U.pulse_domain i)
      · exact before m le_rfl
      · exact after
      · rfl
      · exact stages m le_rfl
      · simpa only [realize,if_neg (Nat.not_succ_le_self m)] using shape
      · simpa only [realize,if_neg (Nat.not_succ_le_self m)] using first
      · simpa only [realize,if_neg (Nat.not_succ_le_self m)] using regular
      · intro y hy
        simpa only [realize,if_neg (Nat.not_succ_le_self m)] using (gap y hy).1
      · intro y hy
        simpa only [realize,if_neg (Nat.not_succ_le_self m)] using (gap y hy).2
      · simpa only [realize,if_neg (Nat.not_succ_le_self m)] using inventory
    exact ⟨small,by simpa only [ordinary,pulseSlope] using chartRead⟩
  have nativeCost := close J A error hA.1 (hA.2.trans (min_le_left _ _)) data
    (fun _ => rfl) (fun _ => rfl) bank F base r p hbase (fun i => (steps i).2) pulseStepBound
  have cost := nativeCost (by
    intro i
    obtain ⟨beg,weight,pulseSmooth,pulseBound,_⟩ := start i
    obtain ⟨⟨before,after,stage,_⟩,_,_⟩ := paid i
    have firstOrd : 1≤ordinaryGrade J m 0 := by unfold ordinaryGrade; omega
    have firstPulse : 1≤J+3 := by omega
    refine ⟨fun j => ⟨(beg.amplitude j).1,first_jet_price firstOrd (beg.amplitude j).2⟩,
      fun j => ⟨(weight j).1,first_jet_price firstPulse (weight j).2⟩,
      pulseSmooth,first_jet_price firstPulse pulseBound,stage,?_⟩
    intro j hj
    by_cases early : j≤m
    · exact ((before j early).map_eq).mono (U.patch_subset_domain i early)
    · have last : j=m+1 := by omega
      subst j
      exact after.map_eq)
  refine ⟨r,p,e,⟨hr,hp,htm,divides,(fun i => (steps i).2),pulseStepBound,down,down.trans pb,?_,?_,?_,?_,upper,lower,hl,C,hC,cap,allCharts⟩,
    ⟨?_,cap,allCharts⟩,?_⟩
  · simpa only [←ordinary,←pulseSlope] using smooth
  · simpa only [←ordinary,←pulseSlope] using doors
  · simpa only [←ordinary,←pulseSlope] using carried
  · intro i
    have price := native_prefix_gram_price data bank F r (fun i => L*(r i:ℝ)) p (L*(p:ℝ))
      (atlas.chart i) (U.patch i) J target (L*(e:ℝ)) (paid i).2.2
    simpa only [ordinary,pulseSlope,termSlope] using price
  · exact fun i => (paid i).1.2.2.1

  · intro j
    simpa only [←ordinary,←pulseSlope] using cost j

/-- The same stage prices with the position estimate omitted. -/
theorem elect_native_preterminal_early
    (phase : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase j))
    (phasePulse : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (upper lower R : ℝ) (hl : 0<lower) (hR : 0≤R) :
    ∃ P> (0:ℝ),∃ C>0,∃ maxA>0,∀ target>0,∀ τ∈Ioc (0:ℝ) 1,
      ∃ t : Fin (m+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ err> (0:ℝ),
        ∀ A∈Ioc 0 (min 1 maxA),∀ (bank : InitialColumns M (criticalDim n) m k) (F : M → Y),
        bank.Valid (n := n) data F → ∀ base : Scale,(base:ℝ)≤1 →
        PrefixInitialData U data bank F J A base upper lower R err →
        ∃ (width : Fin m → Scale) (pulse terminal : Scale),
          NativePrefixPayment U data bank F J t τ target A base width pulse terminal ∧
          FixedPrefixChartPrices U data bank F J t τ target A base width pulse upper lower P C err := by
  obtain ⟨P,hP,C,hC,fee,hfee,amax,ha,run⟩ :=
    elect_native_preterminal_early_height U data J phase phasePulse upper lower R hl hR
  refine ⟨P,hP,C,hC,amax,ha,?_⟩
  intro target goal τ ht
  obtain ⟨t,ratios,err,positive,purchase⟩ := run target goal τ ht
  refine ⟨t,ratios,err,positive,?_⟩
  intro A hA bank F valid base radius starts
  obtain ⟨r,p,e,paid,fixed,_⟩ := purchase A hA bank F valid base radius starts
  exact ⟨r,p,e,paid,fixed⟩

/-- The ratios and the start tolerance are fixed before an amplitude,
a bank, a placement or an absolute base radius is given. -/
theorem elect_native_preterminal_ratios
    (phase : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (data.phase j))
    (phasePulse : ContMDiff IM 𝓘(ℝ,ℝ) ∞ data.pulsePhase)
    (upper lower R : ℝ) (hl : 0<lower) (hR : 0≤R) (goal : 0<target) (tau : τ∈Ioc 0 1) :
    ∃ t : Fin (m+1) → ℝ,(∀ i,t i∈Ioc 0 1) ∧ ∃ maxA> (0:ℝ),∃ err> (0:ℝ),
      ∀ A∈Ioc 0 (min 1 maxA),∀ (bank : InitialColumns M (criticalDim n) m k) (F : M → Y),
        bank.Valid (n := n) data F → ∀ base : Scale,(base:ℝ)≤1 →
        PrefixInitialData U data bank F J A base upper lower R err →
        ∃ (width : Fin m → Scale) (pulse terminal : Scale),
          NativePrefixPayment U data bank F J t τ target A base width pulse terminal := by
  obtain ⟨_,_,_,_,maxA,ha,early⟩ := elect_native_preterminal_early U data J phase phasePulse upper lower R hl hR
  obtain ⟨t,ht,err,he,pay⟩ := early target goal τ tau
  refine ⟨t,ht,maxA,ha,err,he,?_⟩
  intro A hA bank F valid base small start
  obtain ⟨r,p,e,run,_⟩ := pay A hA bank F valid base small start
  exact ⟨r,p,e,run⟩

#print axioms elect_native_preterminal_early
#print axioms elect_native_preterminal_ratios
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end

noncomputable section
open Set Filter Function Manifold Bundle GlobalEmbedding.Paper
open scoped Topology ContDiff BigOperators Classical InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.PolarGap Installation.FiniteInstallationFamily
  Installation.DonorGramJets Installation.NativeAccelerationJets Installation.PulseStageMetricBudget
  Installation.TerminalShapeBudget Installation.TerminalMetricBudget Endpoint Convergence Convergence.Smoothing

variable {n p m k q J : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E p
local notation "IM" => 𝓘(ℝ,X)
local notation "IY" => 𝓘(ℝ,Y)

variable (data : Recipe M m k) (bank : InitialColumns M p m k) (F : M→Y)
  (e : OpenPartialHomeomorph M X)
local notation "inv" => (e.symm : X→M)
local notation "dᵉ" => data.inChart e
local notation "bᵉ" => bank.inChart e
local notation "Fᵉ" => F ∘ inv

private theorem clip_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j l : ℕ} {s : FiniteInstallationFamily.Scale} {U : Set X} {f : X→E} {v : ℝ} (le : j≤l) (h : WeightedJetBound l s U f v) :
    WeightedJetBound j s U f v := ⟨h.1,fun k hk y hy => h.2 k (hk.trans le) y hy⟩

/-- The early cap bounds every axis of the original post-pulse state.
The current first derivative and its gap come directly from the same
paid PrefixChartReadings. -/
theorem paid_complete_frame_readings (J : ℕ) (φ : Fin m→X→ℝ) (ψ : X→ℝ) (Ω : ℕ→Set X)
    (K : Fin m→Set X) (oΩ : ∀ i,IsOpen (Ω i)) (hK : ∀ i,IsCompact (K i))
    (inside : ∀ i,K i⊆Ω i.val) (nest : ∀ i,Ω (i.val+1)⊆K i)
    (ph : ∀ i,ContDiffOn ℝ ∞ (φ i) (Ω 0)) (Kp : Set X) (compact : IsCompact Kp)
    (ends : Kp⊆Ω m) (ps : ContDiffOn ℝ ∞ ψ (Ω m)) (B a R col : ℝ)
    (ha : 0<a) (hR : 0≤R) (hcol : 0≤col) :
    ∃ fee>0,∃ maxA>0,∀ (data : Recipe M m k) (bank : InitialColumns M p m k) (F : M→Y)
      (e : OpenPartialHomeomorph M X),
      let d := data.inChart e
      let b := bank.inChart e
      let init := F ∘ (e.symm : X→M)
      let weak := fun j x => d.weight j x • b.weak j x
      d.phase=φ → d.pulsePhase=ψ → bank.Valid (n:=n) data F →
      ∀ (S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) F x)
        (base : FiniteInstallationFamily.Scale) (width : Fin m→FiniteInstallationFamily.Scale) (pulse : FiniteInstallationFamily.Scale) (A err stage cap : ℝ) (O : Set X),
      let L := A/(base:ℝ)
      let slope := fun i => L*(width i:ℝ)
      let pr := previousWidth base width m
      let axes := fun (i : Fin q) x => (S (e.symm x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val
      let post := pulseStep (n:=n) d b (ordinaryPrefix (n:=n) d b init width slope m) pulse (L*(pulse:ℝ))
      (base:ℝ)≤1 → 0<A → A≤maxA → (∀ i,(width i:ℝ)≤previousWidth base width i.val) → (pulse:ℝ)≤pr →
      IsOpen O → O⊆Kp → OrdinaryStart J d b weak init (Ω 0) base L B a R err →
      (∀ i,ContDiffOn ℝ ∞ (axes i) (Ω 0) ∧ WeightedJetBound (ordinaryGrade J m 0) base (Ω 0) (axes i) (max R 2) ∧
        ∀ x∈Ω 0,axes i x∈firstJetNormal (fderiv ℝ init x)) →
      (∀ i,ContDiffOn ℝ ∞ (d.weight i) (Ω m) ∧ WeightedJetBound J pr O (d.weight i) R) →
      ContDiffOn ℝ ∞ d.pulseAmplitude (Ω m) → WeightedJetBound J pr O d.pulseAmplitude R →
      OrdinaryPrefixBound J m d b weak init Ω base width L B a err stage →
      PrefixChartReadings data bank F e O J width pulse slope (L*(pulse:ℝ)) L B a col cap →
      ∀ i,ContDiffOn ℝ ∞ (post.read (axes i)) O ∧ WeightedJetBound J pulse O (post.read (axes i)) fee := by
  obtain ⟨fee,pos,maxA,apos,buy⟩ := exists_completePreterminalFrame_prices (p:=p) (q:=q) (k:=k)
    J φ ψ Ω K oΩ hK inside nest ph Kp compact ends ps B a R col ha hR hcol
  refine ⟨fee,pos,maxA,apos,?_⟩
  intro data bank F e d b init weak hφ hψ valid S base width pulse A err stage cap O L slope pr axes post
    unit positive small down pd openO sub start readAxes weights amp ampBudget prefix paid
  have geom := paid_pulse_seed_geometry data bank F e valid prefix
  have eq : realize (n:=n) d b init width slope pulse (L*(pulse:ℝ)) (m+1)=post := by
    simp only [post,realize,if_neg (Nat.not_succ_le_self m)]
  have value := buy d hφ hψ base width pulse A err unit positive small down pd b init axes O openO sub
    start readAxes weights amp ampBudget (fun x hx => (geom x hx).1) (fun x hx => (geom x (ends (sub hx))).2)
    (by simpa only [eq] using paid.post_smooth)
    (by simpa only [eq] using clip_weighted (show J≤J+2 by omega) paid.first_bound)
    (fun x hx => by simpa only [eq] using (paid.derivative_gap x hx).le)
  simpa only [eq] using value

section CompleteWindow

variable {Reg Lab Donor Copy Rest : Type*} [Fintype Lab] [Fintype Donor] [Fintype Copy] [Fintype Rest]
variable {d : ℕ}

/-- The current full reader and the raw held-tensor error are priced on
one actual post-pulse history. The error is the fitted second fundamental
tensor from the prefix reading, with the two frame arguments quantified
before its derivative is taken. -/
theorem paid_complete_held_history (w : Window Reg Lab Donor Copy n d p)
    (names : Fin q ≃ Fin m ⊕ (Unit ⊕ Rest)) (baseData : Recipe M m k) (χ : Fin m→M→ℝ)
    (F : M→Y) (S : ∀ x,CriticalEmbedding.E q →ₗᵢ[ℝ] normalSpace (I:=IM) F x)
    (weak : Fin k→M→Y) (width : Fin m→FiniteInstallationFamily.Scale) (pulse : FiniteInstallationFamily.Scale) (slope : ℝ)
    (e : OpenPartialHomeomorph M X) (he : e∈IsManifold.maximalAtlas IM ∞ M)
    (O : Set X) (opened : IsOpen O) (inside : O⊆e.target) (maps : MapsTo w.point w.domain O)
    (wd : IsOpen w.domain) (obs : w.observations⊆w.domain) (small : (w.scale:ℝ)≤pulse)
    (strong : 1≤w.C) (axisBill cutBill B a col cap : ℝ) (hcut : 0≤cutBill) :
    let data := strengthRecipe baseData χ w.C
    let cols := recipeInitialColumns names F S weak
    let height := fun i => slope*(width i:ℝ)
    let u := slope*(pulse:ℝ)
    let st := realize (n:=n) data cols F width height pulse u
    let bank := cols.inChart e
    let cd := data.inChart e
    let prior := ordinaryPrefix (n:=n) cd bank (F ∘ (e.symm : X→M)) width height m
    let post := pulseStep (n:=n) cd bank prior pulse u
    let axes := fun (i : Fin q) x => (S (e.symm x) ((EuclideanSpace.basisFun (Fin q) ℝ) i)).val
    ∀ (valid : cols.Valid (n:=n) data F) (doors : ∀ j≤m,ProjectionDoor (n:=n) (st j).F (st (j+1)).F),
      PrefixChartReadings data cols F e O J width pulse height u slope B a col cap →
      (∀ i, ContDiffOn ℝ ∞ (post.read (axes i)) O ∧ WeightedJetBound J pulse O (post.read (axes i)) axisBill) →
      (∀ i, JetBudget J pulse O (w.point '' w.observations) (χ i ∘ (e.symm : X→M)) cutBill) →
      (∀ i,ContDiffOn ℝ ∞ (cd.phase i) O) → ContDiffOn ℝ ∞ cd.pulsePhase O →
      let frame := realizedRecipeFrame names baseData χ w.C F S weak width height pulse u e.symm w.point valid doors
      JetBudget J nativeScale w.domain w.observations (frame.reader w.C) ((q:ℝ)*((2:ℝ)^J*(1+cutBill)*axisBill)) ∧
        JetBudget J pulse O (w.point '' w.observations)
          (oldError ((st (m+1)).F ∘ (e.symm : X→M)) slope (heldPhysicalArray w frame)) cap := by
  intro data cols height u st bank cd prior post axes valid doors paid rows cuts phase pulsePhase frame
  have seen : w.point '' w.observations⊆O := by
    rintro _ ⟨y,hy,rfl⟩
    exact maps (obs hy)
  let carry := realize_carries data cols F width height pulse u valid doors (m+1)
  have jet (i : Fin q) : JetBudget J pulse O (w.point '' w.observations) (post.read (axes i)) axisBill :=
    ⟨(rows i).1.of_le (by simp), (rows i).2.1,fun j hj x hx => (rows i).2.2 j hj x (seen hx)⟩
  constructor
  · exact actualCompleteFrame_reader w names data χ
      (fun x => pulseK data cols (st m) (x,(pulse:ℝ)⁻¹*data.pulsePhase x)) F S (st (m+1)) carry post e O
      paid.after pulse small maps wd obs strong axisBill cutBill hcut jet cuts
  · exact realizedShapeHistory_fittedBudget w names baseData χ F S weak width slope pulse e he O opened inside
      seen cap valid doors paid.before paid.after paid.old_smooth paid.post_smooth phase pulsePhase paid.shape

end CompleteWindow

#print axioms paid_complete_frame_readings
#print axioms paid_complete_held_history
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
