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
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {ι : Type*} [Fintype ι]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "IM" => 𝓘(ℝ,X)
variable {atlas : BufferedScalarAtlas ι n M} (U : PrefixChartCollars atlas m)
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

/-- The ordinary reserve, the pulse price and the upper amplitude are
fixed before the desired terminal error or terminal/pulse ratio. -/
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
  let ph (i : ι) := (data.inChart (atlas.chart i)).phase
  let ps (i : ι) := (data.inChart (atlas.chart i)).pulsePhase
  have inverse (i : ι) := contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart i)
  have sm (i : ι) (j : Fin m) : ContDiffOn ℝ ∞ (ph i j) (U.domain i 0) :=
    ((phase j).comp_contMDiffOn (inverse i)).contDiffOn.mono (U.domain_target i 0)
  have sp (i : ι) : ContDiffOn ℝ ∞ (ps i) (U.domain i m) :=
    (phasePulse.comp_contMDiffOn (inverse i)).contDiffOn.mono (U.domain_target i m)
  obtain ⟨P,hP,C,hC,amax,ha,all⟩ :=
    covered_history_early_prices (dv := criticalDim n) (k := k) J ph ps
      atlas.chart atlas.smoothChart U.domain U.compactStage U.domain_open U.stage_compact U.stage_inside
      U.next_inside (fun i => U.domain_target i 0) sm U.pulse U.pulse_compact U.pulse_domain sp
      U.patch U.patch_open U.patch_pulse U.covers upper lower R hl hR
  refine ⟨P,hP,C,hC,amax,ha,?_⟩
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
  have allCharts (i : ι) : cap≤τ^2*target/((m:ℝ)+2) ∧ PrefixChartReadings data bank F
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
  refine ⟨r,p,e,⟨hr,hp,htm,divides,(fun i => (steps i).2),pulseStepBound,down,down.trans pb,?_,?_,?_,?_,upper,lower,hl,C,hC,cap,allCharts⟩,
    ?_,cap,allCharts⟩
  · simpa only [←ordinary,←pulseSlope] using smooth
  · simpa only [←ordinary,←pulseSlope] using doors
  · simpa only [←ordinary,←pulseSlope] using carried
  · intro i
    have price := native_prefix_gram_price data bank F r (fun i => L*(r i:ℝ)) p (L*(p:ℝ))
      (atlas.chart i) (U.patch i) J target (L*(e:ℝ)) (paid i).2.2
    simpa only [ordinary,pulseSlope,termSlope] using price
  · exact fun i => (paid i).1.2.2.1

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
