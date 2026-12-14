import CriticalEmbedding.Convergence.PhysicalSpatialCollaredAssembly

/-! Sum occupied modes and absorb both derivative and error prices at the chosen ceiling. -/

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Correction.IntegerCarriers

/-- The ceiling is chosen using the fixed coefficient and the two
exponents only. It still works when the coefficient vanishes. -/
def registeredQuadraticCeiling (C gap : ℝ) : ℝ :=
  (1+|C|)^(-(1:ℝ)/gap)

theorem registered_quadratic_ceiling_pos (C gap : ℝ) :
    0 < registeredQuadraticCeiling C gap :=
  Real.rpow_pos_of_pos (by positivity) _

theorem registered_quadratic_discount {a C gap q t : ℝ}
    (pos : 0 < a) (small : a ≤ 1) (strict : 0 < gap)
    (tiny : a ≤ registeredQuadraticCeiling C gap) (margin : t+gap ≤ q) :
    C*a^q ≤ a^t := by
  have base : 0 < 1+|C| := by positivity
  have narrow := Real.rpow_le_rpow pos.le tiny strict.le
  unfold registeredQuadraticCeiling at narrow
  rw [← Real.rpow_mul base.le,div_mul_cancel₀ _ strict.ne',Real.rpow_neg_one] at narrow
  have pay : (1+|C|)*a^gap ≤ 1 :=
    (mul_le_mul_of_nonneg_left narrow base.le).trans_eq (mul_inv_cancel₀ base.ne')
  calc
    _ ≤ (1+|C|)*a^(t+gap) := mul_le_mul
      ((le_abs_self C).trans (le_add_of_nonneg_left zero_le_one))
      (Real.rpow_le_rpow_of_exponent_ge pos small margin) (Real.rpow_nonneg pos.le _) base.le
    _ = ((1+|C|)*a^gap)*a^t := by rw [Real.rpow_add pos]; ring
    _ ≤ a^t := mul_le_of_le_one_left (Real.rpow_nonneg pos.le _) pay

#print axioms registered_quadratic_discount

/-- The excess power needed to absorb both the number of occupied
harmonics and the common coefficient of their transported jets. The
index is the output order, so a quadratic return uses index one. -/
def registeredHarmonicSlack (i : Fin 4) (e loss growth decay : ℝ) : ℝ :=
  min (((i.val:ℝ)*e)/2+1/40-loss-growth)
    (((i.val:ℝ)+1)/2+decay-loss-(2+1/8))

private theorem registered_harmonic_discount
    {a coeff bound loss gap rate goal : ℝ} {count k : ℕ}
    (positive : 0 < a) (small : a ≤ 1) (nonneg : 0 ≤ bound)
    (card : (count:ℝ) ≤ coeff*a^(-loss))
    (strict : 0 < gap)
    (tiny : a ≤ registeredQuadraticCeiling (coeff*bound) gap)
    (margin : goal+gap ≤ ((k:ℝ)+1)/2+rate-loss) :
    (count:ℝ)*((Real.sqrt a)^(k+1)*(bound*a^rate)) ≤ a^goal := by
  have root : (Real.sqrt a)^(k+1) = a^(((k:ℝ)+1)/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast positive.le]
    push_cast
    congr 1
    ring
  rw [root]
  calc
    _ ≤ coeff*a^(-loss)*(a^(((k:ℝ)+1)/2)*(bound*a^rate)) :=
      mul_le_mul_of_nonneg_right card (by positivity)
    _ = (coeff*bound)*a^(((k:ℝ)+1)/2+rate-loss) := by
      rw [sub_eq_add_neg, Real.rpow_add positive, Real.rpow_add positive]
      ring
    _ ≤ a^goal := registered_quadratic_discount positive small strict tiny margin

/-- Only cells meeting the observation enter the bill. The same price
works for both signs of every retained one-letter harmonic. -/
theorem registered_harmonic_mode_bill
    {κ idx Cut M : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
    [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
    [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
    {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
    (G : RegisteredGridSpectrum L U V Z i Cut)
    (data : QuarticComponentData n idx G.count) (m : ℕ)
    (cells : idx → CriticalEmbedding.E n → Finset Cut)
    (mult : ℕ) (palette bound loss growth decay : ℝ)
    (hpal : 0 ≤ palette) (hb : 0 ≤ bound)
    (strict : 0 < registeredHarmonicSlack i.succ L.exponent loss growth decay)
    (tiny : L.amplitude ≤ registeredQuadraticCeiling ((mult*8*palette)*bound)
      (registeredHarmonicSlack i.succ L.exponent loss growth decay))
    (geometry : ∀ b z, z ∈ L.obs b → (cells b z).card ≤ mult ∧
      ∀ c ∈ cells b z, ((G.palette c).card:ℝ) ≤ palette*L.amplitude^(-loss))
    (outside : ∀ b z, z ∈ L.obs b → ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      mixedGridCell G.labels a ∉ cells b z →
      data.packetValue b z a = 0 ∧ ∀ k ≤ m, data.packetError b z k a = 0)
    (inside : ∀ b z, z ∈ L.obs b → ∀ a, (mixedGridLabel G.labels a).support.card ≤ 1 →
      mixedGridCell G.labels a ∈ cells b z →
      data.packetValue b z a ≤ bound*L.amplitude^(-growth-L.exponent*(i.succ.val:ℝ)) ∧
      ∀ k ≤ m, data.packetError b z k a ≤ bound*L.amplitude^decay) :
    quarticModeBill L i.succ m data (fun a => (mixedGridLabel G.labels a).support.card ≤ 1) := by
  classical
  apply quarticModeBill_of_active_prices
  intro b z hz
  let keep := fun a => (mixedGridLabel G.labels a).support.card ≤ 1
  let A := Finset.univ.filter (fun a => keep a ∧ mixedGridCell G.labels a ∈ cells b z)
  have sub : ∀ a ∈ A, keep a := fun _ ha => (Finset.mem_filter.mp ha).2.1
  have placed : ∀ a ∈ A, mixedGridCell G.labels a ∈ cells b z :=
    fun _ ha => (Finset.mem_filter.mp ha).2.2
  have pos := L.positive
  have count : (A.card:ℝ) ≤ (mult*8*palette)*L.amplitude^(-loss) := by
    have c := G.harmonic_count A (cells b z) sub placed
    have card : ((cells b z).card:ℝ) ≤ (mult:ℝ) := by exact_mod_cast (geometry b z hz).1
    calc
      _ ≤ ((∑ t ∈ cells b z, 8 * (G.palette t).card : ℕ):ℝ) := by exact_mod_cast c
      _ ≤ ∑ _t ∈ cells b z, 8 * (palette*L.amplitude^(-loss)) := by
        push_cast
        exact Finset.sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left ((geometry b z hz).2 t ht) (by norm_num)
      _ = ((cells b z).card:ℝ) * (8*(palette*L.amplitude^(-loss))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (mult:ℝ) * (8*(palette*L.amplitude^(-loss))) := by gcongr
      _ = _ := by ring
  let scale := (Real.sqrt L.amplitude)^(i.succ.val+1)
  have sp : 0 ≤ scale := by unfold scale; positivity
  refine ⟨A,A.card,scale*(bound*L.amplitude^(-growth-L.exponent*(i.succ.val:ℝ))),
    scale*(bound*L.amplitude^decay),sub,le_rfl,?_,?_,by positivity,by positivity,?_,?_⟩
  · intro a ha na
    exact outside b z hz a ha (fun h => na (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,h⟩))
  · intro a ha
    have h := inside b z hz a (sub a ha) (placed a ha)
    exact ⟨mul_le_mul_of_nonneg_left h.1 sp,fun k hk => mul_le_mul_of_nonneg_left (h.2 k hk) sp⟩
  · unfold MixedPhysicalSite.δ
    rw [← Real.rpow_mul pos.le, ← Real.rpow_add pos]
    refine registered_harmonic_discount pos L.small hb count strict tiny ?_
    unfold registeredHarmonicSlack
    linarith only [min_le_left ((i.succ.val:ℝ)*L.exponent/2+1/40-loss-growth)
      (((i.succ.val:ℝ)+1)/2+decay-loss-(2+1/8))]
  · refine registered_harmonic_discount pos L.small hb count strict tiny ?_
    unfold registeredHarmonicSlack
    linarith only [min_le_right ((i.succ.val:ℝ)*L.exponent/2+1/40-loss-growth)
      (((i.succ.val:ℝ)+1)/2+decay-loss-(2+1/8))]

#print axioms registered_harmonic_mode_bill


open scoped Classical
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence.Smoothing

section HarmonicWindows
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {κ idx Cut M : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (G : RegisteredGridSpectrum L U V Z i Cut)

local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)
local notation:max "singleₕ" a:arg => ((mixedGridLabel G.labels a).support.card ≤ 1)
local notation:max "cellₕ" a:arg => mixedGridCell G.labels a

set_option maxHeartbeats 1100000 in
/-- Install each one-letter mode with its own wavelength. Only the
symmetric measured strain is tested on a live window. Both velocity
components receive the same price for the next return. -/
theorem registered_harmonic_observed_slots
    (p : Fin G.count → QuarticModeField n M)
    (wave : Fin G.count → ℝ) (m : ℕ) (W : Cut → Set M)
    (mult : ℕ) (palette bound loss growth decay : ℝ)
    (hpal : 0 ≤ palette) (hb : 0 ≤ bound)
    (strict : 0 < registeredHarmonicSlack i.succ L.exponent loss growth decay)
    (tiny : L.amplitude ≤ registeredQuadraticCeiling ((mult*8*palette)*bound)
      (registeredHarmonicSlack i.succ L.exponent loss growth decay))
    (closed : ∀ c, IsClosed (W c))
    (covers : ∀ c, tsupport (G.partition c) ⊆ W c)
    (geometry : ∀ b z, z ∈ L.obs b →
      (Finset.univ.filter (fun c => (L.chart b).symm z ∈ W c)).card ≤ mult ∧
      ∀ c, (L.chart b).symm z ∈ W c → ((G.palette c).card:ℝ) ≤ palette*L.amplitude^(-loss))
    (placed : ∀ a, singleₕ a →
      tsupport (p a).realField ∪ tsupport (p a).imagField ⊆ W (cellₕ a))
    (nonzero : ∀ a, singleₕ a → wave a ≠ 0)
    (localCost : ∀ a, singleₕ a → ∀ b z, z ∈ L.obs b → (L.chart b).symm z ∈ W (cellₕ a) →
      let fee := bound * L.amplitude^(-growth - L.exponent*(i.succ.val:ℝ))
      NativePacketBound (L.chart b) z (m+2) L.δ (p a).realField fee ∧
      NativePacketBound (L.chart b) z (m+2) L.δ (p a).imagField fee ∧
      ∀ k ≤ m, ∀ u v : X, Nonempty (QuarticComponentJet (fun y =>
        deriv (fun t : ℝ => quarticPacketComponent (L.chart b) u v
          (inducedMetric (I:=IM) (fun x => L.reference x + t • (p a).realField x)) y) 0 / L.σ -
        (G.entry a b y u v + G.entry a b y v u)/2)
          z k L.δ ((bound * L.amplitude^decay) * (‖u‖*‖v‖)))) :
    ∃ harm : QuarticComponentData n idx G.count,
      harm.wavelength = wave ∧
      (∀ a, singleₕ a → G.reads harm a ∧
        harm.ModeReady L.chart L.obs L.reference L.σ L.δ m a (p a)) ∧
      quarticModeBill L i.succ m harm (fun a => singleₕ a) ∧
      ∀ a, singleₕ a → ∀ b z, z ∈ L.obs b →
        NativePacketBound (L.chart b) z (m+2) L.δ (p a).imagField (harm.packetValue b z a) := by
  classical
  let phase := fun (b : idx) (a : Fin G.count) =>
    materialIntegerPhase (mixedGridLabel G.labels a) (L.phase b) (L.wavelength b)
  let data : QuarticComponentData n idx G.count := {
    wavelength := wave
    carrier := phase
    principal := fun b a u v y => (phase b a y)⁻¹ *
      (((G.entry a b y u v + G.entry a b y v u)/2:ℝ):ℂ)
    meanValue := fun _ _ => 0
    meanError := fun _ _ _ => 0
    packetValue := fun _ _ _ => bound * L.amplitude^(-growth-L.exponent*(i.succ.val:ℝ))
    packetError := fun _ _ _ _ => bound * L.amplitude^decay }
  have nz (b : idx) (a : Fin G.count) (y : X) : phase b a y ≠ 0 :=
    norm_ne_zero_iff.mp ((materialIntegerPhase_unit (mixedGridLabel G.labels a)
      (L.phase b) (L.wavelength b) y).trans_ne one_ne_zero)
  have exactRead (a : Fin G.count) (b : idx) (y u v : X) :
      (data.carrier b a y * data.principal b a u v y).re =
        (G.entry a b y u v + G.entry a b y v u)/2 := by
    simp only [data, ← mul_assoc, mul_inv_cancel₀ (nz b a y), one_mul, Complex.ofReal_re]
  have reads (a : Fin G.count) : G.reads data a := fun b y _ u v => exactRead a b y u v
  refine ⟨G.windowPrices data W,rfl,?_,?_,?_⟩
  · intro a ha
    refine ⟨(G.reads_windowPrices data W a).mpr (reads a),?_⟩
    refine G.modeReady_windowPrices data W a (p a) m (closed _) (covers _)
      (fun _ h => placed a ha (Or.inl h)) (nonzero a ha) (fun b y _ => nz b a y) (reads a) ?_
    intro b z hz live
    obtain ⟨move,_,test⟩ := localCost a ha b z hz live
    refine ⟨move,?_⟩
    intro k hk u v
    have target : z ∈ (L.chart b).target :=
      nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
    have slope : L.σ ≠ 0 := mul_ne_zero L.scale.property.ne' L.slope_ne
    apply QuarticModeGerm.of_registered_real_error (p a) L.reference (L.chart b) u v z k L.σ L.δ
      (data.wavelength a) _ (data.carrier b a) (data.principal b a u v)
      slope (nonzero a ha) target (fun y _ => nz b a y)
    simp only [exactRead]
    exact test k hk u v
  · let cells := fun b z => Finset.univ.filter (fun c => (L.chart b).symm z ∈ W c)
    refine registered_harmonic_mode_bill G _ m cells mult palette bound loss growth decay
      hpal hb strict tiny ?_ ?_ ?_
    · intro b z hz
      exact ⟨(geometry b z hz).1,fun c hc => (geometry b z hz).2 c (Finset.mem_filter.mp hc).2⟩
    · intro b z _ a _ out
      have off : (L.chart b).symm z ∉ W (cellₕ a) :=
        fun h => out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      simp only [RegisteredGridSpectrum.windowPrices,if_neg off,implies_true,and_self]
    · intro b z _ a _ hit
      have live : (L.chart b).symm z ∈ W (cellₕ a) := (Finset.mem_filter.mp hit).2
      simp only [RegisteredGridSpectrum.windowPrices,if_pos live,data,le_refl,implies_true,and_self]
  · intro a ha b z hz
    by_cases live : (L.chart b).symm z ∈ W (cellₕ a)
    · simpa only [RegisteredGridSpectrum.windowPrices,if_pos live,data] using
        (localCost a ha b z hz live).2.1
    have target : z ∈ (L.chart b).target :=
      nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
    simp only [RegisteredGridSpectrum.windowPrices,if_neg live]
    exact nativePacketBound_off_support (p a).imagField _ _ target
      (fun h => live (placed a ha (Or.inr h))) _ _

#print axioms registered_harmonic_observed_slots
end HarmonicWindows

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
