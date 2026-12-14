import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly
import CriticalEmbedding.Convergence.PhysicalSpatialReturnPurchase

/-!
# The unrounded transport price of one second-order mixed slot

The native determinant gain is at least three powers of the amplitude.
Before the component prices are combined into a split bill, use the
actual mixed data formula and charge this slot at its own width. The
original cut count is nonzero at the observation, even on a boundary.
-/

noncomputable section
open Set Manifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Correction.IntegerCarriers Smoothing

attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

private theorem mixed_charge_power
    {h E₀ cut rate seed s t p fee : ℝ} (hp : 0 < h) (unit : h ≤ 1)
    (en : 0 ≤ E₀) (cn : 0 ≤ cut) (rn : 0 ≤ rate) (sn : 0 ≤ seed)
    (live : 1 ≤ cut*h^(-s)) (loss : s+t ≤ 1/160) (gain : 3 ≤ p)
    (discount : E₀*(cut*(1+2*rate)^2*seed)*h^(3/160:ℝ) ≤ 1)
    (raw : fee ≤ E₀*h^p*(seed*h^(-t))) :
    fee ≤ h^(119/40:ℝ) := by
  have many : 1 ≤ (1+2*rate)^2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have active := one_le_mul_of_one_le_of_one_le live many
  have decay : h^(p-t-s-3/160) ≤ h^(119/40:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hp unit (by linarith only [loss,gain])
  let amount := E₀*(cut*(1+2*rate)^2*seed)
  calc
    _ ≤ E₀*h^p*(seed*h^(-t)) := raw
    _ ≤ E₀*h^p*(seed*h^(-t))*(cut*h^(-s)*(1+2*rate)^2) :=
      le_mul_of_one_le_right (by positivity) active
    _ = amount*(h^p*h^(-t)*h^(-s)) := by unfold amount; ring
    _ = amount*(h^(3/160:ℝ)*h^(p-t-s-3/160)) := by
      rw [← Real.rpow_add hp,← Real.rpow_add hp,← Real.rpow_add hp]
      rw [show p + -t + -s = 3/160 + (p-t-s-3/160) by ring]
    _ = amount*h^(3/160:ℝ)*h^(p-t-s-3/160) := (mul_assoc _ _ _).symm
    _ ≤ h^(p-t-s-3/160) := mul_le_of_le_one_left (Real.rpow_nonneg hp.le _) discount
    _ ≤ _ := decay

variable {n q : ℕ} {M L J S F Cut : Type*}
  [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M] [Fintype L] [T2Space M]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J] [Fintype Cut]
local notation "X" => CriticalEmbedding.E n
local notation "Reg" => (ℕ ⊕ ℕ)
local notation "Word" => MixedIntegerWord Reg L S F n q

/-- Read the exact packet error on the charged body. No estimates are
required for the other slots. In particular they can be pure labels
which will later receive an entirely different solver. -/
private theorem mixed_slot_at_width
    (j : S ≃ₗ[ℝ] SymmetricSquare X) {N : ℕ} (W : Fin N → Word)
    (chart : L → OpenPartialHomeomorph M X) (depth m : ℕ)
    {μ h C K T δ c g : ℝ} (hp : 0 < h) (dp : 0 < δ) (one : 1 ≤ C)
    (kn : 0 ≤ K) (cn : 0 ≤ c) (tn : 0 ≤ T) (gain : C*(c*h^g) ≤ 1)
    (a : Fin N) (seed : 0 ≤ (W a).seed)
    (band : let w := h^(W a).exponent
      δ ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧
      δ^(1/2:ℝ) ≤ c*(W a).determinant ∧
      w/(Real.sqrt w*(W a).determinant) ≤ c*h^g)
    (value : L → X → ℝ) (error : L → X → ℕ → ℝ) (b : L) (z : X) (k : ℕ) (hk : k ≤ m) :
    let data := mixedComponentData W j chart depth m μ h C K T δ value error
    data.packetError b z k a ≤
      mixedLastPrice T C c K m depth*h^(g*((depth+1:ℕ):ℝ))*(W a).seed := by
  intro data
  have charge := ((W a).charges depth hp dp one kn cn seed band.1 band.2.1
    band.2.2.1 band.2.2.2.1 band.2.2.2.2 gain (μ:=μ)).2
  have width := integerModeWidthCost_of_le (dp.trans_le band.1) band.1 (m+2)
  have tensor (i : ℕ) : 0 ≤ packetTransportPrice T i := by unfold packetTransportPrice; positivity
  have upto : packetTransportPrice T k ≤ ∑ i ∈ Finset.range (m+1), packetTransportPrice T i :=
    Finset.single_le_sum (fun i _ ↦ tensor i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have factor := mul_nonneg (mul_nonneg (mul_nonneg kn
    (pow_nonneg (mul_nonneg (zero_le_one.trans one) cn) (depth+1)))
    (Real.rpow_nonneg hp.le (g*((depth+1:ℕ):ℝ)))) seed
  dsimp only [data,mixedComponentData,integerPacketComponentData]
  split
  · rw [width,one_mul]
    apply (mul_le_mul_of_nonneg_left charge (tensor k)).trans
    simpa only [mixedLastPrice,mul_assoc] using mul_le_mul_of_nonneg_right upto factor
  have raw := mul_nonneg ((tensor k).trans upto) factor
  simpa only [mixedLastPrice,mul_assoc] using raw

/-- The exact second-row charge before any replacement of the packet
errors by their combined bill. The overlap, depth and width comparisons
are precisely the ones used to purchase the mixed entries. -/
theorem RegisteredGridSpectrum.second_mixed_packet_charge
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (dual : Module.Basis J ℝ (StrongDual ℝ X))
    (basis : Module.Basis J ℝ F)
    {site : MixedPhysicalSite Reg L n M} {U : MixedPhysicalWeight Reg n M}
    (G : RegisteredGridSpectrum site U U U 0 Cut) (R : MixedInverseRates)
    (c : MixedStageRates) (m depth : ℕ) (cover : MixedPrimaryCover site U)
    (price : mixedModeFitsFour (q:=q) j dual basis site R c m depth 0 cover.countRate cover.loss)
    (depthGain : 3 ≤ c.gap*((depth+1:ℕ):ℝ))
    (smallGain : (mixedUnitFees (κ:=Reg) («ι»:=L) (q:=q) (M:=M) j dual basis R m depth).1*
      ((c.determinant:ℝ)*site.amplitude^c.gap) ≤ 1)
    (cuts : ∀ x, ((G.partition.fintsupport x).card:ℝ) ≤ (c.cut:ℝ)*site.amplitude^(-c.cutLoss))
    (W : Fin G.count → Word) (a : Fin G.count) (nonneg : 0 ≤ (W a).seed)
    (band : let w := site.amplitude^(W a).exponent
      site.δ ≤ w ∧ w ≤ 1 ∧ 0 < (W a).determinant ∧
      site.δ^(1/2:ℝ) ≤ c.determinant*(W a).determinant ∧
      w/(Real.sqrt w*(W a).determinant) ≤ c.determinant*site.amplitude^c.gap)
    (seed : (W a).seed ≤ (c.seed:ℝ)*site.amplitude^(-c.seedLoss))
    (value : L → X → ℝ) (error : L → X → ℕ → ℝ) (b : L) (z : X) (k : ℕ) (hk : k ≤ m) :
    let fees := mixedUnitFees (κ:=Reg) («ι»:=L) (q:=q) (M:=M) j dual basis R m depth
    let data := mixedComponentData W j site.chart depth m site.slope site.amplitude fees.1 fees.2
      (site.transition m) site.δ value error
    data.packetError b z k a ≤ site.amplitude^(119/40:ℝ) := by
  intro fees data
  let h := site.amplitude
  let E₀ := mixedLastPrice (site.transition m) fees.1 c.determinant fees.2 m depth
  let B := (c.cut:ℝ)*(1+2*(cover.countRate:ℝ))^2*(c.seed:ℝ)
  have spec := mixedUnitFees_spec (κ:=Reg) («ι»:=L) (q:=q) (M:=M) j dual basis R m depth
  have one : 1 ≤ fees.1 := spec.1
  have kn : 0 ≤ fees.2 := spec.2.1
  have tn : 0 ≤ site.transition m := zero_le_one.trans
    (site.atlas.integerPacketTransitionCost_spec site.window site.closed site.inside m).1
  have en : 0 ≤ E₀ := by
    have cn := zero_le_one.trans one
    dsimp only [E₀,mixedLastPrice,packetTransportPrice]
    positivity
  have raw : data.packetError b z k a ≤ E₀*h^(c.gap*((depth+1:ℕ):ℝ))*(W a).seed :=
    mixed_slot_at_width j W site.chart depth m (μ:=site.slope) site.positive
      (Real.rpow_pos_of_pos site.positive _) one kn c.determinant.property tn
      smallGain a nonneg band value error b z k hk
  have live : 1 ≤ (c.cut:ℝ)*h^(-c.cutLoss) := by
    let x := (site.chart b).symm z
    obtain ⟨t,positive⟩ := G.partition.exists_pos_of_mem (mem_univ x)
    have mem : t ∈ G.partition.fintsupport x :=
      (G.partition.mem_fintsupport_iff x t).mpr (subset_tsupport _ positive.ne')
    have occupied : 1 ≤ (G.partition.fintsupport x).card := Finset.card_pos.mpr ⟨t,mem⟩
    exact (show (1:ℝ) ≤ ((G.partition.fintsupport x).card:ℝ) by exact_mod_cast occupied).trans (cuts x)
  have loss : c.cutLoss + c.seedLoss ≤ 1/160 := by
    have tight := price.1
    have extra : 0 ≤ (((0:Fin 3).val+2:ℕ):ℝ)*(cover.loss:ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) cover.loss.property
    linarith only [tight,extra]
  have paid : ((c.meanError:ℝ) + E₀*B)*h^(3/160:ℝ) ≤ 1 := price.2.2
  have discount : E₀*B*h^(3/160:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left c.meanError.property)
      (Real.rpow_nonneg site.positive.le _)).trans paid
  exact mixed_charge_power site.positive site.small en c.cut.property cover.countRate.property
    c.seed.property live loss depthGain discount
    (raw.trans (mul_le_mul_of_nonneg_left seed (mul_nonneg en (Real.rpow_nonneg site.positive.le _))))

#print axioms RegisteredGridSpectrum.second_mixed_packet_charge

end CriticalEmbedding.Convergence
end
