import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # Count the two parts of the installed velocity sum

At the observation, a mixed slot belongs to an actual mask, while a
one-letter slot can use the enlarged harmonic cells. The bound uses
one partition of the active indices of this spectrum.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

variable {κ «ι» Cut M : Type*} {n : ℕ} [DecidableEq κ] [DecidableEq Cut] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (site : MixedPhysicalSite κ «ι» n M)
  (phase : κ → M → ℝ) (wave : κ → ℝ)
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
local notation "live" => site.withMaterialPhases phase wave
local notation "cell" => mixedGridCell G.labels
local notation "label" => mixedGridLabel G.labels
local notation "cuts" => ForcingSeedRate.fixed (nativeGridCountRate «ι» n)

theorem history_fine_return_active
    (cover : MixedPrimaryCover (live) U) (rooms : roomPaletteBound site phase wave G cover)
    (overlap : ∀ x, (G.partition.fintsupport x).card ≤ Fintype.card «ι» * 2^n)
    (τ : ℝ) (pos : 0 ≤ τ) (primary count single mixed : ForcingSeedRate)
    (charged : cover.countRate ≤ primary.coefficient)
    (loss : (cover.loss:ℝ) ≤ (primary.loss:ℝ)*τ)
    (p : M) (active : Finset (Fin G.count)) (fees : Fin G.count → ℝ) (cells : Finset Cut)
    (cellPrice : count.Pays site.amplitude site.δ τ 0 ((∑ c ∈ cells, 8*(G.palette c).card:ℕ):ℝ))
    (few : ∀ a ∈ active, (label a).support.card ≤ 1 →
      cell a ∈ cells ∧ single.Pays site.amplitude site.δ τ (i.val+1) (fees a))
    (many : ∀ a ∈ active, 2 ≤ (label a).support.card →
      p ∈ tsupport (G.partition (cell a)) ∧ mixed.Pays site.amplitude site.δ τ (i.val+1) (fees a)) :
    ((count.times single).plus (mixedActiveSeedRate (i.val+2) primary cuts mixed)).Pays
      site.amplitude site.δ τ (i.val+1) (∑ a ∈ active, fees a) := by
  let small := fun a : Fin G.count => (label a).support.card ≤ 1
  let left := active.filter small
  let right := active.filter (fun a => ¬small a)
  have dp : 0 < site.δ := Real.rpow_pos_of_pos site.positive _
  have leftRows (a) (ha : a ∈ left) := few a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  have rightRows (a) (ha : a ∈ right) := many a (Finset.mem_filter.mp ha).1
    (Nat.lt_of_not_ge (Finset.mem_filter.mp ha).2)
  have payL : (count.times single).Pays site.amplitude site.δ τ (i.val+1) (∑ a ∈ left, fees a) := by
    have cnt := G.harmonic_count left cells (fun _ h => (Finset.mem_filter.mp h).2)
      (fun a h => (leftRows a h).1)
    have bill : count.Pays site.amplitude site.δ τ 0 (left.card:ℝ) :=
      cellPrice.down (Nat.cast_nonneg _) (by exact_mod_cast cnt)
    have unit : single.Pays site.amplitude site.δ τ (i.val+1)
        (single.value site.amplitude site.δ τ (i.val+1)) :=
      ⟨single.value_nonneg site.positive.le dp.le _ _,le_rfl⟩
    have total := bill.mul site.positive dp unit
    rw [zero_add] at total
    apply total.down (Finset.sum_nonneg (fun a ha => (leftRows a ha).2.nonneg))
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s:=left) (fun a ha => (leftRows a ha).2.bound))
  obtain ⟨pool,limit,incl⟩ := rooms p
  have price : primary.Pays site.amplitude site.δ τ 0 (pool.card:ℝ) := by
    refine ⟨Nat.cast_nonneg _,limit.trans ?_⟩
    simpa [ForcingSeedRate.value] using mul_le_mul (by exact_mod_cast charged :
      (cover.countRate:ℝ) ≤ primary.coefficient)
      (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (by linarith only [loss] : -(primary.loss:ℝ)*τ ≤ -(cover.loss:ℝ)))
      (Real.rpow_nonneg site.positive.le _) primary.coefficient.2
  have held : (cuts).Pays site.amplitude site.δ τ 0 ((G.partition.fintsupport p).card:ℝ) := by
    apply ForcingSeedRate.fixed_pays (Nat.cast_nonneg _)
    have bound : ((G.partition.fintsupport p).card:ℝ) ≤ (Fintype.card «ι»:ℝ)*2^n := by
      exact_mod_cast overlap p
    simpa only [nativeGridCountRate,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_pow,NNReal.coe_ofNat] using bound
  have payR : (mixedActiveSeedRate (i.val+2) primary cuts mixed).Pays
      site.amplitude site.δ τ (i.val+1) (∑ a ∈ right, fees a) := by
    refine forcingSeed_mixed_slot_mass right (G.partition.fintsupport p) cell label pool
      (i.val+2) (i.val+1) fees site.positive site.small dp pos primary cuts mixed price held
      (fun a ha => (G.partition.mem_fintsupport_iff _ _).mpr (rightRows a ha).1) ?_
      (mixedGridCell_label_injective G.labels).injOn (fun a ha => (rightRows a ha).2)
    intro a ha
    have word : label a ∈ integerPrimaryWords (G.palette (cell a)) (i.val+2) :=
      (Finset.mem_filter.mp (orientIntegerRows_subset _ (mixedGridIndex G.labels a).2.property)).1
    exact integerPrimaryWords_mono_palette (incl _ (rightRows a ha).1) _ word
  rw [← Finset.sum_filter_add_sum_filter_not active small fees]
  exact payL.add site.positive site.small dp pos payR

#print axioms history_fine_return_active

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
