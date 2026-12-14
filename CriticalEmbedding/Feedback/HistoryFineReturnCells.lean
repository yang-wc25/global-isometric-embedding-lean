import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! # Charge the enlarged harmonic cells at one point

The harmonic ball can extend past its cardinal mask. Its count comes
from lattice coordinates, while its own palette is read at a point of
the original mask. No enlarged-cell overlap bound is assumed.
-/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators Classical ContDiff Topology NNReal
namespace CriticalEmbedding.Convergence.RegisteredGridSpectrum
open Smoothing Installation Endpoint Correction.Phase1 Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

def historyFineCellRate («ι» : Type*) [Fintype «ι»] (n : ℕ) (primary : ForcingSeedRate) :
    ForcingSeedRate :=
  let factor : ℝ≥0 := ⟨8*((Fintype.card «ι»:ℝ)*(2*(Real.sqrt (n:ℝ)+1)+5)^n),by positivity⟩
  (ForcingSeedRate.fixed factor).times primary

variable {κ «ι» Cut M : Type*} {n : ℕ} [DecidableEq κ] [DecidableEq Cut] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype «ι»] [DecidableEq «ι»]
  {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
  (site : MixedPhysicalSite κ «ι» n M)
  (phase : κ → M → ℝ) (wave : κ → ℝ)
  (G : RegisteredGridSpectrum (site.withMaterialPhases phase wave) U V Z i Cut)
local notation "live" => site.withMaterialPhases phase wave
local notation "X" => E n
local notation "Pos" => {s : ℝ // 0 < s}

theorem history_fine_return_cells
    (cover : MixedPrimaryCover (live) U) (rooms : roomPaletteBound site phase wave G cover)
    (τ : ℝ) (primary : ForcingSeedRate)
    (charged : cover.countRate ≤ primary.coefficient)
    (loss : (cover.loss:ℝ) ≤ (primary.loss:ℝ)*τ)
    (origin : «ι» → X) (mesh : Pos) (idx : Cut → Fin n → ℤ)
    (unique : Injective (fun c => (G.origin c,idx c)))
    (p : M) :
    let cells := Finset.univ.filter (fun c : Cut =>
      (tsupport (G.partition c)).Nonempty ∧
      site.chart (G.origin c) p ∈ closedBall
        (nativeGridCenter (origin (G.origin c)) mesh (idx c)) (materialGridRadius n mesh))
    (historyFineCellRate «ι» n primary).Pays site.amplitude site.δ τ 0
      ((∑ c ∈ cells, 8*(G.palette c).card:ℕ):ℝ) := by
  intro cells
  let factor : ℝ≥0 := ⟨8*((Fintype.card «ι»:ℝ)*(2*(Real.sqrt (n:ℝ)+1)+5)^n),by positivity⟩
  have hits (c : Cut) (h : c ∈ cells) := (Finset.mem_filter.mp h).2
  have cnt := primary_grid_card_of_real_coordinate_bounds cells G.origin idx unique
    (fun o t => nativeChart (site.chart o) (origin o) mesh p t)
    (show 0 ≤ Real.sqrt (n:ℝ)+1 by positivity) (by
      intro c hc t
      let o := G.origin c
      let z := nativeGridCenter (origin o) mesh (idx c)
      have close : dist (site.chart o p) z ≤ (Real.sqrt (n:ℝ)+1)*(mesh:ℝ) :=
        mem_closedBall.mp (hits c hc).2
      rw [dist_eq_norm] at close
      have coord : |(site.chart o p - z) t| ≤ (Real.sqrt (n:ℝ)+1)*(mesh:ℝ) := by
        simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (site.chart o p - z) t).trans close
      rw [← nativeGridChart_coord]
      change |(((mesh:ℝ)⁻¹ • (site.chart o p - z)) : X) t| ≤ _
      rw [PiLp.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr mesh.property)]
      exact (inv_mul_le_iff₀ mesh.property).mpr (by rw [mul_comm]; exact coord))
  have cardinal : (ForcingSeedRate.fixed factor).Pays site.amplitude site.δ τ 0 (8*(cells.card:ℝ)) :=
    ForcingSeedRate.fixed_pays (by positivity) (mul_le_mul_of_nonneg_left cnt (by norm_num))
  let B := primary.value site.amplitude site.δ τ 0
  have one : primary.Pays site.amplitude site.δ τ 0 B :=
    ⟨primary.value_nonneg site.positive.le (Real.rpow_nonneg site.positive.le _) _ _,le_rfl⟩
  have each (c : Cut) (hc : c ∈ cells) : ((G.palette c).card:ℝ) ≤ B := by
    obtain ⟨x,hx⟩ := (hits c hc).1
    obtain ⟨pool,hpool,sub⟩ := rooms x
    have limit : ((G.palette c).card:ℝ) ≤ pool.card := by exact_mod_cast Finset.card_le_card (sub c hx)
    refine limit.trans (hpool.trans ?_)
    simpa [B,ForcingSeedRate.value] using mul_le_mul (by exact_mod_cast charged :
      (cover.countRate:ℝ) ≤ primary.coefficient)
      (Real.rpow_le_rpow_of_exponent_ge site.positive site.small
        (by linarith only [loss] : -(primary.loss:ℝ)*τ ≤ -(cover.loss:ℝ)))
      (Real.rpow_nonneg site.positive.le _) primary.coefficient.2
  apply (cardinal.mul site.positive (Real.rpow_pos_of_pos site.positive _) one).down (Nat.cast_nonneg _)
  push_cast
  calc
    _ ≤ ∑ _c ∈ cells, (8:ℝ)*B := Finset.sum_le_sum
      (fun c hc => mul_le_mul_of_nonneg_left (each c hc) (by norm_num))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]; ring

#print axioms historyFineCellRate
#print axioms history_fine_return_cells

end CriticalEmbedding.Convergence.RegisteredGridSpectrum
