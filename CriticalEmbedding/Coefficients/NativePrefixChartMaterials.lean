import CriticalEmbedding.Installation.FiniteInstallationFamily
import CriticalEmbedding.Convergence.ManifoldScalarSmoothing

/-! The same buffered atlas carries the native prefix and the raw
horizontal table. Its actual partition supplies the covering property.
The four weak weights and the spare pulse amplitude have a common
initial radius, fixed before the responding graph is chosen. -/

noncomputable section

open Set Function Filter Bundle Manifold Topology GlobalEmbedding.Paper
open scoped Classical BigOperators ContDiff Topology InnerProductSpace

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Installation Installation.FiniteInstallationFamily Installation.NativeAccelerationJets
  Convergence Convergence.Smoothing

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  [BoundarylessManifold 𝓘(ℝ,CriticalEmbedding.E n) M] {«ι» : Type*} [Fintype «ι»]
local notation "X" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,X)

variable (atlas : BufferedScalarAtlas «ι» n M)

/-- The terminal observations lie in the terminal patches. Every
ordinary step has its own compact interior collar in the same chart. -/
structure PrefixChartCollars (m : ℕ) where
  initial : «ι» → Set X
  patch : «ι» → Set X
  pulse : «ι» → Set X
  domain : «ι» → ℕ → Set X
  compactStage : «ι» → Fin m → Set X
  initial_compact : ∀ i, IsCompact (initial i)
  initial_target : ∀ i, initial i⊆(atlas.chart i).target
  patch_open : ∀ i, IsOpen (patch i)
  observes : ∀ i, tsupport (atlas.cutoff i)⊆patch i
  patch_pulse : ∀ i, patch i⊆pulse i
  pulse_compact : ∀ i, IsCompact (pulse i)
  pulse_domain : ∀ i, pulse i⊆domain i m
  domain_open : ∀ i j, IsOpen (domain i j)
  domain_target : ∀ i j, domain i j⊆(atlas.chart i).target
  stage_compact : ∀ i j, IsCompact (compactStage i j)
  stage_inside : ∀ i (j : Fin m), compactStage i j⊆domain i j.val
  next_inside : ∀ i (j : Fin m), domain i (j.val+1)⊆compactStage i j
  starts_inside : ∀ i, domain i 0⊆initial i
  patch_target : ∀ i, patch i⊆(atlas.chart i).target

theorem exists_prefix_chart_collars (m : ℕ) : Nonempty (PrefixChartCollars atlas m) := by
  obtain ⟨init,patch,pulse,U,K,ci,ti,op,observes,ip,cp,pd,uo,ut,ck,ks,ds,du,pt⟩ :=
    exists_installation_chart_domains (m := m) atlas.chart (fun i => tsupport (atlas.cutoff i))
      atlas.compactCutoff atlas.supportCutoff
  exact ⟨⟨init,patch,pulse,U,K,ci,ti,op,observes,ip,cp,pd,uo,ut,ck,ks,ds,du,pt⟩⟩

variable {atlas}

theorem PrefixChartCollars.covers {m : ℕ} (U : PrefixChartCollars atlas m) (x : M) :
    ∃ i : «ι»,∃ y∈U.patch i,(atlas.chart i).symm y=x := by
  obtain ⟨i,pos⟩ := atlas.part.exists_pos_of_mem (mem_univ x)
  have active : x∈tsupport (atlas.part i) := subset_tsupport _ pos.ne'
  have one : atlas.cutoff i (atlas.chart i x)=1 :=
    atlas.plateau i x active (Metric.mem_ball_self atlas.radius_pos)
  have support := subset_tsupport _ (ne_of_eq_of_ne one one_ne_zero)
  exact ⟨i,atlas.chart i x,U.observes i support,(atlas.chart i).left_inv (atlas.subordinate i active)⟩

/-- The weights and the constant spare amplitude are purchased
simultaneously on the initial compact sets. Their prices and radius
are independent of the horizontal response and of all width ratios. -/
theorem PrefixChartCollars.pulse_weight_prices {m : ℕ} (U : PrefixChartCollars atlas m)
    (weight : Fin 4 → M → ℝ) (smooth : ∀ j,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight j))
    (bounded : ∀ j x,|weight j x|≤1) (J : ℕ) :
    ∃ cutoff> (0:ℝ),cutoff≤1 ∧ ∀ r : Scale,(r:ℝ)≤cutoff → ∀ i (price : ℝ),2≤price →
      (∀ j : Fin 4,ContDiffOn ℝ ∞ (weight j ∘ ((atlas.chart i).symm : X → M)) (U.domain i 0) ∧
        WeightedJetBound J r (U.domain i 0) (weight j ∘ ((atlas.chart i).symm : X → M)) price) ∧
      WeightedJetBound J r (U.domain i 0) (fun _ : X => (1:ℝ)) price := by
  let read (p : «ι» × (Fin 4 ⊕ Unit)) : X → ℝ :=
    Sum.elim (fun j => weight j ∘ ((atlas.chart p.1).symm : X → M)) (fun _ _ => (1:ℝ)) p.2
  have sm (p : «ι» × (Fin 4 ⊕ Unit)) : ContDiffOn ℝ ∞ (read p) (atlas.chart p.1).target := by
    rcases p with ⟨i,j|j⟩
    · exact ((smooth j).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (atlas.smoothChart i))).contDiffOn
    · exact contDiffOn_const
  have bd (p : «ι» × (Fin 4 ⊕ Unit)) (x : X) (_ : x∈U.initial p.1) : ‖read p x‖≤1 := by
    rcases p with ⟨i,j|j⟩
    · exact (Real.norm_eq_abs _).trans_le (bounded j _)
    · change ‖(1:ℝ)‖≤1
      simp
  obtain ⟨cut,hcut,unit,price⟩ := exists_initial_material_width J 1 1 zero_le_one zero_lt_one
    (fun p : «ι» × (Fin 4 ⊕ Unit) => U.initial p.1) (fun p => (atlas.chart p.1).target)
    (fun p => U.initial_compact p.1) (fun p => (atlas.chart p.1).open_target)
    (fun p => U.initial_target p.1) read sm bd
  refine ⟨cut,hcut,unit,?_⟩
  intro r hr i L hL
  have value (j : Fin 4 ⊕ Unit) : WeightedJetBound J r (U.domain i 0) (read (i,j)) L := by
    have old := (price r hr (i,j)).1.2
    have inc : (1:ℝ)+1≤L := by linarith only [hL]
    exact ⟨by linarith only [hL],fun k hk x hx => (old.2 k hk x (U.starts_inside i hx)).trans inc⟩
  exact ⟨fun j => ⟨(sm (i,.inl j)).mono (U.domain_target i 0),value (.inl j)⟩,value (.inr ())⟩

#print axioms exists_prefix_chart_collars
#print axioms PrefixChartCollars.pulse_weight_prices
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
