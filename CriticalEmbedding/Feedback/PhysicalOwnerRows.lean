import CriticalEmbedding.Feedback.PhysicalOwnerNominal
import CriticalEmbedding.Feedback.PhysicalOwnerResidual
import CriticalEmbedding.Feedback.PhysicalNominalCompanion

/-! Simultaneous signed real and imaginary sums in an original room.
The charged mass never depends on which component is read. The
comparison subspace can be the normal space at the point being read. -/

noncomputable section
open Set Function Metric Manifold GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped Classical ContDiff BigOperators
namespace CriticalEmbedding.Feedback.PhysicalBand
open CriticalEmbedding.Phase1 Convergence Endpoint Installation
open CriticalEmbedding.Installation.PolarGap Endpoint.GaussianPrimary Endpoint.SpatialGaussianFamily
open CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 4096
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup

variable {n k stage : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
  {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)
local notation "Pos" => {s : ℝ // 0 < s}

theorem owner_paired_rows (par : PhysicalFeedbackParameters n stage)
    (c L atom cost price : ℝ) (hc : 0 < c) (nn : 0 ≤ atom) (cn : 0 ≤ cost)
    (pn : 0 ≤ price) (first second : ℕ) :
    ∃ gate : Pos, ∀ h : ℝ, 0 < h → h ≤ (gate:ℝ) →
    ∀ (r d : Pos), (r:ℝ) = (d:ℝ)*h^par.β → (d:ℝ) ≤ 1 →
    ∀ (y : X) (w : Pos),
    let sites := physicalLatticeSites (tsupport (flightWindow y w)) (flight_window_compact y w) r
    let pt := fun i : ↥sites => physicalLatticeSite (r:ℝ) i.val
    ∀ (F : M → Y) (ob : OpenPartialHomeomorph M X) (σ : ℝ)
      (N : NormalMeanChart S k F ob σ) (K : Submodule ℝ Y),
    let loc := (ob.symm : X → M)
    let A := fun z => firstJetNormal (fderiv ℝ (F ∘ loc) z)
    (∀ z ∈ ball y (32*(w:ℝ)), ‖(A z).starProjection-K.starProjection‖ ≤
      cost*h^(blockExponent stage/640)) →
    ∀ {J : Type*} [Fintype J] {sheets slots : ℕ}, sheets ≤ first → slots ≤ second →
    ∀ (tag : J ↪ Fin sheets × ↥sites × Fin slots)
      (window : Set M) (mass : J → ℝ) (f g u v : J → M → Y),
    let z := fun j => pt (tag j).2.1
    (∀ j, mass j ∈ Ioc (0:ℝ) (((r:ℝ)/d)^n * atom)) →
    (∀ j, z j ∈ N.domain ∧
      ∃ (m : PolynomialMark (Fin 1) n (criticalDim n)) (β : Fin 2 → StrongDual ℝ X)
        (coord : Fin n → StrongDual ℝ X),
        m.realCoeff 0 = N.groundVector (z j) m.frequency (β 0) ∧
        m.imagCoeff 0 = N.groundVector (z j) m.frequency (β 1) ∧
        NominalCompanion ob window (z j) d (h^par.β) c L m coord (f j) (g j) (u j) (v j)) →
    ∀ x ∈ ob.target, ∀ e : X, ‖e‖ ≤ 1 →
    let vel := fun (j : J) (a : M → Y) => fderiv ℝ ((Real.sqrt (mass j) • a) ∘ loc) x e
    let bill := Real.sqrt atom * price * h^(blockExponent stage/1024)
    (∀ j, (¬ ‖x-z j‖ ≤ (d:ℝ)*(2/h^par.β) →
        vel j (u j) = vel j (f j) ∧ vel j (v j) = vel j (g j)) ∧
        ‖vel j (u j)-vel j (f j)‖ ≤ bill ∧ ‖vel j (v j)-vel j (g j)‖ ≤ bill) →
    ∀ a b : J → ℝ, (∀ j, |a j| ≤ h^(-par.η)) → (∀ j, |b j| ≤ h^(-par.η)) →
    let out := ∑ j, (a j • vel j (u j) + b j • vel j (v j))
    ‖out-K.starProjection out‖ ≤ 2*h^(blockExponent stage/8192) := by
  obtain ⟨g₀,nominal⟩ := owner_nominal_projection (M:=M) (S:=S) (k:=k)
    par c L atom cost hc nn cn first second
  let B := Real.sqrt atom * price
  have bn : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) pn
  let g₁ := (owner_return_entry par first second B).choose
  refine ⟨⟨min (g₀:ℝ) (g₁:ℝ),lt_min g₀.property g₁.property⟩,?_⟩
  intro h hp small r d mesh narrow y w sites pt F ob σ N K loc A gap J _ sheets slots
    ns nt tag window mass f g u v z charged paired x hx e he vel bill delta a b ha hb out
  have early : h ≤ (g₀:ℝ) := small.trans (min_le_left ..)
  have late : h ≤ (g₁:ℝ) := small.trans (min_le_right ..)
  let live := Finset.univ.filter (fun j : J => ‖x-z j‖ ≤ (d:ℝ)*(2/h^par.β))
  have close (j : J) (hit : j ∈ live) : ‖x-z j‖ ≤ (d:ℝ)*(2/h^par.β) :=
    (Finset.mem_filter.mp hit).2
  have miss (j : J) (no : j ∉ live) : ¬ ‖x-z j‖ ≤ (d:ℝ)*(2/h^par.β) :=
    fun h' => no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
  have run (raw actual : J → M → Y) (s : J → ℝ) (hs : ∀ j, |s j| ≤ h^(-par.η))
      (side : raw = f ∨ raw = g)
      (off : ∀ j, j ∉ live → vel j (actual j) = vel j (raw j))
      (draw : ∀ j, ‖vel j (actual j)-vel j (raw j)‖ ≤ bill) :
      let sum := ∑ j, s j • vel j (actual j)
      ‖sum-K.starProjection sum‖ ≤ h^(blockExponent stage/8192) := by
    intro sum
    refine owner_return_residual par ns nt bn hp late r d mesh tag x live close K
      (fun j => vel j (raw j)) (fun j => vel j (actual j)) s hs off (fun j _ => draw j) ?_
    refine nominal h hp early r d mesh narrow y w F ob σ N K gap ns nt tag
      (fun j => Real.sqrt (mass j) • raw j) ?_ x hx e he s hs
    intro j
    obtain ⟨hz,m,β,coord,left,right,companion⟩ := paired j
    obtain ⟨tuple,damp,_,_,_,_,_,_,re,im⟩ := companion
    refine ⟨hz,m,β,coord,mass j,raw j,damp,tuple,left,right,charged j,rfl,?_⟩
    rcases side with real | imag
    · rw [real]
      exact Or.inl re
    · rw [imag]
      exact Or.inr im
  have real := run f u a ha (.inl rfl) (fun j no => ((delta j).1 (miss j no)).1)
    (fun j => (delta j).2.1)
  have imag := run g v b hb (.inr rfl) (fun j no => ((delta j).1 (miss j no)).2)
    (fun j => (delta j).2.2)
  unfold out
  rw [Finset.sum_add_distrib,map_add,add_sub_add_comm,two_mul]
  exact (norm_add_le _ _).trans (add_le_add real imag)

#print axioms owner_paired_rows
end CriticalEmbedding.Feedback.PhysicalBand
