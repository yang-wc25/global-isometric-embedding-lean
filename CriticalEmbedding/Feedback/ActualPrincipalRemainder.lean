import CriticalEmbedding.Convergence.PhysicalQuarticComponents

/-! Restore the full principal after solving its early part. The actual
two fields, carrier, reference and physical wavelength remain fixed.
The omitted source enters with its sign and with its own measured jet.
-/

noncomputable section
open Set Manifold Bundle Filter GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped ContDiff Topology
namespace CriticalEmbedding.Convergence
open Installation Correction.Phase1 Smoothing

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M]
  [IsManifold 𝓘(ℝ,E n) ∞ M]
local notation "X" => CriticalEmbedding.E n
local notation "Y" => CriticalEmbedding.E (criticalDim n)

/-- Intersect the actual open windows before subtracting the jets.
This also covers a zero price or a zero physical scale. -/
def QuarticComponentJet.paid_sub {f g : X → ℝ} {z : X} {k : ℕ} {δ c d : ℝ}
    (F₀ : QuarticComponentJet f z k δ c) (G₀ : QuarticComponentJet g z k δ d)
    (hδ : 0 ≤ δ) : QuarticComponentJet (fun y => f y-g y) z k δ (c+d) := by
  let O := F₀.window ∩ G₀.window
  have op : IsOpen O := F₀.isOpen.inter G₀.isOpen
  have hz : z ∈ O := ⟨F₀.mem,G₀.mem⟩
  have hf := F₀.reg.contDiffAt (F₀.isOpen.mem_nhds F₀.mem)
  have hg := G₀.reg.contDiffAt (G₀.isOpen.mem_nhds G₀.mem)
  refine ⟨O,op,hz,(hf.sub hg).contDiffWithinAt,?_⟩
  rw [iteratedFDerivWithin_of_isOpen k op hz]
  change δ^k * ‖iteratedFDeriv ℝ k (f-g) z‖ ≤ c+d
  rw [iteratedFDeriv_sub_apply hf hg]
  have a := F₀.bound
  have b := G₀.bound
  rw [iteratedFDerivWithin_of_isOpen k F₀.isOpen F₀.mem] at a
  rw [iteratedFDerivWithin_of_isOpen k G₀.isOpen G₀.mem] at b
  exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg hδ k)).trans
    (by rw [mul_add]; exact add_le_add a b)

/-- The full forcing retains both ordered cross terms through its
actual difference from the solved principal. No carrier derivative
is discarded: the difference is already inside the measured jet. -/
def QuarticComponentJet.complete_principal
    {strain : X → ℝ} {carrier early full : X → ℂ} {z : X} {k : ℕ} {δ fee tail : ℝ}
    (solved : QuarticComponentJet (fun y => strain y-(carrier y*early y).re) z k δ fee)
    (omitted : QuarticComponentJet (fun y => (carrier y*(full y-early y)).re) z k δ tail)
    (hδ : 0 ≤ δ) :
    QuarticComponentJet (fun y => strain y-(carrier y*full y).re) z k δ (fee+tail) := by
  let combined := solved.paid_sub omitted hδ
  have same : (fun y => strain y-(carrier y*full y).re) =
      (fun y => (strain y-(carrier y*early y).re)-(carrier y*(full y-early y)).re) := by
    funext y
    rw [mul_sub,Complex.sub_re]
    ring
  rw [same]
  exact combined

private theorem completed_transport_price {w : ℝ} (hw : w ≠ 0) (ζ P Q T : ℂ) :
    w*(ζ*(T-(Q-P)/(w:ℂ))).re = w*(ζ*T).re-(ζ*(Q-P)).re := by
  have nonzero : (w:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
  have identity : (w:ℂ)*(ζ*(T-(Q-P)/(w:ℂ))) = (w:ℂ)*(ζ*T)-ζ*(Q-P) := by
    field_simp [nonzero] <;> ring
  simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] using congrArg Complex.re identity

/-- The completed transport represents exactly the already selected
real and imaginary fields. Its wavelength cancels algebraically,
so completing the principal adds only the paid omitted-source jet. -/
def QuarticModeGerm.complete_principal
    {V : QuarticModeField n M} {F : M → Y} {e : OpenPartialHomeomorph M X}
    {a b z : X} {k : ℕ} {σ δ w fee tail : ℝ} {carrier early full : X → ℂ}
    (old : QuarticModeGerm V F e a b z k σ δ w fee carrier early)
    (omitted : QuarticComponentJet (fun y => (carrier y*(full y-early y)).re) z k δ tail)
    (hδ : 0 ≤ δ) (hw : w ≠ 0) :
    QuarticModeGerm V F e a b z k σ δ w (fee+tail) carrier full := by
  let transport := fun y => old.transport y-(full y-early y)/(w:ℂ)
  let difference := old.jet.paid_sub omitted hδ
  have same : (fun y => w*(carrier y*transport y).re) =
      (fun y => w*(carrier y*old.transport y).re-(carrier y*(full y-early y)).re) := by
    funext y
    exact completed_transport_price hw _ _ _ _
  let jet : QuarticComponentJet (fun y => w*(carrier y*transport y).re) z k δ (fee+tail) :=
    ⟨difference.window,difference.isOpen,difference.mem,
      by rw [same]; exact difference.reg,
      by rw [same]; exact difference.bound⟩
  refine ⟨transport,jet,?_,?_⟩
  · intro y hy
    exact old.nonzero y hy.1
  intro y hy
  have balance : full y+(w:ℂ)*transport y = early y+(w:ℂ)*old.transport y := by
    have nonzero : (w:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw
    dsimp only [transport]
    field_simp [nonzero] <;> ring
  rw [balance]
  exact old.demodulated y hy.1

#print axioms QuarticComponentJet.paid_sub
#print axioms QuarticComponentJet.complete_principal
#print axioms QuarticModeGerm.complete_principal

end CriticalEmbedding.Convergence
end
