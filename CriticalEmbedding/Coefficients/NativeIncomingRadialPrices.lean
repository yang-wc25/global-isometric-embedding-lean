import CriticalEmbedding.Coefficients.OriginalPulseMarkedPacket

/-! The incoming radial factor of a funded receiver has one normalized
jet price across the finite chart family. The same radius works for
every carrying state and requires no derivative of a moving normal
frame. -/

noncomputable section

namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths

open Set Function Manifold GlobalEmbedding.Paper
open Installation Installation.FiniteInstallationFamily Installation.NativeAccelerationJets
  Installation.PulseWindowAcceleration Coefficients.NativeStress
open scoped Classical ContDiff Topology InnerProductSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CriticalEmbedding.E n) M]
  [IsManifold 𝓘(ℝ,CriticalEmbedding.E n) ∞ M]
local notation "Model" => CriticalEmbedding.E n
local notation "IM" => 𝓘(ℝ,Model)

/-- Price the unit affine field multiplied by the radial coordinate
of the genuine pulse. Each number precedes the responding graph and
the carried weak/spare columns. -/
theorem incoming_radial_jet_prices {«ι» : Type*} [Finite «ι»] (k J : ℕ)
    (e : «ι» → OpenPartialHomeomorph M Model) (he : ∀ l,e l∈IsManifold.maximalAtlas IM ∞ M)
    (K U : «ι» → Set Model) (compact : ∀ l,IsCompact (K l)) (opened : ∀ l,IsOpen (U l))
    (seen : ∀ l,K l⊆U l) (chart : ∀ l,U l⊆(e l).target)
    (φ : M → ℝ) (hφ : ContMDiff IM 𝓘(ℝ,ℝ) ∞ φ) :
    ∃ Q>(0:ℝ),∀ weight : Fin k → M → ℝ,
      (∀ i,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (weight i)) → (∀ i x,|weight i x|≤1) →
      ∃ limit>(0:ℝ),limit≤1 ∧ ∀ (base rp : Scale),(base:ℝ)≤limit → (rp:ℝ)≤base →
      ∀ {N m' : ℕ} (data : Recipe M m' k),data.weight=weight → data.pulsePhase=φ →
      ∀ (cols : InitialColumns M N m' k) (F : M → CriticalEmbedding.E N) (st : State M N)
        (valid : cols.Valid (n:=n) data F) (carry : Carries (n:=n) F st)
        (l : «ι») (V S : Set Model),IsOpen V → V⊆U l → S⊆V∩K l →
      let mark := incomingPulseMark data cols F st valid carry rp
      JetBudget J rp V S (fun y => (mark ((e l).symm y)).val) Q := by
  let ψ (l : «ι») := φ ∘ ((e l).symm : Model → M)
  have reg (l : «ι») : ContDiffOn ℝ ∞ (ψ l) (U l) :=
    (hφ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn.mono (chart l)
  obtain ⟨Q,hQ,paid⟩ := exists_prepaid_parametric_pulse_price_bank (Entry:=Unit) (Target:=ℝ)
    k J ({0}:Set ℝ) K U isCompact_singleton compact opened seen
    (fun _ _ _ => 0) (fun _ _ _ => 1) (fun _ _ => contDiffOn_const)
    (fun _ _ => contDiffOn_const) ψ reg
  refine ⟨Q,hQ,?_⟩
  intro weight ws bound
  let w (l : «ι») (y : Model) (i : Fin k) := weight i ((e l).symm y)
  have ws' (l : «ι») : ContDiffOn ℝ ∞ (w l) (U l) := by
    apply contDiffOn_pi.mpr
    intro i
    exact ((ws i).comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (he l))).contDiffOn.mono (chart l)
  obtain ⟨limit,hlimit,one,buy⟩ := paid w ws' (fun _ y _ i => bound i _)
  refine ⟨limit,hlimit,one,?_⟩
  intro base rp narrow below N m' data hw phase cols F st valid carry l V S hV use obs mark
  let spare (y : Model) := st.read cols.spare ((e l).symm y)
  let weak (i : Fin k) (y : Model) := st.read (cols.weak i) ((e l).symm y)
  have hp (y : Model) (_ : y∈V) : inner ℝ (spare y) (spare y)=1 := by
    let x := (e l).symm y
    exact (carry.inner_eq x _ _ (valid.spare_mem x) (valid.spare_mem x)).trans (valid.spare_inner x)
  have hv (y : Model) (_ : y∈V) (i : Fin k) (weightActive : w l y i≠0) :
      inner ℝ (spare y) (weak i y)=0 ∧ inner ℝ (weak i y) (weak i y)=1 := by
    let x := (e l).symm y
    have nz : data.weight i x ≠ 0 := by rw [hw]; exact weightActive
    exact ⟨(carry.inner_eq x _ _ (valid.spare_mem x) (valid.weak_mem i x nz)).trans (valid.spare_weak i x nz),
      (carry.inner_eq x _ _ (valid.weak_mem i x nz) (valid.weak_mem i x nz)).trans (valid.weak_inner i x nz)⟩
  have full := (buy base narrow (fun _ => rp) (fun _ => below) 0 (mem_singleton _)
    l V S hV use obs (CriticalEmbedding.E N) spare weak hp hv ()).1
  let radial (y : Model) := ‖acceleration (spare y) (w l y) (fun i => weak i y) (ψ l y/(rp:ℝ))‖
  have fee : JetBudget J rp V S radial Q := by
    simpa only [sub_zero,smul_eq_mul,mul_one,zero_add,radial] using full
  have actual : radial=fun y => (mark ((e l).symm y)).val := by
    funext y
    let x := (e l).symm y
    change ‖acceleration (st.read cols.spare x) (fun i => weight i x)
        (fun i => st.read (cols.weak i) x) (φ x/(rp:ℝ))‖ =
      ‖acceleration (st.read cols.spare x) (fun i => data.weight i x)
        (fun i => st.read (cols.weak i) x) ((rp:ℝ)⁻¹*data.pulsePhase x)‖
    rw [hw,phase,div_eq_inv_mul]
  rw [← actual]
  exact fee

#print axioms incoming_radial_jet_prices

end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
