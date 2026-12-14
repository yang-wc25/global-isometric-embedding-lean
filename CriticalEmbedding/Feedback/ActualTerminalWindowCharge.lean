import CriticalEmbedding.Convergence.PhysicalSpatialQuarticAssembly

/-! Restrict the bills to the closed windows of the very same purchased pair.
The transport used by the measured germ remains fixed, including where both
fields vanish. No information about the carrier outside that germ is needed. -/

noncomputable section
open Set Function Filter Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology Classical
namespace CriticalEmbedding.Convergence
open Endpoint Installation Correction.Phase1 Smoothing Correction.IntegerCarriers
set_option backward.isDefEq.respectTransparency false

variable {κ idx M Cut : Type*} {n : ℕ} [DecidableEq κ] [Fintype Cut]
  [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ,E n) ∞ M]
  {L : MixedPhysicalSite κ idx n M} {U V Z : MixedPhysicalWeight κ n M} {i : Fin 3}
local notation "X" => E n
local notation "Y" => E (criticalDim n)
local notation "IM" => 𝓘(ℝ,E n)

private theorem terminal_off_transport (σ w : ℝ) (ζ P T : ℂ) (hs : σ ≠ 0)
    (zero : (ζ*P).re = 0) (dem : (0:ℂ) = (σ:ℂ)*(P+(w:ℂ)*T)) :
    w*(ζ*T).re = 0 := by
  have cancelled := (mul_eq_zero.mp dem.symm).resolve_left (Complex.ofReal_ne_zero.mpr hs)
  calc
    _ = ((w:ℂ)*(ζ*T)).re := by
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    _ = (ζ*(P+(w:ℂ)*T)).re := by
      rw [mul_add,Complex.add_re,zero,zero_add,mul_left_comm ζ]
    _ = 0 := by rw [cancelled,mul_zero,Complex.zero_re]

private theorem terminal_zero_germ {p : QuarticModeField n M} {F : M → Y}
    {e : OpenPartialHomeomorph M X} {u v z : X} {k : ℕ} {σ δ w fee : ℝ}
    {carrier principal : X → ℂ}
    (g : QuarticModeGerm p F e u v z k σ δ w fee carrier principal)
    (hs : σ ≠ 0) (O : Set X) (op : IsOpen O) (here : z ∈ O)
    (fields : ∀ y ∈ O, e.symm y ∉ tsupport p.realField ∪ tsupport p.imagField)
    (principalZero : ∀ y ∈ O, (carrier y*principal y).re = 0) :
    Nonempty (QuarticModeGerm p F e u v z k σ δ w 0 carrier principal) := by
  let place := g.jet.window ∩ O
  have atZ : z ∈ place := ⟨g.jet.mem,here⟩
  have zero : EqOn (fun y => w*(carrier y*g.transport y).re) 0 place := by
    intro y hy
    let first := fun (f : M → Y) => deriv (fun t : ℝ => quarticPacketComponent e u v
      (inducedMetric (I:=IM) (fun x => F x + t • f x)) y) 0
    have gone (f : M → Y) (off : e.symm y ∉ tsupport f) : first f = 0 :=
      quarticMetricPath_off_support F f (e.symm y) off
        (inverseChartTangent e y u) (inverseChartTangent e y v)
    have dem : (carrier y)⁻¹ * ((first p.realField:ℂ)+Complex.I*(first p.imagField:ℂ)) =
        (σ:ℂ)*(principal y+(w:ℂ)*g.transport y) := g.demodulated y hy.1
    rw [gone p.realField (fun hin => fields y hy.2 (Or.inl hin)),
      gone p.imagField (fun hin => fields y hy.2 (Or.inr hin)),
      Complex.ofReal_zero,mul_zero,add_zero,mul_zero] at dem
    exact terminal_off_transport σ w (carrier y) (principal y) (g.transport y) hs
      (principalZero y hy.2) dem
  let jet : QuarticComponentJet (fun y => w*(carrier y*g.transport y).re) z k δ 0 :=
    ⟨place,g.jet.isOpen.inter op,atZ,g.jet.reg.mono inter_subset_left,by
      rw [zero.iteratedFDerivWithin (𝕜:=ℝ) k atZ,iteratedFDerivWithin_zero]
      simp⟩
  exact ⟨⟨g.transport,jet,fun y hy => g.nonzero y hy.1,fun y hy => g.demodulated y hy.1⟩⟩

variable (G : RegisteredGridSpectrum L U V Z i Cut)
local notation "cellAt" => mixedGridCell G.labels

/-- A closed-window restriction of one original mode, with both fields
and both coordinate prices evaluated at the original physical width. -/
theorem RegisteredGridSpectrum.terminal_window_mode
    (data : QuarticComponentData n idx G.count) (W : Cut → Set M)
    (a : Fin G.count) (p : QuarticModeField n M) (m : ℕ)
    (closed : IsClosed (W (cellAt a)))
    (mask : tsupport (G.partition (cellAt a)) ⊆ W (cellAt a))
    (placed : tsupport p.realField ∪ tsupport p.imagField ⊆ W (cellAt a))
    (read : G.reads data a)
    (ready : data.ModeReady L.chart L.obs L.reference L.σ L.δ m a p)
    (imag : ∀ b z, z ∈ L.obs b →
      NativePacketBound (L.chart b) z (m+2) L.δ p.imagField (data.packetValue b z a)) :
    let paid := G.windowPrices data W
    G.reads paid a ∧ paid.ModeReady L.chart L.obs L.reference L.σ L.δ m a p ∧
    ∀ b z, z ∈ L.obs b →
      NativePacketBound (L.chart b) z (m+2) L.δ p.imagField (paid.packetValue b z a) := by
  intro paid
  refine ⟨(G.reads_windowPrices data W a).mpr read,?_,?_⟩
  · intro b z hz
    by_cases live : (L.chart b).symm z ∈ W (cellAt a)
    · simpa only [paid,RegisteredGridSpectrum.windowPrices,if_pos live] using ready b z hz
    simp only [paid,RegisteredGridSpectrum.windowPrices,if_neg live,zero_mul]
    let e := L.chart b
    have target : z ∈ e.target :=
      nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz
    refine ⟨nativePacketBound_off_support p.realField e z target
      (fun h => live (placed (Or.inl h))) _ _,?_⟩
    intro k hk u v
    obtain ⟨g⟩ := (ready b z hz).2 k hk u v
    let O := e.target ∩ (e.symm : X → M) ⁻¹' (W (cellAt a))ᶜ
    refine terminal_zero_germ g (mul_ne_zero L.scale.property.ne' L.slope_ne)
      O (e.isOpen_inter_preimage_symm closed.isOpen_compl) ⟨target,live⟩
      (fun _ hy hit => hy.2 (placed hit)) ?_
    intro y hy
    have part : G.partition (cellAt a) ((L.chart b).symm y) = 0 := by
      by_contra nz
      exact hy.2 (mask (subset_tsupport (G.partition (cellAt a) : M → ℝ) nz))
    rw [read b y hy.1 u v]
    simp only [RegisteredGridSpectrum.entry,part,zero_mul,add_zero,zero_div]
  intro b z hz
  by_cases live : (L.chart b).symm z ∈ W (cellAt a)
  · simpa only [paid,RegisteredGridSpectrum.windowPrices,if_pos live] using imag b z hz
  simp only [paid,RegisteredGridSpectrum.windowPrices,if_neg live]
  exact nativePacketBound_off_support p.imagField (L.chart b) z
    (nativeOuterCutoff_support_in_chart (L.atlas.supportCutoff b) _ _ hz)
    (fun h => live (placed (Or.inr h))) _ _

#print axioms RegisteredGridSpectrum.terminal_window_mode

private theorem terminal_window_le
    (hn : 0 < n) (data : QuarticComponentData n idx G.count) (W : Cut → Set M)
    (a : Fin G.count) (p : QuarticModeField n M) (m : ℕ)
    (ready : data.ModeReady L.chart L.obs L.reference L.σ L.δ m a p)
    (b : idx) (z : X) (hz : z ∈ L.obs b) :
    let paid := G.windowPrices data W
    paid.packetValue b z a ≤ data.packetValue b z a ∧
    ∀ k ≤ m, paid.packetError b z k a ≤ data.packetError b z k a := by
  intro paid
  by_cases live : (L.chart b).symm z ∈ W (cellAt a)
  · simp only [paid,RegisteredGridSpectrum.windowPrices,if_pos live,le_refl,implies_true,and_self]
  simp only [paid,RegisteredGridSpectrum.windowPrices,if_neg live]
  obtain ⟨move,slots⟩ := ready b z hz
  refine ⟨(norm_nonneg _).trans move.1,?_⟩
  intro k hk
  have rank : 0 < Module.finrank ℝ (E n) := by simpa using hn
  letI : Nontrivial (E n) := Module.finrank_pos_iff.mp rank
  obtain ⟨u,ne⟩ := exists_ne (0:X)
  have nu := norm_pos_iff.mpr ne
  obtain ⟨g⟩ := slots k hk u u
  have width : 0 ≤ L.δ := Real.rpow_nonneg L.positive.le _
  have test : 0 ≤ data.packetError b z k a * (‖u‖*‖u‖) :=
    (mul_nonneg (pow_nonneg width k) (norm_nonneg _)).trans g.jet.bound
  exact nonneg_of_mul_nonneg_left test (mul_pos nu nu)

/-- Nonnegativity follows from the observed velocity and a single nonzero
direction in the paid tensor estimate. Thus clipping preserves the exact
bill, without a separate sign premise for any individual price. -/
theorem RegisteredGridSpectrum.terminal_window_bill
    (hn : 0 < n) (data : QuarticComponentData n idx G.count) (W : Cut → Set M)
    (p : Fin G.count → QuarticModeField n M) (m : ℕ)
    (keep : Fin G.count → Prop) [DecidablePred keep]
    (ready : ∀ a, keep a → data.ModeReady L.chart L.obs L.reference L.σ L.δ m a (p a))
    (bill : quarticModeBill L i.succ m data keep) :
    quarticModeBill L i.succ m (G.windowPrices data W) keep := by
  intro b z hz
  have smaller (a : Fin G.count) (ha : a ∈ Finset.univ.filter keep) :=
    terminal_window_le G hn data W a (p a) m (ready a (Finset.mem_filter.mp ha).2) b z hz
  have scale := pow_nonneg (Real.sqrt_nonneg L.amplitude) (i.succ.val+1)
  refine ⟨(mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
    (smaller a ha).1) scale).trans (bill b z hz).1,?_⟩
  intro k hk
  exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha =>
    (smaller a ha).2 k hk) scale).trans ((bill b z hz).2 k hk)

#print axioms RegisteredGridSpectrum.terminal_window_bill
end CriticalEmbedding.Convergence
end
