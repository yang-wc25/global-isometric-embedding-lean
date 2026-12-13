import CriticalEmbedding.Feedback.OwnerChartRows
import CriticalEmbedding.Feedback.HarmonicModeBill

/-! Restore the selected sign without changing the physical field or its price. -/

noncomputable section
open Set Function Manifold IsManifold Bundle GlobalEmbedding.Offline GlobalEmbedding.Paper
open scoped BigOperators ContDiff Topology
namespace CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
open CriticalEmbedding.Endpoint CriticalEmbedding.Convergence CriticalEmbedding.Correction.IntegerCarriers
open scoped Classical
open CriticalEmbedding.Installation CriticalEmbedding.Correction.Phase1 CriticalEmbedding.Convergence.Smoothing

section HarmonicPairWindows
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

open CriticalEmbedding.Phase1
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 13000
attribute [local instance 2100] ContinuousLinearMap.toNormedAddCommGroup
local notation "Pos" => {v : ℝ // 0 < v}

/-- Read a single demodulated pair before assembling the modes into
a weight. The mean and the other letters are absent from this formula. -/
def registeredHarmonicPair (site : MixedPhysicalSite κ idx n M) (o : idx)
    (letter : κ →₀ ℤ) (p : QuarticModeField n M) (x : X) :=
  let e := site.chart o
  let re := (actualVelocity (I:=IM) p.realField (e.symm x)).comp (inverseChartTangent e x)
  let im := (actualVelocity (I:=IM) p.imagField (e.symm x)).comp (inverseChartTangent e x)
  let a := (materialIntegerPhase letter (site.phase o) (site.wavelength o) x)⁻¹
  (a.re • re-a.im • im,(-a.im) • re-a.re • im)

/-- A single home width at the highest needed order suffices. -/
def RegisteredHarmonicPairJet (site : MixedPhysicalSite κ idx n M)
    (m : ℕ) (low high allowance : ℝ) (o : idx) (domain samples : Set X)
    (letter : κ →₀ ℤ) (p : QuarticModeField n M) : Prop :=
  ∃ (x : ℝ) (u : Pos) (f : ℝ), (x = low ∨ x = high) ∧
    site.amplitude^x ≤ 2*(u:ℝ)^2 ∧
    ForcingJet (m+2) u domain samples (fun y => (registeredHarmonicPair site o letter p y).1) f ∧
    ForcingJet (m+2) u domain samples (fun y => (registeredHarmonicPair site o letter p y).2) f ∧
    (u:ℝ)^3*f ≤ allowance


open scoped ComplexConjugate

/-- The sign chosen by the grid may be the negative of the positive
harmonic used by the solver. Conjugation preserves the first operator
and reverses the second one, including its derivatives on the collar. -/
theorem RegisteredHarmonicPairJet.registered_neg
    {site : MixedPhysicalSite κ idx n M} {o : idx} {m : ℕ} {low high allowance : ℝ}
    {Ω sample : Set X} {s : κ →₀ ℤ} {P : QuarticModeField n M}
    (bought : RegisteredHarmonicPairJet site m low high allowance o Ω sample s P)
    (smooth : ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ P.imagField)
    (op : IsOpen Ω) (sub : sample ⊆ Ω) :
    RegisteredHarmonicPairJet site m low high allowance o Ω sample (-s) P.registered_neg_imag := by
  have pair (z : X) :
      registeredHarmonicPair site o (-s) P.registered_neg_imag z =
        ((registeredHarmonicPair site o s P z).1,-(registeredHarmonicPair site o s P z).2) := by
    let e := site.chart o
    have ph : materialIntegerPhase (-s) (site.phase o) (site.wavelength o) z =
        conj (materialIntegerPhase s (site.phase o) (site.wavelength o) z) := by
      simpa only [zero_sub,materialIntegerPhase_zero,mul_one] using
        materialIntegerPhase_sub s 0 (site.phase o) (site.wavelength o) z
    have neg : actualVelocity (I:=IM) (-P.imagField) (e.symm z) =
        -actualVelocity (I:=IM) P.imagField (e.symm z) := by
      have vel : actualVelocity (I:=IM) (fun x => (-1:ℝ) • P.imagField x) (e.symm z) =
          (-1:ℝ) • actualVelocity (I:=IM) P.imagField (e.symm z) :=
        const_smul_mfderiv (smooth.mdifferentiable (by simp) (e.symm z)) (-1:ℝ)
      have eq : (fun x => (-1:ℝ) • P.imagField x) = -P.imagField := by ext; simp
      rw [eq] at vel
      apply ContinuousLinearMap.ext
      intro u
      simpa using congrArg (fun d => d u) vel
    dsimp only [registeredHarmonicPair,QuarticModeField.registered_neg_imag]
    rw [ph,← map_inv₀,Complex.conj_re,Complex.conj_im,neg]
    have comp (f : TangentSpace IM (e.symm z) →L[ℝ] CriticalEmbedding.E (criticalDim n)) :
        (-f).comp (inverseChartTangent e z) = -(f.comp (inverseChartTangent e z)) := by
      ext
      simp
    rw [comp]
    apply Prod.ext <;> dsimp only <;> module
  obtain ⟨x,v,f,band,span,left,right,cost⟩ := bought
  refine ⟨x,v,f,band,span,?_,?_,cost⟩
  · simpa only [pair] using left
  · have swap : (fun z => (registeredHarmonicPair site o (-s) P.registered_neg_imag z).2) =
        -(fun z => (registeredHarmonicPair site o s P z).2) := funext fun z => congrArg Prod.snd (pair z)
    rw [swap]
    exact ForcingJet.neg op sub right

#print axioms RegisteredHarmonicPairJet.registered_neg


/-- Read the positive harmonic in the actual owner chart even if
the selected grid index retained its negative representative. Both
terms use the same cutoff and the same ordered pair of directions. -/
theorem _root_.CriticalEmbedding.Convergence.RegisteredGridSpectrum.registered_signed_owner
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X) (a : Fin G.count) (s : κ →₀ ℤ)
    (orientation : mixedGridLabel G.labels a = s ∨ mixedGridLabel G.labels a = -s)
    (u v z : X) :
    let c := mixedGridCell G.labels a
    let r := G.origin c
    let e := L.chart r
    let phase := L.phase r
    let wave := L.wavelength r
    let T := quarticFoldedSourceRows j (U.carriers phase wave)
      (V.carriers phase wave) (Z.carriers phase wave) e e s i (fun x => G.partition c (e.symm x))
    (materialIntegerPhase (mixedGridLabel G.labels a) phase wave z *
      integerReturnPrincipal j (G.registeredOwnerRows j a) u v z).re =
    (materialIntegerPhase s phase wave z * integerReturnPrincipal j T u v z).re := by
  intro c r e phase wave T
  let rows := fun l => quarticFoldedSourceRows j (U.carriers phase wave)
    (V.carriers phase wave) (Z.carriers phase wave) e e l i (fun x => G.partition c (e.symm x))
  change (materialIntegerPhase (mixedGridLabel G.labels a) phase wave z *
    integerReturnPrincipal j (rows (mixedGridLabel G.labels a)) u v z).re =
    (materialIntegerPhase s phase wave z * integerReturnPrincipal j (rows s) u v z).re
  rcases orientation with eq | eq
  · rw [eq]
  have ph : materialIntegerPhase (-s) phase wave z = conj (materialIntegerPhase s phase wave z) := by
    simpa only [zero_sub,materialIntegerPhase_zero,mul_one] using
      materialIntegerPhase_sub s 0 phase wave z
  have row : integerReturnPrincipal j (rows (-s)) u v z =
      conj (integerReturnPrincipal j (rows s) u v z) := by
    unfold rows
    rw [quarticFoldedSourceRows_neg]
    simp [integerReturnPrincipal] <;> ring
  rw [eq,ph,row,← map_mul,Complex.conj_re]

#print axioms CriticalEmbedding.Convergence.RegisteredGridSpectrum.registered_signed_owner

/-- Transport the supported packet and its demodulated pair along the
actual single-letter correspondence supplied by both split constructors. -/
theorem registered_harmonic_paired_slots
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
          z k L.δ ((bound * L.amplitude^decay) * (‖u‖*‖v‖))))
    (low high allowance : ℝ) (domain samples : Cut → Set X)
    (home : ∀ a, singleₕ a → RegisteredHarmonicPairJet L m low high allowance
      (G.origin (cellₕ a)) (domain (cellₕ a)) (samples (cellₕ a)) (mixedGridLabel G.labels a) (p a)) :
    ∃ harm : QuarticComponentData n idx G.count,
      harm.wavelength = wave ∧
      (∀ a, singleₕ a → G.reads harm a ∧
        harm.ModeReady L.chart L.obs L.reference L.σ L.δ m a (p a)) ∧
      quarticModeBill L i.succ m harm (fun a => singleₕ a) ∧
      (∀ a, singleₕ a → ∀ b z, z ∈ L.obs b →
        NativePacketBound (L.chart b) z (m+2) L.δ (p a).imagField (harm.packetValue b z a)) ∧
      ∀ (paidGrid : RegisteredGridSpectrum L U V Z i Cut), paidGrid = G →
        ∀ (modes : Fin paidGrid.count → QuarticModeField n M) (freq : Fin paidGrid.count → ℝ),
        (∀ a, (mixedGridLabel paidGrid.labels a).support.card ≤ 1 →
          ∃ t : Fin G.count, mixedGridCell paidGrid.labels a = cellₕ t ∧
            mixedGridLabel paidGrid.labels a = mixedGridLabel G.labels t ∧
            modes a = p t ∧ freq a = harm.wavelength t) →
        ∀ a, (mixedGridLabel paidGrid.labels a).support.card ≤ 1 →
          let c := mixedGridCell paidGrid.labels a
          tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆ W c ∧
          RegisteredHarmonicPairJet L m low high allowance (paidGrid.origin c) (domain c) (samples c)
            (mixedGridLabel paidGrid.labels a) (modes a) := by
  obtain ⟨harm,wavelength,read,bill,native⟩ := registered_harmonic_observed_slots G
    p wave m W mult palette bound loss growth decay hpal hb strict tiny closed covers geometry
    placed nonzero localCost
  refine ⟨harm,wavelength,read,bill,native,?_⟩
  intro paidGrid equal modes freq selected a ha c
  obtain ⟨t,cellEq,labelEq,modeEq,_⟩ := selected a ha
  have ht : singleₕ t := by rw [← labelEq]; exact ha
  have same : c = cellₕ t := cellEq
  have origins : paidGrid.origin = G.origin := congrArg (fun g => g.origin) equal
  rw [same,labelEq,modeEq,origins]
  exact ⟨placed t ht,home t ht⟩

#print axioms registered_harmonic_paired_slots

/-- A single measured discrepancy and one native packet estimate per
letter suffice for every observing chart and the two split constructors.
The atlas price uses the same window as the physical site. -/
theorem registered_harmonic_paired_slots_of_owner [Fintype idx]
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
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
    (low high allowance : ℝ) (domain samples : Cut → Set X)
    (source : ∀ a, singleₕ a →
      let c := cellₕ a
      let e := L.chart (G.origin c)
      let T := L.transition m
      let phase := materialIntegerPhase (mixedGridLabel G.labels a)
        (L.phase (G.origin c)) (L.wavelength (G.origin c))
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ (p a).imagField ∧
      IsOpen (domain c) ∧ samples c ⊆ domain c ∧ domain c ⊆ e.target ∧
      W c ⊆ e.symm '' samples c ∧ W c ⊆ L.window (G.origin c) ∧
      ∃ (d : Pos) (C D₀ : ℝ) (err : X → ChartForm X), 0 ≤ C ∧
        ContDiffOn ℝ ∞ err (domain c) ∧
        (∀ x ∈ domain c, ∀ u v : X,
          quarticPacketComponent e u v
            (linearStrain (I:=IM) L.σ L.reference (p a).realField) x -
            (phase x * integerReturnPrincipal j (G.registeredOwnerRows j a) u v x).re = err x u v) ∧
        (∀ q ≤ m, ∀ u v : X, ForcingJet q d (domain c) (samples c) (fun x => err x u v) (C*‖u‖*‖v‖)) ∧
        (∀ x ∈ samples c, NativePacketBound e x (m+2) L.δ (p a).realField D₀ ∧
          NativePacketBound e x (m+2) L.δ (p a).imagField D₀) ∧
        packetTransitionPrice T (m+2)*D₀ ≤ bound*L.amplitude^(-growth-L.exponent*(i.succ.val:ℝ)) ∧
        ∀ k ≤ m, packetTransportPrice T k * ((max 1 (L.δ/(d:ℝ)))^k*C) ≤ bound*L.amplitude^decay)
    (home : ∀ a, singleₕ a → RegisteredHarmonicPairJet L m low high allowance
      (G.origin (cellₕ a)) (domain (cellₕ a)) (samples (cellₕ a)) (mixedGridLabel G.labels a) (p a)) :
    ∃ harm : QuarticComponentData n idx G.count,
      harm.wavelength = wave ∧
      (∀ a, singleₕ a → G.reads harm a ∧
        harm.ModeReady L.chart L.obs L.reference L.σ L.δ m a (p a)) ∧
      quarticModeBill L i.succ m harm (fun a => singleₕ a) ∧
      (∀ a, singleₕ a → ∀ b z, z ∈ L.obs b →
        NativePacketBound (L.chart b) z (m+2) L.δ (p a).imagField (harm.packetValue b z a)) ∧
      ∀ (paidGrid : RegisteredGridSpectrum L U V Z i Cut), paidGrid = G →
        ∀ (modes : Fin paidGrid.count → QuarticModeField n M) (freq : Fin paidGrid.count → ℝ),
        (∀ a, (mixedGridLabel paidGrid.labels a).support.card ≤ 1 →
          ∃ t : Fin G.count, mixedGridCell paidGrid.labels a = cellₕ t ∧
            mixedGridLabel paidGrid.labels a = mixedGridLabel G.labels t ∧
            modes a = p t ∧ freq a = harm.wavelength t) →
        ∀ a, (mixedGridLabel paidGrid.labels a).support.card ≤ 1 →
          let c := mixedGridCell paidGrid.labels a
          tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆ W c ∧
          RegisteredHarmonicPairJet L m low high allowance (paidGrid.origin c) (domain c) (samples c)
            (mixedGridLabel paidGrid.labels a) (modes a) := by
  refine registered_harmonic_paired_slots G p wave m W mult palette bound loss growth decay
    hpal hb strict tiny closed covers geometry placed nonzero ?_ low high allowance domain samples home
  intro a ha b z hz live
  obtain ⟨smooth,op,sub,target,inside,window,d,C,D₀,err,nn,reg,actual,jets,fields,move,pay⟩ :=
    source a ha
  have tr := L.atlas.integerPacketTransitionCost_spec L.window L.closed L.inside m
  refine G.registered_owner_cost a (p a) m smooth _ _ op sub target b z hz (inside live)
    d (L.transition m) C D₀ _ _ tr.1 nn
    (tr.2 L.center L.scale L.smallScale (G.origin (cellₕ a)) b z hz (window live))
    err reg ?_ jets fields move pay
  intro x hx u v
  rw [← G.registered_owner_principal j a x (target hx) u v]
  exact actual x hx u v

#print axioms registered_harmonic_paired_slots_of_owner

/-- The only harmonic calls required are at positive frequencies with
a nonzero folded value in the selected cell. Return fields indexed by
the original grid, with its actual signs, and pay each observing atlas. -/
theorem registered_harmonic_paired_slots_of_positive [Fintype idx]
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    (j : S ≃ₗ[ℝ] SymmetricSquare X)
    (m : ℕ) (W : Cut → Set M)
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
    (low high allowance : ℝ) (domain samples : Cut → Set X)
    (solve : ∀ c, ∀ l ∈ G.palette c, ∀ h : ℤ, 1 ≤ h → h ≤ (i.val:ℤ)+2 → h ≤ 4 →
      let s := Finsupp.single l h
      let r := G.origin c
      let e := L.chart r
      let T := L.transition m
      let φ := L.phase r
      let freqs := L.wavelength r
      let phase := materialIntegerPhase s φ freqs
      let rows := quarticFoldedSourceRows j (U.carriers φ freqs) (V.carriers φ freqs)
        (Z.carriers φ freqs) e e s i (fun x => G.partition c (e.symm x))
      (∃ z ∈ G.body c, ∃ u v, foldedIntegerSource (L.forcing U V Z i r u v z) s ≠ 0) →
      ∃ (P : QuarticModeField n M) (freq : ℝ), freq ≠ 0 ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ W c ∧
      RegisteredHarmonicPairJet L m low high allowance r (domain c) (samples c) s P ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ P.imagField ∧
      IsOpen (domain c) ∧ samples c ⊆ domain c ∧ domain c ⊆ e.target ∧
      W c ⊆ e.symm '' samples c ∧ W c ⊆ L.window (G.origin c) ∧
      ∃ (d : Pos) (C D₀ : ℝ) (err : X → ChartForm X), 0 ≤ C ∧
        ContDiffOn ℝ ∞ err (domain c) ∧
        (∀ x ∈ domain c, ∀ u v : X,
          quarticPacketComponent e u v
            (linearStrain (I:=IM) L.σ L.reference P.realField) x -
            (phase x * integerReturnPrincipal j rows u v x).re = err x u v) ∧
        (∀ q ≤ m, ∀ u v : X, ForcingJet q d (domain c) (samples c) (fun x => err x u v) (C*‖u‖*‖v‖)) ∧
        (∀ x ∈ samples c, NativePacketBound e x (m+2) L.δ P.realField D₀ ∧
          NativePacketBound e x (m+2) L.δ P.imagField D₀) ∧
        packetTransitionPrice T (m+2)*D₀ ≤ bound*L.amplitude^(-growth-L.exponent*(i.succ.val:ℝ)) ∧
        ∀ k ≤ m, packetTransportPrice T k * ((max 1 (L.δ/(d:ℝ)))^k*C) ≤ bound*L.amplitude^decay) :
    ∃ (p : Fin G.count → QuarticModeField n M) (wave : Fin G.count → ℝ), ∃ harm : QuarticComponentData n idx G.count,
      harm.wavelength = wave ∧
      (∀ a, singleₕ a → G.reads harm a ∧
        harm.ModeReady L.chart L.obs L.reference L.σ L.δ m a (p a)) ∧
      quarticModeBill L i.succ m harm (fun a => singleₕ a) ∧
      (∀ a, singleₕ a → ∀ b z, z ∈ L.obs b →
        NativePacketBound (L.chart b) z (m+2) L.δ (p a).imagField (harm.packetValue b z a)) ∧
      ∀ (paidGrid : RegisteredGridSpectrum L U V Z i Cut), paidGrid = G →
        ∀ (modes : Fin paidGrid.count → QuarticModeField n M) (freq : Fin paidGrid.count → ℝ),
        (∀ a, (mixedGridLabel paidGrid.labels a).support.card ≤ 1 →
          ∃ t : Fin G.count, mixedGridCell paidGrid.labels a = cellₕ t ∧
            mixedGridLabel paidGrid.labels a = mixedGridLabel G.labels t ∧
            modes a = p t ∧ freq a = harm.wavelength t) →
        ∀ a, (mixedGridLabel paidGrid.labels a).support.card ≤ 1 →
          let c := mixedGridCell paidGrid.labels a
          tsupport (modes a).realField ∪ tsupport (modes a).imagField ⊆ W c ∧
          RegisteredHarmonicPairJet L m low high allowance (paidGrid.origin c) (domain c) (samples c)
            (mixedGridLabel paidGrid.labels a) (modes a) := by
  classical
  have assigned : ∀ a, singleₕ a →
      let c := cellₕ a
      let r := G.origin c
      let e := L.chart r
      let T := L.transition m
      let phase := materialIntegerPhase (mixedGridLabel G.labels a) (L.phase r) (L.wavelength r)
      ∃ (P : QuarticModeField n M) (freq : ℝ), freq ≠ 0 ∧
      tsupport P.realField ∪ tsupport P.imagField ⊆ W c ∧
      RegisteredHarmonicPairJet L m low high allowance r (domain c) (samples c)
        (mixedGridLabel G.labels a) P ∧
      ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ P.imagField ∧
      IsOpen (domain c) ∧ samples c ⊆ domain c ∧ domain c ⊆ e.target ∧
      W c ⊆ e.symm '' samples c ∧ W c ⊆ L.window (G.origin c) ∧
      ∃ (d : Pos) (C D₀ : ℝ) (err : X → ChartForm X), 0 ≤ C ∧
        ContDiffOn ℝ ∞ err (domain c) ∧
        (∀ x ∈ domain c, ∀ u v : X,
          quarticPacketComponent e u v
            (linearStrain (I:=IM) L.σ L.reference P.realField) x -
            (phase x * integerReturnPrincipal j (G.registeredOwnerRows j a) u v x).re = err x u v) ∧
        (∀ q ≤ m, ∀ u v : X, ForcingJet q d (domain c) (samples c) (fun x => err x u v) (C*‖u‖*‖v‖)) ∧
        (∀ x ∈ samples c, NativePacketBound e x (m+2) L.δ P.realField D₀ ∧
          NativePacketBound e x (m+2) L.δ P.imagField D₀) ∧
        packetTransitionPrice T (m+2)*D₀ ≤ bound*L.amplitude^(-growth-L.exponent*(i.succ.val:ℝ)) ∧
        ∀ k ≤ m, packetTransportPrice T k * ((max 1 (L.δ/(d:ℝ)))^k*C) ≤ bound*L.amplitude^decay := by
    intro a single c r e T phase
    let word := mixedGridLabel G.labels a
    have selected : word ∈ selectedReturnWordSet (G.palette c) (i.val+2) (G.body c)
        (L.forcing U V Z i r) := (mixedGridIndex G.labels a).2.property
    rcases registered_selected_harmonic (grade:=i) selected with
      many | ⟨l,hl,h,lo,order,hi,sign,live⟩
    · exact False.elim (Nat.not_succ_le_self 1 (many.trans single))
    let s := Finsupp.single l h
    obtain ⟨P,w,nw,inside,home,smooth,op,sub,target,cover,window,
      d,C,D₀,err,nn,regular,actual,jets,fields,move,pay⟩ := solve c l hl h lo order hi live
    have oriented : ∃ Q : QuarticModeField n M,
        Q.realField = P.realField ∧
        tsupport Q.realField ∪ tsupport Q.imagField ⊆ W c ∧
        RegisteredHarmonicPairJet L m low high allowance r (domain c) (samples c) word Q ∧
        ContMDiff IM 𝓘(ℝ,CriticalEmbedding.E (criticalDim n)) ∞ Q.imagField ∧
        ∀ x ∈ samples c, NativePacketBound e x (m+2) L.δ Q.realField D₀ ∧
          NativePacketBound e x (m+2) L.δ Q.imagField D₀ := by
      rcases sign with hp | hn
      · rw [hp]
        exact ⟨P,rfl,inside,home,smooth,fields⟩
      rw [hn]
      refine ⟨P.registered_neg_imag,rfl,?_,home.registered_neg smooth op sub,smooth.neg,?_⟩
      · have same : tsupport (-P.imagField) = tsupport P.imagField := by
          unfold tsupport
          congr 1
          ext x
          simp [Function.mem_support]
        change tsupport P.realField ∪ tsupport (-P.imagField) ⊆ W c
        rwa [same]
      · intro x hx
        exact ⟨(fields x hx).1,(fields x hx).2.registered_neg (target (sub hx))⟩
    obtain ⟨Q,real,placed,book,good,native⟩ := oriented
    refine ⟨Q,w,nw,placed,book,good,op,sub,target,cover,window,
      d,C,D₀,err,nn,regular,?_,jets,native,move,pay⟩
    intro x hx u v
    rw [real]
    unfold phase
    rw [G.registered_signed_owner j a s sign u v x]
    exact actual x hx u v
  letI : Nonempty (QuarticModeField n M) := ⟨⟨0,0,contMDiff_const⟩⟩
  choose! p wave paid using assigned
  refine ⟨p,wave,?_⟩
  exact registered_harmonic_paired_slots_of_owner G j p wave m W mult palette bound loss growth decay
    hpal hb strict tiny closed covers geometry (fun a ha => (paid a ha).2.1)
    (fun a ha => (paid a ha).1) low high allowance domain samples
    (fun a ha => (paid a ha).2.2.2) (fun a ha => (paid a ha).2.2.1)

#print axioms registered_harmonic_paired_slots_of_positive

end HarmonicPairWindows
end CriticalEmbedding.Coefficients.FlagStarRows.SmallPaths
end
