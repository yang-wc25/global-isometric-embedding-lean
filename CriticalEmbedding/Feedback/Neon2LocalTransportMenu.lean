import CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu

/-!
# Unconditional `V`-Free Global Room Transport Menu (`Neon2LocalTransportMenu`)

Eliminates the global `(V, opV, Ω_core, hCentered, hInside)` open-box hypotheses from
`Neon2ContinuumTransportMenu.canonical_whitened_material_smooth` and
`Neon2ContinuumTransportMenu.exists_global_room_transport_menu` via local `ContDiffAt` gluing
around every `p₀ ∈ Ω`, using `nativeBackPoint (H p₀) (nativeForwardPoint (H p₀) (center p₀)) =
center p₀ ∈ O`!

This guarantees that `exists_global_room_transport_menu_unconditional` applies **directly on any
room window `O = Metric.ball x₀ t`** with `K_room ⊆ O` — even when `x₀ ≠ 0` and
`t = O(h^(e/2 - e/640)) ≪ h^par.β`!
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000

open Set Function Filter Metric MeasureTheory Matrix MvPolynomial Manifold Bundle
open GlobalEmbedding.Paper GlobalEmbedding.Offline
open scoped BigOperators Classical ContDiff Topology MatrixOrder ComplexOrder

namespace CriticalEmbedding.Feedback.Neon2LocalTransportMenu

open CriticalEmbedding CriticalEmbedding.Phase1 CriticalEmbedding.Endpoint
open CriticalEmbedding.Endpoint.PrimaryGaussianTransport
open CriticalEmbedding.Convergence CriticalEmbedding.Convergence.Smoothing
open CriticalEmbedding.NewBatch06 CriticalEmbedding.SignedPencils.P04
open CriticalEmbedding.Feedback.Neon2ContinuumTransportMenu

private theorem exists_local_open_prod_nhds {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {Ω : Set Z} {O : Set Y} (opΩ : IsOpen Ω) (opO : IsOpen O)
    (fwd : Z → Y) (back : Z × Y → Y)
    (p₀ : Z) (hp₀ : p₀ ∈ Ω)
    (hFwd : ContinuousAt fwd p₀) (hBack : ContinuousAt back (p₀, fwd p₀))
    (hMem : back (p₀, fwd p₀) ∈ O) :
    ∃ U₀ : Set Z, ∃ V₁ : Set Y,
      IsOpen U₀ ∧ IsOpen V₁ ∧ p₀ ∈ U₀ ∧ U₀ ⊆ Ω ∧
      MapsTo fwd U₀ V₁ ∧ (∀ p ∈ U₀, ∀ y ∈ V₁, back (p, y) ∈ O) := by
  have hPreO : back ⁻¹' O ∈ 𝓝 (p₀, fwd p₀) := hBack.preimage_mem_nhds (opO.mem_nhds hMem)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hPreO
  obtain ⟨U₁raw, hU₁raw, V₁raw, hV₁raw, hProdSub⟩ := hPreO
  obtain ⟨U₁, hU₁sub, hU₁open, hp₀U₁⟩ := _root_.mem_nhds_iff.mp hU₁raw
  obtain ⟨V₁, hV₁sub, hV₁open, hy₀V₁⟩ := _root_.mem_nhds_iff.mp hV₁raw
  obtain ⟨U₂, hU₂sub, hU₂open, hp₀U₂⟩ :=
    _root_.mem_nhds_iff.mp (hFwd.preimage_mem_nhds (hV₁open.mem_nhds hy₀V₁))
  refine ⟨Ω ∩ (U₁ ∩ U₂), V₁, opΩ.inter (hU₁open.inter hU₂open), hV₁open,
    ⟨hp₀, hp₀U₁, hp₀U₂⟩, inter_subset_left, fun p hp => hU₂sub hp.2.2, fun p hp y hy => ?_⟩
  exact hProdSub (show (p, y) ∈ U₁raw ×ˢ V₁raw from ⟨hU₁sub hp.2.1, hV₁sub hy⟩)

/-- **`V`-Free Pivot-Free Whitened Transport Smoothness**:
Replaces the global `(V, opV, centered, inside)` hypotheses of `canonical_whitened_material_smooth`
with `opO : IsOpen O` and `original : MapsTo center Ω O` by local `ContDiffAt` gluing! -/
theorem canonical_whitened_material_smooth_unconditional {n : ℕ} {Z κ ν : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [Fintype κ] [Fintype ν] [DecidableEq κ]
    (Ω : Set Z) (opΩ : IsOpen Ω) (O : Set (E n)) (opO : IsOpen O)
    (s : ℕ) (H : Z → Matrix (Fin n) (Fin n) ℂ) (center : Z → E n)
    (car conn : Z → E n → Matrix κ ν ℂ) (dir : Z → Fin n → E n → Matrix κ ν ℂ)
    (L : Z → Matrix (Fin 2) κ ℂ) (B : Z → ν → ℂ) (b : Z → ℂ)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (fun p => H p i j) Ω) (hc : ContDiffOn ℝ ∞ center Ω)
    (original : MapsTo center Ω O)
    (symm : ∀ p ∈ Ω, (H p).transpose = H p) (pos : ∀ p ∈ Ω, (phaseImaginaryWeight (H p)).PosDef)
    (sc : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z × E n => car p.1 p.2 a i) (Ω ×ˢ O))
    (sg : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z × E n => conn p.1 p.2 a i) (Ω ×ˢ O))
    (sd : ∀ l a i, ContDiffOn ℝ ∞ (fun p : Z × E n => dir p.1 l p.2 a i) (Ω ×ˢ O))
    (hL : ∀ a i, ContDiffOn ℝ ∞ (fun p => L p a i) Ω)
    (hB : ∀ i, ContDiffOn ℝ ∞ (fun p => B p i) Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hRange : ∀ p ∈ Ω, (Complex.I • car p (center p)).mulVecLin.range = (L p).mulVecLin.ker)
    (positive : ∀ p ∈ Ω, (twoColumnGram (nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p))).PosDef)
    (reserve : ∀ p ∈ Ω, ∀ u ≤ 3 * s + n, ∀ v ≤ 3 * s + n,
      let U := nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p)
      ((u : ℝ) + 1) * spectralPlus (gramCross U) (gramDet U) +
        ((v : ℝ) + 1) * spectralMinus (gramCross U) (gramDet U) ≠ 0) :
    let Q := fun p => nativeWhitenedOperator (H p) (center p) (car p) (conn p) (dir p) (b p)
    let R := fun p => canonicalCarrierRightInverse (Complex.I • car p (center p)) (L p)
    let U := fun p => nativeProjectedColumn (H p) (center p) (dir p) (L p) (B p)
    ∀ j ≤ s, ∀ f ∈ materialCoefficients Q R L B 1 U b j, SmoothColumnOn Ω f := by
  intro Q R U
  have hR : ∀ i a, ContDiffOn ℝ ∞ (fun p => R p i a) Ω :=
    canonicalCarrierRightInverse_smoothOn
      (fun a i => contDiffOn_const.mul
        ((sc a i).comp (contDiffOn_id.prodMk hc) (fun p hp => ⟨hp, original hp⟩)))
      hL hRange
  have hU (i a) := nativeProjectedColumn_smoothOn Ω O H center dir L B hH hc original symm pos sd hL hB i a
  have hFwdSm : ContDiffOn ℝ ∞ (fun p => nativeForwardPoint (H p) (center p)) Ω :=
    (nativeCoordinatePoint_smoothOn Ω H center hH hc symm pos).1
  have hBackSm : ContDiffOn ℝ ∞ (fun q : Z × E n => nativeBackPoint (H q.1) q.2) (Ω ×ˢ univ) :=
    (nativeCoordinatePoint_joint Ω H hH symm pos).2
  have hQ (j : ℕ) (f : Z → (ν → MvPolynomial (Fin n) ℂ)) (hf : SmoothColumnOn Ω f) :
      SmoothColumnOn Ω (fun p => Q p j (f p)) := by
    intro i e p₀ hp₀
    let y₀ : E n := nativeForwardPoint (H p₀) (center p₀)
    have hBackAt : nativeBackPoint (H p₀) y₀ = center p₀ :=
      nativeBackPoint_forward (H p₀) (symm p₀ hp₀) (pos p₀ hp₀) (center p₀)
    have hy₀Mem : nativeBackPoint (H p₀) y₀ ∈ O := by rw [hBackAt]; exact original hp₀
    have hContFwd : ContinuousAt (fun p => nativeForwardPoint (H p) (center p)) p₀ :=
      (hFwdSm.contDiffAt (opΩ.mem_nhds hp₀)).continuousAt
    have hContBack : ContinuousAt (fun q : Z × E n => nativeBackPoint (H q.1) q.2) (p₀, y₀) :=
      (hBackSm.contDiffAt ((opΩ.prod isOpen_univ).mem_nhds ⟨hp₀, mem_univ y₀⟩)).continuousAt
    obtain ⟨U₀, V₁, hU₀open, hV₁open, hp₀U₀, hU₀Ω, hCentered, hInside⟩ :=
      exists_local_open_prod_nhds opΩ opO
        (fun p => nativeForwardPoint (H p) (center p))
        (fun q => nativeBackPoint (H q.1) q.2)
        p₀ hp₀ hContFwd hContBack hy₀Mem
    have hLoc : SmoothColumnOn U₀ (fun p => Q p j (f p)) :=
      nativeMaterialOperator_smoothOn U₀ V₁ hU₀open hV₁open 1
        (fun p => whitenedHessian (H p))
        (fun p => nativeForwardPoint (H p) (center p))
        (fun p => nativeSource (H p) (car p))
        (fun p => nativeSource (H p) (conn p))
        (fun p => nativeDirections (H p) (dir p)) b
        (whitenedHessian_material_entries H U₀ (fun a b' => (hH a b').mono hU₀Ω)
          (fun p hp => symm p (hU₀Ω hp)) (fun p hp => pos p (hU₀Ω hp)))
        (hFwdSm.mono hU₀Ω) hCentered
        (nativeSource_joint U₀ O V₁ H car (fun a b' => (hH a b').mono hU₀Ω)
          (fun p hp => symm p (hU₀Ω hp)) (fun p hp => pos p (hU₀Ω hp))
          (fun a b' => (sc a b').mono (prod_mono hU₀Ω Subset.rfl)) hInside)
        (nativeSource_joint U₀ O V₁ H conn (fun a b' => (hH a b').mono hU₀Ω)
          (fun p hp => symm p (hU₀Ω hp)) (fun p hp => pos p (hU₀Ω hp))
          (fun a b' => (sg a b').mono (prod_mono hU₀Ω Subset.rfl)) hInside)
        (nativeDirections_joint U₀ O V₁ H dir (fun a b' => (hH a b').mono hU₀Ω)
          (fun p hp => symm p (hU₀Ω hp)) (fun p hp => pos p (hU₀Ω hp))
          (fun l a b' => (sd l a b').mono (prod_mono hU₀Ω Subset.rfl)) hInside)
        (hb.mono hU₀Ω) j f (fun a' e' => (hf a' e').mono hU₀Ω)
    exact ((hLoc i e).contDiffAt (hU₀open.mem_nhds hp₀U₀)).contDiffWithinAt
  exact materialCoefficients_smooth s Q R L B 1 zero_lt_one U b
    (fun j _ _ f hf => hQ j f hf) hR hL hB hU hb positive (by simpa only [Fintype.card_fin] using reserve)

/-- **`V`-Free Global Room Transport Menu (`exists_global_room_transport_menu_unconditional`)**:
Applies directly on ANY open `O ×ˢ Ω_ang` containing `K_room ×ˢ K_ang` with ZERO `(V, Ω_core,
hCentered, hInside)` requirements! -/
theorem exists_global_room_transport_menu_unconditional {n k : ℕ} {M S τ Θ : Type*}
    [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold 𝓘(ℝ, E n) ∞ M]
    [Fintype τ]
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    {F : M → E (criticalDim n)} {e : OpenPartialHomeomorph M (E n)} {μ : ℝ}
    («D» : NormalMeanChart S k F e μ) (full : Module.Basis τ ℝ S)
    (x₀ : E n) (O : Set (E n)) (opO : IsOpen O) (hx₀ : x₀ ∈ O) (hsub : O ⊆ «D».domain)
    (hSmall : ∀ z ∈ O,
      ‖«D».row z - «D».row x₀‖ * ‖metricRowRightInverse («D».metric x₀) («D».row x₀)‖ < 1)
    (hBalance : Module.finrank ℝ S = Module.finrank ℝ (E k) + n)
    (α : ℝ)
    (hShape : PhysicalShapeRowSource μ α (F ∘ (e.symm : E n → M)) «D».frame
      (fun _ => ContinuousLinearMap.id ℝ (E k)) «D».domain)
    (hImm : ∀ y ∈ «D».domain, Function.Injective (fderiv ℝ (F ∘ (e.symm : E n → M)) y))
    (Ω_ang : Set Θ) (opAng : IsOpen Ω_ang)
    (K_room : Set (E n)) (K_ang : Set Θ)
    (ckRoom : IsCompact K_room) (ckAng : IsCompact K_ang)
    (hKRoom : K_room ⊆ O) (hKAng : K_ang ⊆ Ω_ang)
    (H : E n × Θ → Matrix (Fin n) (Fin n) ℂ) (ξ : E n × Θ → StrongDual ℝ (E n))
    (bRight : E n × Θ → Fin 2 → StrongDual ℝ (E n)) (lLeft : E n × Θ → Fin 2 → S)
    (sH : ∀ i j, ContDiffOn ℝ ∞ (fun p => H p i j) (O ×ˢ Ω_ang))
    (sξ : ContDiffOn ℝ ∞ ξ (O ×ˢ Ω_ang))
    (sb : ∀ i, ContDiffOn ℝ ∞ (fun p => bRight p i) (O ×ˢ Ω_ang))
    (sl : ∀ i, ContDiffOn ℝ ∞ (fun p => lLeft p i) (O ×ˢ Ω_ang))
    (hSample : ∀ p ∈ O ×ˢ Ω_ang,
      NativePhysicalSampleAt «D».stress («D».metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p) (H p))
    (hOrdinary : ∀ p ∈ O ×ˢ Ω_ang,
      Module.finrank ℝ (mixedStressPencil «D».stress («D».row p.1) (ξ p)).ker = 2)
    (order q : ℕ)
    (hReserve : ∀ p ∈ O ×ˢ Ω_ang,
      let pair := nativePhysicalPair «D».stress («D».metric p.1) (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p)
      let Z := sqrtWeightedColumns (phaseImaginaryWeight (H p)) pair.1
      ∀ u ≤ 3 * order + n, ∀ v ≤ 3 * order + n,
        ((u : ℝ) + 1) * spectralPlus (gramCross Z) (gramDet Z) +
          ((v : ℝ) + 1) * spectralMinus (gramCross Z) (gramDet Z) ≠ 0)
    (buf weight : E n × Θ → ℝ)
    (sBuf : ContDiffOn ℝ ∞ buf (O ×ˢ Ω_ang)) (sWeight : ContDiffOn ℝ ∞ weight (O ×ˢ Ω_ang))
    (χ : E n → ℝ) (regχ : ContDiff ℝ ∞ χ) (compactχ : HasCompactSupport χ) :
    ∃ (basis : Module.Basis (Fin n) ℝ («D».row x₀).ker)
      (fs : List ((E n × Θ) → Fin n → MvPolynomial (Fin n) ℂ)),
      fs.length = order + 1 ∧
      (∀ f ∈ fs, SmoothColumnOn (O ×ˢ Ω_ang) f) ∧
      (∀ (p : E n × Θ) (hp : p ∈ O ×ˢ Ω_ang),
        let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
        let hpO : p.1 ∈ O := hp.1
        let sample := hSample p hp
        let β := nativeGraphFrame «D» (purchasedGlobalKernelGraph «D» x₀ O opO hx₀ hsub hSmall) basis p.1 hpO
        let pair := nativePhysicalPair «D».stress («D».metric p.1) e₀.toBasis
          («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p)
        let arr := physicalStressArrays «D».stress (F ∘ (e.symm : E n → M)) (materialKernelRows «D» p.1 β) (ξ p)
        let M₀ := Complex.I • arr.carrier p.1
        let L : Matrix (Fin 2) (Fin n) ℂ := fun i a =>
          (actualLeftCoordinates («D».row p.1) β (lLeft p) (fun i => (sample.2.1 i).1) i a : ℂ)
        let W := physicalCoframe (H p) sample.2.2.1 sample.2.2.2.2.1
        let Op := (arr.inCoframe W (nativeRoot (H p))).operators 1 (whitenedHessian (H p)) (W p.1)
        let vs := transportCoefficients Op M₀ L (nativeRightColumn (bRight p)) 1
          (realMatrixC (nativeRoot (H p)) * pair.1) order (canonicalCarrierRightInverse M₀ L)
        fs.map (fun f => f p) = normalizeHistory (buf p : ℂ) vs ∧
        vs.length = order + 1 ∧ GradedCoefficients vs ∧ CoefficientsVanish Op vs) ∧
      (∀ (hpos : 0 < fs.length) (p : E n × Θ), p ∈ O ×ˢ Ω_ang →
        fs.get ⟨fs.length - 1, Nat.sub_lt hpos zero_lt_one⟩ p = fun i => C (nativeRightColumn (bRight p) i)) ∧
      ∃ (T : NativeMaterialBuffer (K_room ×ˢ K_ang) (O ×ˢ Ω_ang))
        (A : GrowingPrimaryMenu (Fin (Fintype.card (NativeFrozenSlot (Fin fs.length × Fin 3) n (n * (3 * order + 1)) q))) (ℝ × (E n × Θ)) n),
        A.mark = globalNativeTaylorMark q (n * (3 * order + 1)) T
          (fun (u : Fin fs.length × Fin 3) a =>
            markedReceiverRow full «D».stress μ (F ∘ (e.symm : E n → M)) «D».frame
              (fun _ => ContinuousLinearMap.id ℝ (E k)) H ξ (fs.get u.1) (3 * order) a u.2)
          Prod.fst (fun u => positiveGrade fs u.1) buf weight ξ H ∧
        A.parameters = Icc (0 : ℝ) 1 ×ˢ (K_room ×ˢ K_ang) ∧ A.cutoff = χ ∧ A.coordinate = frozenCoordinate ∧
        A.grade = nativeSlotGrade (n := n) (n * (3 * order + 1)) q (fun u : Fin fs.length × Fin 3 => u.2.val) ∧
        A.powers = nativeSlotPowers (J := Fin fs.length × Fin 3) (n * (3 * order + 1)) q := by
  classical
  let Z₀ := E n × Θ
  let Ω_all : Set Z₀ := O ×ˢ Ω_ang
  have opAll : IsOpen Ω_all := opO.prod opAng
  let K := K_room ×ˢ K_ang
  have hKAll : K ⊆ Ω_all := prod_mono hKRoom hKAng
  let «G» := F ∘ (e.symm : E n → M)
  let idStr := fun _ : E n => ContinuousLinearMap.id ℝ (E k)
  let graph := purchasedGlobalKernelGraph «D» x₀ O opO hx₀ hsub hSmall
  have hKerDim : Module.finrank ℝ («D».row x₀).ker = n := by
    have hr := («D».row x₀).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr («D».onto x₀ (hsub hx₀)), finrank_top] at hr
    omega
  let basis : Module.Basis (Fin n) ℝ («D».row x₀).ker :=
    (Module.finBasis ℝ («D».row x₀).ker).reindex (finCongr hKerDim)
  let e₀ := EuclideanSpace.basisFun (Fin n) ℝ
  let rows := fun p : Z₀ => nativeGraphRows «D» graph basis p.1
  let car := fun p : Z₀ => physicalKernelSymbol «D».stress (rows p) (ξ p)
  let con := fun p : Z₀ => physicalConnectionMatrix «D».stress «G» (rows p)
  let dir := fun (p : Z₀) i => physicalKernelSymbol «D».stress (rows p) (InnerProductSpace.toDual ℝ (E n) (e₀ i))
  let L : Z₀ → Matrix (Fin 2) (Fin n) ℂ := fun p i a => (nativeGraphLeft «D» graph basis (lLeft p) i a : ℂ)
  let B := fun p : Z₀ => nativeRightColumn (bRight p)
  let U := fun p : Z₀ => nativeProjectedColumn (H p) p.1 (dir p) (L p) (B p)
  let R := fun p : Z₀ => canonicalCarrierRightInverse (Complex.I • car p p.1) (L p)
  let Qop := fun p : Z₀ => nativeWhitenedOperator (H p) p.1 (car p) (con p) (dir p) (buf p : ℂ)
  let fs := materialCoefficients Qop R L B 1 U (fun p => (buf p : ℂ)) order
  have hLen : fs.length = order + 1 := materialCoefficients_length ..
  have hCentO : MapsTo (Prod.fst : Z₀ → E n) Ω_all O := fun _ hp => hp.1
  have hGdom : graph.domain ⊆ «D».domain := hsub
  have hSymbol : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z₀ × E n => car p.1 p.2 a i) (Ω_all ×ˢ O) := fun a i =>
    (nativeGraphSymbol_joint «D» graph basis Ω_all Prod.fst ξ contDiffOn_fst hCentO sξ a i).mono
      (prod_mono Subset.rfl hsub)
  have hConn : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z₀ × E n => con p.1 p.2 a i) (Ω_all ×ˢ O) := fun a i =>
    (nativeGraphConnection_joint «D» graph basis Ω_all Prod.fst contDiffOn_fst hCentO «G»
      (fun y hy => (hShape.regular y hy).contDiffWithinAt) hImm a i).mono
      (prod_mono Subset.rfl hsub)
  have hDir (l : Fin n) : ∀ a i, ContDiffOn ℝ ∞ (fun p : Z₀ × E n => dir p.1 l p.2 a i) (Ω_all ×ˢ O) := fun a i =>
    (nativeGraphSymbol_joint «D» graph basis Ω_all Prod.fst (fun _ => InnerProductSpace.toDual ℝ (E n) (e₀ l))
      contDiffOn_fst hCentO contDiffOn_const a i).mono (prod_mono Subset.rfl hsub)
  have hLsmooth (i : Fin 2) (a : Fin n) : ContDiffOn ℝ ∞ (fun p => L p i a) Ω_all :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (nativeGraphLeft_smooth «D» graph basis Ω_all lLeft sl i a)
  have hBsmooth : ∀ i, ContDiffOn ℝ ∞ (fun p => B p i) Ω_all :=
    nativeRightColumn_smoothOn Ω_all bRight sb
  have hRange (p : Z₀) (hp : p ∈ Ω_all) :
      (Complex.I • car p p.1).mulVecLin.range = (L p).mulVecLin.ker := by
    have hpO : p.1 ∈ O := hp.1
    have hSamp := hSample p hp
    let β := nativeGraphFrame «D» graph basis p.1 hpO
    have hDimβ : Module.finrank ℝ («D».row p.1).ker = n := by
      have hr := («D».row p.1).toLinearMap.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr («D».onto p.1 (hsub hpO)), finrank_top] at hr
      omega
    have hRowEq : rows p = materialKernelRows «D» p.1 β :=
      nativeGraphRows_same «D» graph basis p.1 hpO
    have hLeftEq : L p = fun i a => (actualLeftCoordinates («D».row p.1) β (lLeft p)
        (fun i => (hSamp.2.1 i).1) i a : ℂ) := by
      ext i a
      exact congrArg Complex.ofReal (congrFun (congrFun
        (nativeGraphLeft_same «D» graph basis p.1 hpO (lLeft p) (fun i => (hSamp.2.1 i).1)) i) a)
    dsimp only [car]
    rw [hRowEq, hLeftEq]
    exact marked_ordinary_cokernel «D» p.1 (hsub hpO) (ξ p) (bRight p) (lLeft p) (H p)
      hSamp β hDimβ (hOrdinary p hp)
  have hGram (p : Z₀) (hp : p ∈ Ω_all) :=
    nativeGraph_projected_pair «D» graph basis hGdom p.1 hp.1
      (ξ p) (bRight p) (lLeft p) (H p) (hSample p hp)
  have hFsSmooth : ∀ f ∈ fs, SmoothColumnOn Ω_all f :=
    canonical_whitened_material_smooth_unconditional Ω_all opAll O opO order H Prod.fst car con dir L B
      (fun p => (buf p : ℂ)) sH contDiffOn_fst hCentO
      (fun p hp => (hSample p hp).2.2.1) (fun p hp => (hSample p hp).2.2.2.2.1)
      hSymbol hConn hDir hLsmooth hBsmooth
      (Complex.ofRealCLM.contDiff.comp_contDiffOn sBuf)
      hRange (fun p hp => (hGram p hp).2.1)
      (fun p hp u hu v hv => by
        have hG' := hGram p hp
        change ((u : ℝ) + 1) * spectralPlus (gramCross (U p)) (gramDet (U p)) +
          ((v : ℝ) + 1) * spectralMinus (gramCross (U p)) (gramDet (U p)) ≠ 0
        rw [hG'.2.2.1, hG'.2.2.2]
        exact hReserve p hp u hu v hv)
      order le_rfl
  have hLastEq : ∀ (hpos : 0 < fs.length) (p : Z₀), p ∈ Ω_all →
      fs.get ⟨fs.length - 1, Nat.sub_lt hpos zero_lt_one⟩ p = fun i => C (nativeRightColumn (bRight p) i) := by
    intro hpos p hp
    have hSamp := hSample p hp
    have hIdx : fs.length - 1 < (fs.map (fun f => f p)).length := by rw [List.length_map]; omega
    have hGet : fs.get ⟨fs.length - 1, Nat.sub_lt hpos zero_lt_one⟩ p = (fs.map (fun f => f p))[fs.length - 1]'hIdx := by
      simp [List.getElem_map]
    rw [hGet]
    have hSame := native_whitened_same_physical_list H Prod.fst car con dir R L B
      (fun p => (buf p : ℂ)) order p hSamp.2.2.1 hSamp.2.2.2.2.1
    let Wp := physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1
    obtain ⟨rest, hRest⟩ := whitened_seed_retained
      (stressOperators 1 (whitenedHessian (H p)) (Wp p.1)
        (sourceCoordinates Wp (car p)) (sourceCoordinates Wp (con p))
        (directionCoordinates Wp (nativeRoot (H p)) (dir p)))
      (Complex.I • car p p.1) (L p) (bRight p) (U p) order (R p)
    let v₀ : Fin n → MvPolynomial (Fin n) ℂ := fun i => C (nativeRightColumn (bRight p) i)
    have hEqList : fs.map (fun f => f p) = normalizeHistory (buf p : ℂ) (rest ++ [v₀]) := by
      rw [← hRest]; exact hSame
    have hLenR : (rest ++ [v₀]).length = fs.length := by
      have h1 : (fs.map (fun f => f p)).length = (normalizeHistory (buf p : ℂ) (rest ++ [v₀])).length :=
        congrArg List.length hEqList
      rw [List.length_map, normalizeHistory_length] at h1
      exact h1.symm
    have hLastGet : (normalizeHistory (buf p : ℂ) (rest ++ [v₀])).get
        ⟨rest.length, by rw [normalizeHistory_length]; simp⟩ = v₀ := by
      have h1 := normalizeHistory_get (buf p : ℂ) (rest ++ [v₀]) ⟨rest.length, by simp⟩
      have hlen : (rest ++ [v₀]).length = rest.length + 1 := by simp
      have hpg : positiveGrade (rest ++ [v₀]) ⟨rest.length, by simp⟩ = 0 := by
        dsimp only [positiveGrade]; omega
      have hval : (rest ++ [v₀]).get ⟨rest.length, by simp⟩ = v₀ := by simp
      simpa only [hpg, pow_zero, one_smul, hval] using h1
    have hIdxEq : fs.length - 1 = rest.length := by
      have hlen : (rest ++ [v₀]).length = rest.length + 1 := by simp
      omega
    have hElemEq : (fs.map (fun f => f p))[fs.length - 1]'hIdx =
        (normalizeHistory (buf p : ℂ) (rest ++ [v₀]))[rest.length]'(by rw [normalizeHistory_length]; simp) := by
      simp only [hEqList, hIdxEq]
    exact hElemEq.trans hLastGet
  let J₀ := Fin fs.length × Fin 3
  let cap := n * (3 * order + 1)
  let row := fun (u : J₀) a =>
    markedReceiverRow full «D».stress μ «G» «D».frame idStr H ξ (fs.get u.1) (3 * order) a u.2
  let grade := fun u : J₀ => positiveGrade fs u.1
  let shift := fun u : J₀ => u.2.val
  have hShapeO : PhysicalShapeRowSource μ α «G» «D».frame idStr O :=
    ⟨hShape.positive, fun y hy => hShape.regular y (hsub hy), fun y hy z => hShape.floor y (hsub hy) z⟩
  have hRowSmooth : ∀ u a, SmoothCoefficientsOn (Ω_all ×ˢ O) (row u a) := fun u a =>
    markedReceiverRow_regular full «D».stress μ α «G» «D».frame idStr H ξ (fs.get u.1) (3 * order)
      Ω_all O opO hShapeO (fun y hy => hImm y (hsub hy)) («D».frameSmooth.mono hsub) contDiffOn_const
      (fun x hx v => «D».normal x (hsub hx) v)
      sH (fun p hp => (hSample p hp).2.2.1) (fun p hp => (hSample p hp).2.2.2.2.1)
      sξ (hFsSmooth _ (fs.get_mem u.1)) a u.2
  obtain ⟨T, A, hMark, hParams, hCut, hCoord, hGrade, hPow⟩ :=
    exists_globalNativeTaylorMenu q cap K Ω_all O (ckRoom.prod ckAng) hKAll opAll opO
      row hRowSmooth Prod.fst contDiffOn_fst hCentO grade shift buf weight ξ H
      sBuf sWeight sξ sH
      (fun p hp => (hSample p (hKAll hp)).2.2.1)
      (fun p hp => (hSample p (hKAll hp)).2.2.2.2.1)
      χ regχ compactχ
  refine ⟨basis, fs, hLen, hFsSmooth, ?_, hLastEq, T, A,
    hMark, hParams, hCut, hCoord, hGrade, hPow⟩
  intro p hp
  have hpO : p.1 ∈ O := hp.1
  have hSamp := hSample p hp
  let β := nativeGraphFrame «D» graph basis p.1 hpO
  have hDimβ : Module.finrank ℝ («D».row p.1).ker = n := by
    have hr := («D».row p.1).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr («D».onto p.1 (hsub hpO)), finrank_top] at hr
    omega
  have hRowEq : rows p = materialKernelRows «D» p.1 β :=
    nativeGraphRows_same «D» graph basis p.1 hpO
  have hLeftEq : L p = fun i a => (actualLeftCoordinates («D».row p.1) β (lLeft p)
      (fun i => (hSamp.2.1 i).1) i a : ℂ) := by
    ext i a
    exact congrArg Complex.ofReal (congrFun (congrFun
      (nativeGraphLeft_same «D» graph basis p.1 hpO (lLeft p) (fun i => (hSamp.2.1 i).1)) i) a)
  have hSame := native_whitened_same_physical_list H Prod.fst car con dir R L B
    (fun p => (buf p : ℂ)) order p hSamp.2.2.1 hSamp.2.2.2.2.1
  have hG' := hGram p hp
  have hCanc := canonical_transport_cancellations «D» order p.1 (hsub hpO) (ξ p) (bRight p) (lLeft p)
    (H p) hSamp β hDimβ (hOrdinary p hp) (hReserve p hp)
  have hUEq : U p = realMatrixC (nativeRoot (H p)) *
      (nativePhysicalPair «D».stress («D».metric p.1) e₀.toBasis
        («D».row p.1) (fderiv ℝ «D».row p.1) (ξ p) (bRight p) (lLeft p)).1 := hG'.1
  refine ⟨?_, hCanc.1, hCanc.2.1, hCanc.2.2⟩
  have hSame' : fs.map (fun f => f p) = normalizeHistory (buf p : ℂ)
      (transportCoefficients
        (stressOperators 1 (whitenedHessian (H p)) ((physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1) p.1)
          (sourceCoordinates (physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1) (car p))
          (sourceCoordinates (physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1) (con p))
          (directionCoordinates (physicalCoframe (H p) hSamp.2.2.1 hSamp.2.2.2.2.1) (nativeRoot (H p)) (dir p)))
        (Complex.I • car p p.1) (L p) (B p) 1 (U p) order (R p)) := hSame
  dsimp only [car, con, dir, R, B] at hSame'
  rw [hUEq, hRowEq, hLeftEq] at hSame'
  simpa only [PrimaryStressArrays.inCoframe, PrimaryStressArrays.operators,
    physicalStressArrays] using hSame'

#print axioms canonical_whitened_material_smooth_unconditional
#print axioms exists_global_room_transport_menu_unconditional

end CriticalEmbedding.Feedback.Neon2LocalTransportMenu
