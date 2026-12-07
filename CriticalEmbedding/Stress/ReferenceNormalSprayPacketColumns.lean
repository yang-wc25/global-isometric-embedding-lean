import CriticalEmbedding.Installation.TerminalMetricBudget
import CriticalEmbedding.Stress.ReferenceNormalSprayFourierEnergy

open Manifold GlobalEmbedding.Paper
open CriticalEmbedding.Installation CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Installation.TerminalMetricBudget
open scoped BigOperators

namespace CriticalEmbedding.Stress

noncomputable section

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Raw" n:arg => (Eu 4 →L[ℝ] Eu n)

private theorem harmonicOrder_real_ne_zero (k : Fin 2) :
    (TerminalFourierData.harmonicOrder k : ℝ) ≠ 0 := by
  fin_cases k <;> norm_num [TerminalFourierData.harmonicOrder]

/-- Use the very same two velocity atoms when reading a registered acceleration mode.
Set θ to the native phase used in RegisteredPacketRows.registeredPacketMode. -/
theorem mainPacket_mode_of_velocity_atoms {Reg Lab : Type*} [Fintype Lab] {n d N : ℕ}
    (p : MainPacket Reg Lab n d N) (l : Lab) (k : Fin 2) (x : Eu n) (θ : ℝ) :
    let a : ℝ := TerminalFourierData.harmonicOrder k
    p.mask l x • (Real.cos (a * θ) • p.transport l x ((p.accel l x).1 k) +
      Real.sin (a * θ) • p.transport l x ((p.accel l x).2 k)) =
      (a * Real.cos (a * θ)) • p.atomSin (l,k) x -
        (a * Real.sin (a * θ)) • p.atomCos (l,k) x := by
  intro a
  have ha : a ≠ 0 := harmonicOrder_real_ne_zero k
  let m := p.mask l x
  have hc (u : ℝ) : (a*u) * (m*a⁻¹) = m*u := by field_simp [ha]
  have hs (u : ℝ) : (a*u) * (m*(-a⁻¹)) = -(m*u) := by field_simp [ha]
  change m • (_ + _) = (a * Real.cos (a * θ)) •
      (m • p.transport l x (a⁻¹ • (p.accel l x).1 k)) -
      (a * Real.sin (a * θ)) • (m • p.transport l x ((-a⁻¹) • (p.accel l x).2 k))
  simp only [map_smul, smul_add, smul_smul, hc, hs]
  rw [neg_smul, sub_neg_eq_add]

/-- The physical phase, transported acceleration slots and velocity atoms of
each weak label use the same normal spray and the specified normality witness.
The velocity atoms contain one mask and have the common normalization √2. -/
theorem referenceNormalSprayGlobalFamily_weak_velocity_atoms
    {E H M Pulse Reg Res Ord Ax Mode Site : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [Fintype Reg] {n N d : ℕ}
    (fRef : M → Eu N) (point : Eu n → M) (pulse : Eu n → Pulse)
    (T : TerminalFourierData Reg Res Mode (Eu n)
      (fun x ↦ normalSpace (I := I) fRef (point x)))
    (data : FourPartData Ord Res Ax Mode Site (Eu n))
    (Q : (x : Eu n) → normalSpace (I := I) fRef (point x) →ₗᵢ[ℝ] Eu d)
    (axis : Ax → Eu n → Eu d)
    (R χ : Res → M × Pulse → ℝ) (A : Res → M × Pulse → Raw N) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) fRef (Prod.fst : M × Pulse → M) R χ A
    ∀ (hΩ : ∀ ρ z i u, Ω ρ z i u ∈ normalSpace (I := I) fRef z.1) (ρ : Res → Raw N),
        let B := fun (j : Res) (x : Eu n) ↦ (Ω ρ (point x, pulse x) j).codRestrict
          (normalSpace (I := I) fRef (point x)) (hΩ ρ (point x, pulse x) j)
        let C := fun (j : Res) (x : Eu n) (k : Fin 2) ↦
          (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
            B j x (EuclideanSpace.single (![0, 2] k) 1)
        let S := fun (j : Res) (x : Eu n) (k : Fin 2) ↦
          (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
            B j x (EuclideanSpace.single (![1, 3] k) 1)
        let p := InstalledPacket.packet { T with cosAccel := C, sinAccel := S } data Q axis
        ∀ j : ↥data.residual, p.phase (.inl j) = T.read (T.residualRow j) ∧
          ∀ (k : Fin 2) (x : Eu n),
            p.transport (.inl j) x ((p.accel (.inl j) x).1 k) =
              (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
                Q x (B j x (EuclideanSpace.single (![0, 2] k) 1)) ∧
            p.transport (.inl j) x ((p.accel (.inl j) x).2 k) =
              (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
                Q x (B j x (EuclideanSpace.single (![1, 3] k) 1)) ∧
            p.atomCos (.inl j, k) x = (-(data.residualMask j x * Real.sqrt 2)) •
              Q x (B j x (EuclideanSpace.single (![1, 3] k) 1)) ∧
            p.atomSin (.inl j, k) x = (data.residualMask j x * Real.sqrt 2) •
              Q x (B j x (EuclideanSpace.single (![0, 2] k) 1)) := by
  classical
  intro Ω hΩ ρ B C S p j
  constructor
  · funext x
    change T.read (T.residualRow j) x / (1 : ℝ) = _
    exact div_one _
  intro k x
  let a : ℝ := TerminalFourierData.harmonicOrder k
  let m := data.residualMask j x
  have ha : a ≠ 0 := harmonicOrder_real_ne_zero k
  have fixes (u : normalSpace (I := I) fRef (point x)) :
      p.transport (.inl j) x (Q x u) = Q x u := by
    have h := congrArg (fun L : normalSpace (I := I) fRef (point x) →L[ℝ]
      normalSpace (I := I) fRef (point x) ↦ L u) (Q x).adjoint_comp_self
    change (Q x).toContinuousLinearMap.adjoint (Q x u) = u at h
    change Q x ((Q x).toContinuousLinearMap.adjoint (Q x u)) = Q x u
    exact congrArg (Q x) h
  have hc : m * ((-a⁻¹) * (Real.sqrt 2 * a)) = -(m * Real.sqrt 2) := by
    field_simp [ha]
  have hs : m * (a⁻¹ * (Real.sqrt 2 * a)) = m * Real.sqrt 2 := by
    field_simp [ha]
  have cosine : p.transport (.inl j) x ((p.accel (.inl j) x).1 k) =
      (Real.sqrt 2 * a) • Q x (B j x (EuclideanSpace.single (![0, 2] k) 1)) := by
    calc
      _ = Q x (C j x k) := fixes (C j x k)
      _ = _ := map_smul (Q x) _ _
  have sine : p.transport (.inl j) x ((p.accel (.inl j) x).2 k) =
      (Real.sqrt 2 * a) • Q x (B j x (EuclideanSpace.single (![1, 3] k) 1)) := by
    calc
      _ = Q x (S j x k) := fixes (S j x k)
      _ = _ := map_smul (Q x) _ _
  refine ⟨cosine, sine, ?_, ?_⟩
  · change m • p.transport (.inl j) x ((-a⁻¹) • (p.accel (.inl j) x).2 k) = _
    rw [map_smul, sine]
    simp only [smul_smul, hc]
    rfl
  · change m • p.transport (.inl j) x (a⁻¹ • (p.accel (.inl j) x).1 k) = _
    rw [map_smul, cosine]
    simp only [smul_smul, hs]
    rfl


/-- The phase and the two transported harmonics of every installed master entry.
The transport is the actual rank-one map determined by its axis. Its action on that
axis contributes the squared norm. The mask enters only in the velocity atoms. -/
theorem installedPacket_master_phase_and_columns
    {Ord Res Ax Mode Site Reg : Type*} [Fintype Reg] {n N : ℕ}
    {W : Eu n → Type*} [∀ x, NormedAddCommGroup (W x)]
    [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
    (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (Q : (x : Eu n) → W x →ₗᵢ[ℝ] Eu N) (axis : Ax → Eu n → Eu N) :
    let p := InstalledPacket.packet T data Q axis
    ∀ m : InstalledPacket.MasterEntry data,
      p.phase (.inr m) = T.read (T.masterRow (m.2.2.1, m.2.2.2)) ∧
      ∀ (x : Eu n) (k : Fin 2),
        let U := axis m.1 x
        let a := -(data.masterAmplitude * data.code m.1 m.2.2.1) * ‖U‖ ^ 2
        p.transport (.inr m) x ((p.accel (.inr m) x).1 k) = (if k = 0 then a • U else 0) ∧
        p.transport (.inr m) x ((p.accel (.inr m) x).2 k) = 0 ∧
        p.atomCos (.inr m, k) x = 0 ∧
        p.atomSin (.inr m, k) x = (if k = 0 then data.cutoff m.2.1 x • (a • U) else 0) := by
  intro p m
  constructor
  · funext x
    change T.read (T.masterRow (m.2.2.1.1, m.2.2.2)) x / (1 : ℝ) = _
    exact div_one _
  · intro x k U a
    let P := p.transport (.inr m) x
    have hU : P U = ‖U‖ ^ 2 • U := by
      change inner ℝ U U • U = _
      rw [real_inner_self_eq_norm_sq]
    have hc : (p.accel (.inr m) x).1 k =
        (if k = 0 then -(data.masterAmplitude * data.code m.1 m.2.2.1) • U else 0) := rfl
    have hs : (p.accel (.inr m) x).2 k = 0 := rfl
    have hC : P ((p.accel (.inr m) x).1 k) = (if k = 0 then a • U else 0) := by
      rw [hc]
      by_cases hk : k = 0
      · simp only [ite_eq_left hk, map_smul, hU, smul_smul, a]
      · simp only [ite_eq_right hk, map_zero]
    refine ⟨hC, ?_, ?_, ?_⟩
    · rw [hs, map_zero]
    · change data.cutoff m.2.1 x •
        P (-(TerminalFourierData.harmonicOrder k : ℝ)⁻¹ • (p.accel (.inr m) x).2 k) = 0
      rw [hs, smul_zero, map_zero, smul_zero]
    · change data.cutoff m.2.1 x •
        P ((TerminalFourierData.harmonicOrder k : ℝ)⁻¹ • (p.accel (.inr m) x).1 k) = _
      rw [map_smul, hC]
      by_cases hk : k = 0
      · subst k
        norm_num [TerminalFourierData.harmonicOrder]
      · simp only [ite_eq_right hk, smul_zero]



private theorem masked_basis_column_native_hasFDerivAt {X V U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (m : X → ℝ) (B : X → U →L[ℝ] V) (e : U) (a s : ℝ) (c y : X)
    (hm : DifferentiableAt ℝ m (c + s • y)) (hB : DifferentiableAt ℝ B (c + s • y)) :
    let pt := fun z : X ↦ c + s • z
    let x := pt y
    HasFDerivAt (fun z ↦ a • (m (pt z) • B (pt z) e))
      ((a * s) • ((fderiv ℝ m x).smulRight (B x e) + m x • (fderiv ℝ B x).flip e)) y := by
  intro pt x
  have hp : HasFDerivAt pt (s • ContinuousLinearMap.id ℝ X) y :=
    (hasFDerivAt_const_add_iff c).2 (s • ContinuousLinearMap.id ℝ X).hasFDerivAt
  have he : HasFDerivAt (fun z ↦ B z e) ((fderiv ℝ B x).flip e) x := by
    simpa using hB.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) e x)
  let L := m x • (fderiv ℝ B x).flip e + (fderiv ℝ m x).smulRight (B x e)
  have hL : HasFDerivAt (fun z ↦ m z • B z e) L x := hm.hasFDerivAt.smul he
  have hscale : a • (L.comp (s • ContinuousLinearMap.id ℝ X)) =
      (a * s) • ((fderiv ℝ m x).smulRight (B x e) + m x • (fderiv ℝ B x).flip e) := by
    apply ContinuousLinearMap.ext
    intro h
    change a • L (s • h) = (a * s) •
      (((fderiv ℝ m x).smulRight (B x e) + m x • (fderiv ℝ B x).flip e) h)
    rw [map_smul, smul_smul]
    rw [show L = (fderiv ℝ m x).smulRight (B x e) + m x • (fderiv ℝ B x).flip e from add_comm _ _]
  rw [← hscale]
  exact (hL.comp y hp).const_smul a

/-- Native material derivatives of the two weak velocity atoms in the actual packet.
Both differentiate the same transported column and the same physical mask at the
recentered point. Their bases and signs are those of the periodic primitive. -/
theorem referenceNormalSprayGlobalFamily_weak_velocity_atoms_native_fderiv
    {E H M Pulse Reg Res Ord Ax Mode Site : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [Fintype Reg] {n N d : ℕ}
    (fRef : M → Eu N) (point : Eu n → M) (pulse : Eu n → Pulse)
    (T : TerminalFourierData Reg Res Mode (Eu n)
      (fun x ↦ normalSpace (I := I) fRef (point x)))
    (data : FourPartData Ord Res Ax Mode Site (Eu n))
    (Q : (x : Eu n) → normalSpace (I := I) fRef (point x) →ₗᵢ[ℝ] Eu d)
    (axis : Ax → Eu n → Eu d)
    (R χ : Res → M × Pulse → ℝ) (A : Res → M × Pulse → Raw N) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) fRef (Prod.fst : M × Pulse → M) R χ A
    ∀ (hΩ : ∀ ρ z i u, Ω ρ z i u ∈ normalSpace (I := I) fRef z.1) (ρ : Res → Raw N),
      let B := fun (j : Res) (x : Eu n) ↦ (Ω ρ (point x, pulse x) j).codRestrict
        (normalSpace (I := I) fRef (point x)) (hΩ ρ (point x, pulse x) j)
      let C := fun (j : Res) (x : Eu n) (k : Fin 2) ↦
        (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
          B j x (EuclideanSpace.single (![0, 2] k) 1)
      let S := fun (j : Res) (x : Eu n) (k : Fin 2) ↦
        (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
          B j x (EuclideanSpace.single (![1, 3] k) 1)
      let p := InstalledPacket.packet { T with cosAccel := C, sinAccel := S } data Q axis
      ∀ (j : ↥data.residual) (k : Fin 2) (c : Eu n) (s : Scale) (y : Eu n),
        let pt := fun z : Eu n ↦ c + (s : ℝ) • z
        let x := pt y
        let BQ := fun z : Eu n ↦ (Q z).toContinuousLinearMap.comp (B j z)
        let m := data.residualMask j
        let jet := fun e : Eu 4 ↦
          (fderiv ℝ m x).smulRight (BQ x e) + m x • (fderiv ℝ BQ x).flip e
        DifferentiableAt ℝ m x → DifferentiableAt ℝ BQ x →
          HasFDerivAt (fun z ↦ p.atomCos (.inl j, k) (pt z))
            (((-Real.sqrt 2) * (s : ℝ)) • jet (EuclideanSpace.single (![1, 3] k) 1)) y ∧
          HasFDerivAt (fun z ↦ p.atomSin (.inl j, k) (pt z))
            ((Real.sqrt 2 * (s : ℝ)) • jet (EuclideanSpace.single (![0, 2] k) 1)) y := by
  intro Ω hΩ ρ B C S p j k c s y pt x BQ m jet hm hBQ
  have atoms := (referenceNormalSprayGlobalFamily_weak_velocity_atoms (I := I)
    fRef point pulse T data Q axis R χ A hΩ ρ j).2 k
  let odd : Eu 4 := EuclideanSpace.single (![1, 3] k) 1
  let even : Eu 4 := EuclideanSpace.single (![0, 2] k) 1
  have hc : (fun z ↦ p.atomCos (.inl j,k) (pt z)) =
      (fun z ↦ (-Real.sqrt 2) • (m (pt z) • BQ (pt z) odd)) := by
    funext z
    refine (atoms (pt z)).2.2.1.trans ?_
    rw [smul_smul]
    exact congrArg (fun a : ℝ ↦ a • BQ (pt z) odd) (by ring)
  have hs : (fun z ↦ p.atomSin (.inl j,k) (pt z)) =
      (fun z ↦ Real.sqrt 2 • (m (pt z) • BQ (pt z) even)) := by
    funext z
    refine (atoms (pt z)).2.2.2.trans ?_
    rw [smul_smul]
    exact congrArg (fun a : ℝ ↦ a • BQ (pt z) even) (mul_comm _ _)
  rw [hc, hs]
  exact ⟨masked_basis_column_native_hasFDerivAt m BQ odd (-Real.sqrt 2) s c y hm hBQ,
    masked_basis_column_native_hasFDerivAt m BQ even (Real.sqrt 2) s c y hm hBQ⟩


/-- Native material derivatives of the two actual velocity atoms of a master entry.
The squared norm in the rank-one axis transport is differentiated along with the
axis and the cutoff. This formula also applies at zero and nonunit axes. -/
theorem installedPacket_master_velocity_atoms_native_hasFDerivAt
    {Ord Res Ax Mode Site Reg : Type*} [Fintype Reg] {n N : ℕ}
    {W : Eu n → Type*} [∀ x, NormedAddCommGroup (W x)]
    [∀ x, InnerProductSpace ℝ (W x)] [∀ x, CompleteSpace (W x)]
    (T : TerminalFourierData Reg Res Mode (Eu n) W)
    (data : SlowDebit.FourPartData Ord Res Ax Mode Site (Eu n))
    (Q : (x : Eu n) → W x →ₗᵢ[ℝ] Eu N) (axis : Ax → Eu n → Eu N)
    (m : InstalledPacket.MasterEntry data) (k : Fin 2) (c : Eu n) (s : Scale) (y : Eu n)
    (hw : DifferentiableAt ℝ (data.cutoff m.2.1) (c + (s : ℝ) • y))
    (hu : DifferentiableAt ℝ (axis m.1) (c + (s : ℝ) • y)) :
    let p := InstalledPacket.packet T data Q axis
    let pt := fun z : Eu n ↦ c + (s : ℝ) • z
    let x := pt y
    let U := axis m.1
    let w := data.cutoff m.2.1
    let a := -(data.masterAmplitude * data.code m.1 m.2.2.1)
    let dU := fderiv ℝ U x
    let dw := fderiv ℝ w x
    let dNorm := (2 : ℝ) • (innerSL ℝ (U x)).comp dU
    let L := w x • (‖U x‖ ^ 2 • dU + dNorm.smulRight (U x)) +
      dw.smulRight (‖U x‖ ^ 2 • U x)
    let co := fun z : Eu n ↦ p.atomCos (.inr m, k) (pt z)
    let si := fun z : Eu n ↦ p.atomSin (.inr m, k) (pt z)
    HasFDerivAt co (0 : Eu n →L[ℝ] Eu N) y ∧
      HasFDerivAt si (if k = 0 then (a * (s : ℝ)) • L else 0) y ∧
      ∀ h : Eu n, fderiv ℝ si y h = if k = 0 then
        (a * (s : ℝ)) • ((dw h * ‖U x‖ ^ 2) • U x +
          w x • ((2 * inner ℝ (U x) (dU h)) • U x + ‖U x‖ ^ 2 • dU h))
        else 0 := by
  intro p pt x U w a dU dw dNorm L co si
  have cols := (installedPacket_master_phase_and_columns T data Q axis m).2
  have hz : co = fun _ : Eu n ↦ (0 : Eu N) := funext fun z ↦ (cols (pt z) k).2.2.1
  constructor
  · rw [hz]
    exact hasFDerivAt_const _ _
  let scale := (s : ℝ) • ContinuousLinearMap.id ℝ (Eu n)
  have hp : HasFDerivAt pt scale y := (hasFDerivAt_const_add_iff c).2 scale.hasFDerivAt
  have hd : HasFDerivAt si (if k = 0 then (a * (s : ℝ)) • L else 0) y := by
    by_cases hk : k = 0
    · let field := fun z : Eu n ↦ a • (w z • (‖U z‖ ^ 2 • U z))
      have hu' : HasFDerivAt U dU x := hu.hasFDerivAt
      have hw' : HasFDerivAt w dw x := hw.hasFDerivAt
      have hn : HasFDerivAt (fun z ↦ ‖U z‖ ^ 2) dNorm x := by
        simpa only [dNorm, ContinuousLinearMap.smul_comp, two_smul ℝ, two_nsmul] using
          hu'.norm_sq
      have hv : HasFDerivAt (fun z ↦ ‖U z‖ ^ 2 • U z)
          (‖U x‖ ^ 2 • dU + dNorm.smulRight (U x)) x := hn.smul hu'
      have hfield : HasFDerivAt field (a • L) x := (hw'.smul hv).const_smul a
      have hs : si = field ∘ pt := by
        funext z
        change p.atomSin (.inr m, k) (pt z) = field (pt z)
        rw [(cols (pt z) k).2.2.2, ite_eq_left hk]
        simp only [field, w, U, a, smul_smul]
        module
      have hscale : (a • L).comp scale = (a * (s : ℝ)) • L := by
        apply ContinuousLinearMap.ext
        intro h
        change a • L ((s : ℝ) • h) = (a * (s : ℝ)) • L h
        rw [map_smul, smul_smul]
      rw [ite_eq_left hk, hs, ← hscale]
      exact hfield.comp y hp
    · have hs : si = fun _ : Eu n ↦ (0 : Eu N) := by
        funext z
        exact ((cols (pt z) k).2.2.2).trans (ite_eq_right hk)
      rw [ite_eq_right hk, hs]
      exact hasFDerivAt_const _ _
  refine ⟨hd, fun h ↦ ?_⟩
  rw [hd.fderiv]
  by_cases hk : k = 0
  · simp only [ite_eq_left hk]
    change (a * (s : ℝ)) • (w x • (‖U x‖ ^ 2 • dU h +
      (2 * inner ℝ (U x) (dU h)) • U x) + dw h • (‖U x‖ ^ 2 • U x)) = _
    simp only [smul_add, smul_smul]
    module
  · simp only [ite_eq_right hk, zero_apply]



/-- The spatial derivative of a single registered acceleration mode reads both
actual velocity atoms and the derivative of their common material phase. -/
theorem mainPacket_mode_native_fderiv_of_velocity_atoms
    {Reg Lab : Type*} [Fintype Lab] {n d N : ℕ}
    (p : MainPacket Reg Lab n d N) (l : Lab) (k : Fin 2) (c : Eu n) (s : Scale) (y : Eu n) :
    let pt := fun z : Eu n ↦ c + (s : ℝ) • z
    let θ := nativePhase (p.phase l) c s
    let r := (TerminalFourierData.harmonicOrder k : ℝ)
    let C := fun z ↦ p.atomCos (l, k) (pt z)
    let S := fun z ↦ p.atomSin (l, k) (pt z)
    let mode := fun z ↦ p.mask l (pt z) •
      (Real.cos (r * θ z) • p.transport l (pt z) ((p.accel l (pt z)).1 k) +
       Real.sin (r * θ z) • p.transport l (pt z) ((p.accel l (pt z)).2 k))
    DifferentiableAt ℝ (p.phase l) (pt y) → DifferentiableAt ℝ C y →
      DifferentiableAt ℝ S y →
      DifferentiableAt ℝ mode y ∧ ∀ h : Eu n, fderiv ℝ mode y h =
        (r * Real.cos (r * θ y)) • fderiv ℝ S y h -
        (r * Real.sin (r * θ y)) • fderiv ℝ C y h -
        (r ^ 2 * fderiv ℝ (p.phase l) (pt y) h) •
          (Real.sin (r * θ y) • S y + Real.cos (r * θ y) • C y) := by
  intro pt θ r C S mode hφ hC hS
  let dφ := fderiv ℝ (p.phase l) (pt y)
  have hpt : HasFDerivAt pt ((s : ℝ) • ContinuousLinearMap.id ℝ (Eu n)) y :=
    (hasFDerivAt_const_add_iff c).2 ((s : ℝ) • ContinuousLinearMap.id ℝ (Eu n)).hasFDerivAt
  have hθ : HasFDerivAt θ dφ y := by
    have hθdiff : DifferentiableAt ℝ θ y :=
      ((hφ.hasFDerivAt.comp y hpt).const_smul ((s : ℝ)⁻¹)).differentiableAt
    have hd : fderiv ℝ θ y = dφ := fderiv_nativePhase (p.phase l) c s y hφ
    rw [← hd]
    exact hθdiff.hasFDerivAt
  let ψ := fun z ↦ r * θ z
  have hψ : HasFDerivAt ψ (r • dφ) y := hθ.const_smul r
  have hc := ((Real.hasDerivAt_cos (ψ y)).hasFDerivAt.comp y hψ).const_smul r
  have hs := ((Real.hasDerivAt_sin (ψ y)).hasFDerivAt.comp y hψ).const_smul r
  have hm : mode = fun z ↦
      (r * Real.cos (ψ z)) • S z - (r * Real.sin (ψ z)) • C z :=
    funext fun z ↦ mainPacket_mode_of_velocity_atoms p l k (pt z) (θ z)
  rw [hm]
  have hnet := (hc.smul hS.hasFDerivAt).sub (hs.smul hC.hasFDerivAt)
  refine ⟨hnet.differentiableAt, fun h ↦ ?_⟩
  have hjet := DFunLike.congr_fun hnet.fderiv h
  change fderiv ℝ (fun z ↦ (r * Real.cos (ψ z)) • S z - (r * Real.sin (ψ z)) • C z) y h =
    ((r * Real.cos (ψ y)) • fderiv ℝ S y h +
      (r * ((r * dφ h) * -Real.sin (ψ y))) • S y) -
    ((r * Real.sin (ψ y)) • fderiv ℝ C y h +
      (r * ((r * dφ h) * Real.cos (ψ y))) • C y) at hjet
  rw [hjet]
  simp only [ψ, dφ, smul_add, smul_smul]
  module

end
end CriticalEmbedding.Stress
