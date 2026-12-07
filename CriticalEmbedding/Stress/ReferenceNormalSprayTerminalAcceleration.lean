import CriticalEmbedding.Stress.ReferenceNormalSprayFourierEnergy
import CriticalEmbedding.Installation.TerminalShapeBudget
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

open Manifold GlobalEmbedding.Paper
open CriticalEmbedding.Installation CriticalEmbedding.Installation.SlowDebit
open CriticalEmbedding.Installation.TerminalMetricBudget
open CriticalEmbedding.Coefficients.Continuation
open scoped BigOperators

namespace CriticalEmbedding.Stress

noncomputable section

local notation "Eu" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Raw" n:arg => (Eu 4 →L[ℝ] Eu n)

/-- The installed acceleration of the chosen normal spray, as a function of the
terminal chart point and both material vectors. Each residual label reads the
same raw parameter at the same material point and pulse. The master terms
retain the three original integer rows, their signs, and their ambient axes.
All angles come from the same physical torus point. The final equality
differentiates the whole expression in the chart point and both material vectors. -/
theorem referenceNormalSprayGlobalFamily_installedAcceleration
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
    (R χ : Res → M × Pulse → ℝ) (A : Res → M × Pulse → Raw N)
    (hn : ∀ z i u, A i z u ∈ normalSpace (I := I) fRef z.1) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) fRef (Prod.fst : M × Pulse → M) R χ A
    ∃ hΩ : ∀ ρ z i u, Ω ρ z i u ∈ normalSpace (I := I) fRef z.1,
      ∀ (ρ : Res → Raw N) (c : Eu n) (s : Scale),
        let B := fun (j : Res) (x : Eu n) ↦ (Ω ρ (point x, pulse x) j).codRestrict
          (normalSpace (I := I) fRef (point x)) (hΩ ρ (point x, pulse x) j)
        let C := fun (j : Res) (x : Eu n) (k : Fin 2) ↦
          (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
            B j x (EuclideanSpace.single (![0, 2] k) 1)
        let S := fun (j : Res) (x : Eu n) (k : Fin 2) ↦
          (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
            B j x (EuclideanSpace.single (![1, 3] k) 1)
        let Tact := { T with cosAccel := C, sinAccel := S }
        let model := fun (y v w : Eu n) ↦
          let x := c + (s : ℝ) • y
          let θ := physicalTorusPhase T.slow (s : ℝ) x
          (∑ j : ↥data.residual,
            let row := T.residualRow j
            let ξ := fderiv ℝ (T.read row) x
            (ξ v * ξ w * data.residualMask j x) • Q x
              (B j x (fourHarmonicAccelerationColumn (markedIntegerAngle row θ)))) +
          ∑ m : InstalledPacket.MasterEntry data,
            let row := T.masterRow (m.2.2.1, m.2.2.2)
            let ξ := fderiv ℝ (T.read row) x
            (ξ v * ξ w * data.cutoff m.2.1 x * (markedIntegerAngle row θ).cos *
              (-(data.masterAmplitude * data.code m.1 m.2.2.1))) • axis m.1 x
        let F := TerminalShapeBudget.installedAcceleration Tact data Q axis c s
        F = model ∧
          fderiv ℝ (fun z : Eu n × Eu n × Eu n ↦ F z.1 z.2.1 z.2.2) =
            fderiv ℝ (fun z : Eu n × Eu n × Eu n ↦ model z.1 z.2.1 z.2.2) := by
  classical
  intro Ω
  obtain ⟨hΩ, hdecode⟩ :=
    referenceNormalSprayGlobalFamily_decoded_acceleration_readings.{_, _, _, _, _, 0} (I := I)
      fRef (Prod.fst : M × Pulse → M) R χ A hn
  refine ⟨hΩ, ?_⟩
  intro ρ c s B C S Tact model F
  have hphase (row : Reg → ℤ) (x : Eu n) :
      markedIntegerAngle row (physicalTorusPhase T.slow (s : ℝ) x) =
        ((T.read row x / (s : ℝ) : ℝ) : Real.Angle) :=
    physicalIntegerCharacter row T.slow (s : ℝ) x
  have hF : F = model := by
    funext y v w
    let x := c + (s : ℝ) • y
    simp only [F, TerminalShapeBudget.installedAcceleration, model, hphase, Real.Angle.cos_coe]
    refine congrArg₂ (fun l r : Eu d ↦ l + r) ?_ rfl
    apply Finset.sum_congr rfl
    intro j _
    let φ := T.read (T.residualRow j)
    let ξ := fderiv ℝ φ x
    exact congrArg
      (fun v' : normalSpace (I := I) fRef (point x) ↦
        (ξ v * ξ w * data.residualMask j x) • Q x v')
      ((hdecode ρ (point x, pulse x) j).1 (φ x / (s : ℝ)))
  exact ⟨hF, congrArg
    (fun g : Eu n → Eu n → Eu n → Eu d ↦
      fderiv ℝ (fun z : Eu n × Eu n × Eu n ↦ g z.1 z.2.1 z.2.2)) hF⟩


/-- The angular phase, native reader, material weight and material axis
derivatives of one installed master cosine term in native coordinates. -/
theorem masterCosine_weighted_reader_native_fderiv
    {X V F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (a : X → V) (φ weight : X → ℝ) (L : X → V →L[ℝ] F)
    (c : X) (s : ℝ) (hs : 0 < s) (y : X)
    (ha : DifferentiableAt ℝ a (c + s • y)) (hφ : DifferentiableAt ℝ φ (c + s • y))
    (hw : DifferentiableAt ℝ weight (c + s • y)) (hL : DifferentiableAt ℝ L y) :
    let p := fun z : X ↦ c + s • z
    let x := p y
    let θ := φ x / s
    let term := fun z : X ↦ (weight (p z) * Real.cos (φ (p z) / s)) • L z (a (p z))
    DifferentiableAt ℝ term y ∧ ∀ h : X, fderiv ℝ term y h =
      (-(weight x * fderiv ℝ φ x h) * Real.sin θ) • L y (a x) +
      (weight x * Real.cos θ) • (fderiv ℝ L y h) (a x) +
      s • ((fderiv ℝ weight x h * Real.cos θ) • L y (a x) +
        (weight x * Real.cos θ) • L y (fderiv ℝ a x h)) := by
  intro p x θ term
  let scale := s • ContinuousLinearMap.id ℝ X
  let dφ := fderiv ℝ φ x
  have hp : HasFDerivAt p scale y := (hasFDerivAt_const_add_iff c).2 scale.hasFDerivAt
  have hφp : HasFDerivAt (fun z ↦ φ (p z)) (dφ.comp scale) y := hφ.hasFDerivAt.comp y hp
  have hcancel : s⁻¹ • dφ.comp scale = dφ := by
    apply ContinuousLinearMap.ext
    intro h
    change s⁻¹ * dφ (s • h) = dφ h
    rw [map_smul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  have ht : HasFDerivAt (fun z ↦ φ (p z) / s) dφ y := by
    have hscaled := hφp.const_smul s⁻¹
    rw [hcancel] at hscaled
    change HasFDerivAt (fun z ↦ s⁻¹ * φ (p z)) dφ y at hscaled
    simpa only [div_eq_mul_inv, mul_comm] using hscaled
  have hcos : HasFDerivAt (fun z ↦ Real.cos (φ (p z) / s))
      ((ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin θ)).comp dφ) y := by
    have hd : (ContinuousLinearMap.toSpanSingleton ℝ (-Real.sin θ)).comp dφ =
        (-Real.sin θ) • dφ := by
      apply ContinuousLinearMap.ext
      intro h
      change dφ h * (-Real.sin θ) = (-Real.sin θ) * dφ h
      exact mul_comm _ _
    rw [hd]
    exact ht.cos
  have hweight : HasFDerivAt (fun z ↦ weight (p z)) ((fderiv ℝ weight x).comp scale) y :=
    hw.hasFDerivAt.comp y hp
  have haxis : HasFDerivAt (fun z ↦ a (p z)) ((fderiv ℝ a x).comp scale) y :=
    ha.hasFDerivAt.comp y hp
  have hterm := (hweight.mul hcos).smul (hL.hasFDerivAt.clm_apply haxis)
  refine ⟨hterm.differentiableAt, fun h ↦ ?_⟩
  have hjet := DFunLike.congr_fun hterm.fderiv h
  change fderiv ℝ term y h =
    (weight x * Real.cos θ) • (L y (fderiv ℝ a x (s • h)) + (fderiv ℝ L y h) (a x)) +
    (weight x * (dφ h * -Real.sin θ) + Real.cos θ * fderiv ℝ weight x (s • h)) •
      L y (a x) at hjet
  rw [hjet]
  simp only [dφ, map_smul, smul_eq_mul, smul_add, add_smul, smul_smul]
  module

/-- Native derivative of the full master part of the installed acceleration,
with the actual axis, site, mode and all three integer rows. -/
theorem installedAcceleration_master_reader_native_fderiv
    {Reg Res Ord Ax Mode Site F : Type*} [Fintype Reg]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n d : ℕ} {Fib : Eu n → Type*}
    (T : TerminalFourierData Reg Res Mode (Eu n) Fib)
    (data : FourPartData Ord Res Ax Mode Site (Eu n))
    (axis : Ax → Eu n → Eu d) (c : Eu n) (s : Scale) (y v w : Eu n)
    (L : Eu n → Eu d →L[ℝ] F) :
    let φ := fun m : InstalledPacket.MasterEntry data ↦ T.read (T.masterRow (m.2.2.1, m.2.2.2))
    let weight := fun m (z : Eu n) ↦ fderiv ℝ (φ m) z v * fderiv ℝ (φ m) z w *
      data.cutoff m.2.1 z * (-(data.masterAmplitude * data.code m.1 m.2.2.1))
    let p := fun z : Eu n ↦ c + (s : ℝ) • z
    let x := p y
    let θ := fun m ↦ φ m x / (s : ℝ)
    let master := fun z : Eu n ↦ ∑ m : InstalledPacket.MasterEntry data,
      let ξ := fderiv ℝ (φ m) (p z)
      (ξ v * ξ w * data.cutoff m.2.1 (p z) * Real.cos (φ m (p z) / (s : ℝ)) *
        (-(data.masterAmplitude * data.code m.1 m.2.2.1))) • axis m.1 (p z)
    let output := fun z : Eu n ↦ L z (master z)
    (∀ m, DifferentiableAt ℝ (φ m) x) →
    (∀ m, DifferentiableAt ℝ (fderiv ℝ (φ m)) x) →
    (∀ m : InstalledPacket.MasterEntry data, DifferentiableAt ℝ (data.cutoff m.2.1) x) →
    (∀ i : ↥data.axes, DifferentiableAt ℝ (axis i) x) →
    DifferentiableAt ℝ L y →
    DifferentiableAt ℝ output y ∧ ∀ h : Eu n, fderiv ℝ output y h =
      (∑ m, (-(weight m x * fderiv ℝ (φ m) x h) * Real.sin (θ m)) • L y (axis m.1 x)) +
      (∑ m, (weight m x * Real.cos (θ m)) • (fderiv ℝ L y h) (axis m.1 x)) +
      (s : ℝ) • ∑ m, ((fderiv ℝ (weight m) x h * Real.cos (θ m)) • L y (axis m.1 x) +
        (weight m x * Real.cos (θ m)) • L y (fderiv ℝ (axis m.1) x h)) := by
  classical
  intro φ weight p x θ master output hφ hgrad hcut haxis hL
  have hwgt (m : InstalledPacket.MasterEntry data) : DifferentiableAt ℝ (weight m) x := by
    have hv : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (φ m) z v) x :=
      (hgrad m).clm_apply (differentiableAt_const v)
    have hw : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (φ m) z w) x :=
      (hgrad m).clm_apply (differentiableAt_const w)
    exact (((hv.mul hw).mul (hcut m)).mul (differentiableAt_const _))
  let term := fun (m : InstalledPacket.MasterEntry data) (z : Eu n) ↦
    (weight m (p z) * Real.cos (φ m (p z) / (s : ℝ))) • L z (axis m.1 (p z))
  have hterm (m : InstalledPacket.MasterEntry data) :=
    masterCosine_weighted_reader_native_fderiv (axis m.1) (φ m) (weight m) L c
      (s : ℝ) s.property y (haxis m.1) (hφ m) (hwgt m) hL
  have heq : output = fun z ↦ ∑ m, term m z := by
    funext z
    simp only [output, master, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro m _
    apply congrArg (fun t : ℝ ↦ t • L z (axis m.1 (p z)))
    dsimp only [weight]
    ring
  have hsum : HasFDerivAt (fun z ↦ ∑ m, term m z) (∑ m, fderiv ℝ (term m) y) y :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun m _ ↦ (hterm m).1.hasFDerivAt
  rw [heq]
  refine ⟨hsum.differentiableAt, fun h ↦ ?_⟩
  rw [hsum.fderiv, ContinuousLinearMap.sum_apply]
  calc
    ∑ m, fderiv ℝ (term m) y h =
        ∑ m, ((-(weight m x * fderiv ℝ (φ m) x h) * Real.sin (θ m)) • L y (axis m.1 x) +
          (weight m x * Real.cos (θ m)) • (fderiv ℝ L y h) (axis m.1 x) +
          (s : ℝ) • ((fderiv ℝ (weight m) x h * Real.cos (θ m)) • L y (axis m.1 x) +
            (weight m x * Real.cos (θ m)) • L y (fderiv ℝ (axis m.1) x h))) :=
      Finset.sum_congr rfl fun m _ ↦ (hterm m).2 h
    _ = _ := by simp only [smul_add, Finset.sum_add_distrib, Finset.smul_sum]

/-- The actual weak part of the installed acceleration, read in the native
chart. The two material vectors stay fixed. The derivative of the native
reader enters at its own scale, while differentiation of the mask, the two
phase covectors and the transported four-column operator enters at scale s. -/
theorem referenceNormalSprayGlobalFamily_installedAcceleration_weak_native_fderiv
    {E H M Pulse Reg Res Ord Ax Mode Site F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype Reg] {n N d : ℕ}
    (fRef : M → Eu N) (point : Eu n → M) (pulse : Eu n → Pulse)
    (T : TerminalFourierData Reg Res Mode (Eu n)
      (fun x ↦ normalSpace (I := I) fRef (point x)))
    (data : FourPartData Ord Res Ax Mode Site (Eu n))
    (Q : (x : Eu n) → normalSpace (I := I) fRef (point x) →ₗᵢ[ℝ] Eu d)
    (axis : Ax → Eu n → Eu d)
    (R χ : Res → M × Pulse → ℝ) (A : Res → M × Pulse → Raw N) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) fRef (Prod.fst : M × Pulse → M) R χ A
    ∀ (hΩ : ∀ q z i u, Ω q z i u ∈ normalSpace (I := I) fRef z.1)
      (q : Res → Raw N) (c : Eu n) (s : Scale) (y v w : Eu n) (L : Eu n → Eu d →L[ℝ] F),
      let B := fun (j : Res) (x : Eu n) ↦ (Ω q (point x, pulse x) j).codRestrict
        (normalSpace (I := I) fRef (point x)) (hΩ q (point x, pulse x) j)
      let C := fun (j : Res) (x : Eu n) (k : Fin 2) ↦
        (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
          B j x (EuclideanSpace.single (![0, 2] k) 1)
      let S := fun (j : Res) (x : Eu n) (k : Fin 2) ↦
        (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
          B j x (EuclideanSpace.single (![1, 3] k) 1)
      let Tact := { T with cosAccel := C, sinAccel := S }
      let BQ := fun (j : ↥data.residual) (a : Eu n) ↦ (Q a).toContinuousLinearMap.comp (B j a)
      let φ := fun (j : ↥data.residual) ↦ T.read (T.residualRow j)
      let weight := fun j (a : Eu n) ↦ fderiv ℝ (φ j) a v * fderiv ℝ (φ j) a w *
        data.residualMask j a
      let p := fun z : Eu n ↦ c + (s : ℝ) • z
      let x := p y
      let r := fun j ↦ fourHarmonicAccelerationColumn ((φ j x / (s : ℝ) : ℝ) : Real.Angle)
      let r₁ := fun j ↦ fourHarmonicAccelerationVelocity ((φ j x / (s : ℝ) : ℝ) : Real.Angle)
      let wave := fun (j : ↥data.residual) (a : Eu n) ↦ trigWave Finset.univ TerminalFourierData.harmonicOrder
        (Tact.cosAccel j a) (Tact.sinAccel j a) (fun k : ℤ ↦ (k : ℝ) * (φ j a / (s : ℝ)))
      let weak := fun z ↦ L z (∑ j : ↥data.residual, weight j (p z) • Q (p z) (wave j (p z)))
      let master := fun z ↦ ∑ m : InstalledPacket.MasterEntry data,
        let θ := T.read (T.masterRow (m.2.2.1, m.2.2.2))
        let ξ := fderiv ℝ θ (p z)
        (ξ v * ξ w * data.cutoff m.2.1 (p z) * Real.cos (θ (p z) / (s : ℝ)) *
          (-(data.masterAmplitude * data.code m.1 m.2.2.1))) • axis m.1 (p z)
      (∀ z, L z (TerminalShapeBudget.installedAcceleration Tact data Q axis c s z v w) =
        weak z + L z (master z)) ∧
      ((∀ j, DifferentiableAt ℝ (BQ j) x) →
      (∀ j, DifferentiableAt ℝ (φ j) x) →
      (∀ j, DifferentiableAt ℝ (fderiv ℝ (φ j)) x) →
      (∀ j : ↥data.residual, DifferentiableAt ℝ (data.residualMask j) x) →
      DifferentiableAt ℝ L y →
      (DifferentiableAt ℝ weak y ∧ ∀ h : Eu n, fderiv ℝ weak y h =
        (∑ j, (weight j x * fderiv ℝ (φ j) x h) • L y (BQ j x (r₁ j))) +
        (∑ j, weight j x • ((fderiv ℝ L y h) (BQ j x (r j)))) +
        (s : ℝ) • ∑ j, ((fderiv ℝ (weight j) x h) • L y (BQ j x (r j)) +
          weight j x • L y ((fderiv ℝ (BQ j) x h) (r j)))) ∧
      ∀ (j : ↥data.residual) (h : Eu n),
        let ξ := fderiv ℝ (φ j) x
        let Hh := fderiv ℝ (fderiv ℝ (φ j)) x h
        fderiv ℝ (weight j) x h =
          data.residualMask j x * (Hh v * ξ w + ξ v * Hh w) +
            ξ v * ξ w * fderiv ℝ (data.residualMask j) x h) := by
  classical
  intro Ω hΩ q c s y v w L B C S Tact BQ φ weight p x r r₁ wave weak master
  constructor
  · intro z
    exact (L z).map_add _ _
  intro hBQ hφ hgrad hm hL
  have hslot (j : ↥data.residual) (u : Eu n) :
      HasFDerivAt (fun a ↦ fderiv ℝ (φ j) a u)
        ((fderiv ℝ (fderiv ℝ (φ j)) x).flip u) x := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      ((hgrad j).hasFDerivAt.clm_apply (hasFDerivAt_const u x))
  have hweight (j : ↥data.residual) :=
    ((hslot j v).mul (hslot j w)).mul (hm j).hasFDerivAt
  have hw (j : ↥data.residual) : DifferentiableAt ℝ (weight j) x :=
    (hweight j).differentiableAt
  have hread (j : ↥data.residual) (a : Eu n) :
      Q a (wave j a) = decodedFourHarmonicAcceleration (BQ j a) (φ j a / (s : ℝ)) := by
    let t := φ j a / (s : ℝ)
    calc
      Q a (wave j a) = Q a (B j a (fourHarmonicAccelerationColumn (t : Real.Angle))) :=
        congrArg (fun z ↦ Q a z) ((trigWave_decoded_fourHarmonicAcceleration.{_,0} (B j a)).1 t)
      _ = decodedFourHarmonicAcceleration (BQ j a) t :=
        ((trigWave_decoded_fourHarmonicAcceleration.{_,0} (BQ j a)).1 t).symm
  have heq : weak = fun z ↦ ∑ j, weight j (p z) •
      L z (decodedFourHarmonicAcceleration (BQ j (p z)) (φ j (p z) / (s : ℝ))) := by
    funext z
    simp only [weak, map_sum, map_smul, hread]
  constructor
  · rw [heq]
    exact decodedFourHarmonicAcceleration_weighted_reader_sum_native_fderiv
      BQ φ weight L c (s : ℝ) s.property y hBQ hφ hw hL
  · intro j h ξ Hh
    have hj := DFunLike.congr_fun (hweight j).fderiv h
    change fderiv ℝ (weight j) x h =
      (ξ v * ξ w) * fderiv ℝ (data.residualMask j) x h +
        data.residualMask j x * (ξ v * Hh w + ξ w * Hh v) at hj
    rw [hj]
    ring



/-- Differentiate the complete installed acceleration in its native chart, with
both material inputs fixed. The three weak sums and the three master sums use
the same material point, positive scale, and native reader. -/
theorem referenceNormalSprayGlobalFamily_installedAcceleration_native_fderiv
    {E H M Pulse Reg Res Ord Ax Mode Site F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype Reg] {n N d : ℕ}
    (fRef : M → Eu N) (point : Eu n → M) (pulse : Eu n → Pulse)
    (T : TerminalFourierData Reg Res Mode (Eu n)
      (fun x ↦ normalSpace (I := I) fRef (point x)))
    (data : FourPartData Ord Res Ax Mode Site (Eu n))
    (Q : (x : Eu n) → normalSpace (I := I) fRef (point x) →ₗᵢ[ℝ] Eu d)
    (axis : Ax → Eu n → Eu d)
    (R χ : Res → M × Pulse → ℝ) (A : Res → M × Pulse → Raw N) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) fRef (Prod.fst : M × Pulse → M) R χ A
    ∀ (hΩ : ∀ q z i u, Ω q z i u ∈ normalSpace (I := I) fRef z.1)
      (q : Res → Raw N) (c : Eu n) (s : Scale) (y v w : Eu n) (L : Eu n → Eu d →L[ℝ] F),
      let B := fun (j : Res) (a : Eu n) ↦ (Ω q (point a, pulse a) j).codRestrict
        (normalSpace (I := I) fRef (point a)) (hΩ q (point a, pulse a) j)
      let C := fun (j : Res) (a : Eu n) (k : Fin 2) ↦
        (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
          B j a (EuclideanSpace.single (![0, 2] k) 1)
      let S := fun (j : Res) (a : Eu n) (k : Fin 2) ↦
        (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
          B j a (EuclideanSpace.single (![1, 3] k) 1)
      let Tact := { T with cosAccel := C, sinAccel := S }
      let BQ := fun (j : ↥data.residual) (a : Eu n) ↦ (Q a).toContinuousLinearMap.comp (B j a)
      let φ := fun j : ↥data.residual ↦ T.read (T.residualRow j)
      let weight := fun j (a : Eu n) ↦ fderiv ℝ (φ j) a v * fderiv ℝ (φ j) a w *
        data.residualMask j a
      let x := c + (s : ℝ) • y
      let r := fun j ↦ fourHarmonicAccelerationColumn ((φ j x / (s : ℝ) : ℝ) : Real.Angle)
      let r₁ := fun j ↦ fourHarmonicAccelerationVelocity ((φ j x / (s : ℝ) : ℝ) : Real.Angle)
      let phase := fun m : InstalledPacket.MasterEntry data ↦ T.read (T.masterRow (m.2.2.1, m.2.2.2))
      let amplitude := fun m (a : Eu n) ↦ fderiv ℝ (phase m) a v * fderiv ℝ (phase m) a w *
        data.cutoff m.2.1 a * (-(data.masterAmplitude * data.code m.1 m.2.2.1))
      let θ := fun m ↦ phase m x / (s : ℝ)
      let output := fun z : Eu n ↦ L z (TerminalShapeBudget.installedAcceleration Tact data Q axis c s z v w)
      (∀ j, DifferentiableAt ℝ (BQ j) x) →
      (∀ j, DifferentiableAt ℝ (φ j) x) →
      (∀ j, DifferentiableAt ℝ (fderiv ℝ (φ j)) x) →
      (∀ j : ↥data.residual, DifferentiableAt ℝ (data.residualMask j) x) →
      (∀ m, DifferentiableAt ℝ (phase m) x) →
      (∀ m, DifferentiableAt ℝ (fderiv ℝ (phase m)) x) →
      (∀ m : InstalledPacket.MasterEntry data, DifferentiableAt ℝ (data.cutoff m.2.1) x) →
      (∀ i : ↥data.axes, DifferentiableAt ℝ (axis i) x) →
      DifferentiableAt ℝ L y →
      DifferentiableAt ℝ output y ∧ ∀ h : Eu n,
        fderiv ℝ output y h =
          ((∑ j, (weight j x * fderiv ℝ (φ j) x h) • L y (BQ j x (r₁ j))) +
           (∑ j, weight j x • (fderiv ℝ L y h) (BQ j x (r j))) +
           (s : ℝ) • ∑ j, ((fderiv ℝ (weight j) x h) • L y (BQ j x (r j)) +
             weight j x • L y ((fderiv ℝ (BQ j) x h) (r j)))) +
          ((∑ m, (-(amplitude m x * fderiv ℝ (phase m) x h) * Real.sin (θ m)) • L y (axis m.1 x)) +
           (∑ m, (amplitude m x * Real.cos (θ m)) • (fderiv ℝ L y h) (axis m.1 x)) +
           (s : ℝ) • ∑ m, ((fderiv ℝ (amplitude m) x h * Real.cos (θ m)) • L y (axis m.1 x) +
             (amplitude m x * Real.cos (θ m)) • L y (fderiv ℝ (axis m.1) x h))) := by
  classical
  intro Ω hΩ q c s y v w L B C S Tact BQ φ weight x r r₁ phase amplitude θ output
    hBQ hφ hgrad hmask hphase hphaseGrad hcut haxis hL
  have parts := referenceNormalSprayGlobalFamily_installedAcceleration_weak_native_fderiv
    (I := I) fRef point pulse T data Q axis R χ A hΩ q c s y v w L
  have hWeak := (parts.2 hBQ hφ hgrad hmask hL).1
  have hMaster := installedAcceleration_master_reader_native_fderiv T data axis c s y v w L
    hphase hphaseGrad hcut haxis hL
  dsimp only [output]
  rw [funext parts.1]
  refine ⟨hWeak.1.add hMaster.1, fun h ↦ ?_⟩
  exact (DFunLike.congr_fun (fderiv_fun_add hWeak.1 hMaster.1) h).trans
    (congrArg₂ (fun l r : F ↦ l + r) (hWeak.2 h) (hMaster.2 h))



/-- The complete read packet tensor is differentiable in the native chart
when it agrees with this installed spray on an open neighborhood. Evaluating its
spatial derivative on both material vectors gives the derivative of the same
installed acceleration with its moving native reader. -/
theorem referenceNormalSprayGlobalFamily_packet_tensor_native_fderiv
    {E H M Pulse Reg Res Ord Ax Mode Site Lab : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [Fintype Reg] [Fintype Lab] {n N d pF qtarget : ℕ}
    (fRef : M → Eu N) (point : Eu n → M) (pulse : Eu n → Pulse)
    (T : TerminalFourierData Reg Res Mode (Eu n)
      (fun x ↦ normalSpace (I := I) fRef (point x)))
    (data : FourPartData Ord Res Ax Mode Site (Eu n))
    (Q : (x : Eu n) → normalSpace (I := I) fRef (point x) →ₗᵢ[ℝ] Eu d)
    (axis : Ax → Eu n → Eu d)
    (R χ : Res → M × Pulse → ℝ) (A : Res → M × Pulse → Raw N)
    (p : MainPacket Reg Lab n pF d) :
    let Ω := referenceNormalSprayGlobalFamily (I := I) fRef (Prod.fst : M × Pulse → M) R χ A
    ∀ (hΩ : ∀ q z i u, Ω q z i u ∈ normalSpace (I := I) fRef z.1)
      (q : Res → Raw N) (c : Eu n) (s : Scale) (y : Eu n)
      (L : Eu n → Eu d →L[ℝ] Eu qtarget) (U : Set (Eu n)),
      let B := fun (j : Res) (a : Eu n) ↦ (Ω q (point a, pulse a) j).codRestrict
        (normalSpace (I := I) fRef (point a)) (hΩ q (point a, pulse a) j)
      let C := fun (j : Res) (a : Eu n) (k : Fin 2) ↦
        (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
          B j a (EuclideanSpace.single (![0, 2] k) 1)
      let S := fun (j : Res) (a : Eu n) (k : Fin 2) ↦
        (Real.sqrt 2 * (TerminalFourierData.harmonicOrder k : ℝ)) •
          B j a (EuclideanSpace.single (![1, 3] k) 1)
      let Tact := { T with cosAccel := C, sinAccel := S }
      let BQ := fun (j : ↥data.residual) (a : Eu n) ↦ (Q a).toContinuousLinearMap.comp (B j a)
      let φ := fun j : ↥data.residual ↦ T.read (T.residualRow j)
      let phase := fun m : InstalledPacket.MasterEntry data ↦ T.read (T.masterRow (m.2.2.1, m.2.2.2))
      let x := c + (s : ℝ) • y
      let output := fun z : Eu n ↦
        TerminalShapeBudget.readTensor (L z) (TerminalShapeBudget.packetAcceleration p c s z)
      IsOpen U → y ∈ U →
      (∀ z ∈ U, ∀ v u : Eu n, TerminalShapeBudget.packetAcceleration p c s z v u =
        TerminalShapeBudget.installedAcceleration Tact data Q axis c s z v u) →
      (∀ j, DifferentiableAt ℝ (BQ j) x) →
      (∀ j, DifferentiableAt ℝ (φ j) x) →
      (∀ j, DifferentiableAt ℝ (fderiv ℝ (φ j)) x) →
      (∀ j : ↥data.residual, DifferentiableAt ℝ (data.residualMask j) x) →
      (∀ m, DifferentiableAt ℝ (phase m) x) →
      (∀ m, DifferentiableAt ℝ (fderiv ℝ (phase m)) x) →
      (∀ m : InstalledPacket.MasterEntry data, DifferentiableAt ℝ (data.cutoff m.2.1) x) →
      (∀ i : ↥data.axes, DifferentiableAt ℝ (axis i) x) →
      DifferentiableAt ℝ L y →
      DifferentiableAt ℝ output y ∧ ∀ v u h : Eu n, (fderiv ℝ output y h) v u =
        fderiv ℝ (fun z ↦ L z (TerminalShapeBudget.installedAcceleration Tact data Q axis c s z v u)) y h := by
  classical
  intro Ω hΩ q c s y L U B C S Tact BQ φ phase x output hU hy hpacket
    hBQ hφ hgrad hmask hphase hphaseGrad hcut haxis hL
  let installed := fun (v u : Eu n) (z : Eu n) ↦
    L z (TerminalShapeBudget.installedAcceleration Tact data Q axis c s z v u)
  have heq (v u : Eu n) : Filter.EventuallyEq (nhds y)
      (fun z ↦ output z v u) (installed v u) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    change L z (TerminalShapeBudget.packetAcceleration p c s z v u) =
      L z (TerminalShapeBudget.installedAcceleration Tact data Q axis c s z v u)
    exact congrArg (fun a : Eu d ↦ L z a) (hpacket z hz v u)
  have hslot (v u : Eu n) : DifferentiableAt ℝ (fun z ↦ output z v u) y := by
    have hi : DifferentiableAt ℝ (installed v u) y :=
      (referenceNormalSprayGlobalFamily_installedAcceleration_native_fderiv (I := I)
        fRef point pulse T data Q axis R χ A hΩ q c s y v u L
        hBQ hφ hgrad hmask hphase hphaseGrad hcut haxis hL).1
    exact hi.congr_of_eventuallyEq (heq v u)
  let e : Eu n ≃L[ℝ] (Fin n → ℝ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  have lift {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (G : Eu n → Eu n →L[ℝ] V)
      (hG : ∀ v, DifferentiableAt ℝ (fun z ↦ G z v) y) : DifferentiableAt ℝ G y := by
    let coords := (e.arrowCongr (1 : V ≃L[ℝ] V)).trans (ContinuousLinearEquiv.piRing (Fin n))
    apply coords.comp_differentiableAt_iff.mp
    exact differentiableAt_pi.mpr (fun i ↦ hG _)
  have hp : DifferentiableAt ℝ output y :=
    lift output (fun v ↦ lift (fun z ↦ output z v) (hslot v))
  refine ⟨hp, fun v u h ↦ ?_⟩
  have hv : HasFDerivAt (fun z ↦ output z v) ((fderiv ℝ output y).flip v) y := by
    simpa using hp.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v y)
  have hu : HasFDerivAt (fun z ↦ output z v u) (((fderiv ℝ output y).flip v).flip u) y := by
    simpa using hv.clm_apply (hasFDerivAt_const (𝕜 := ℝ) u y)
  have hpair : fderiv ℝ (fun z ↦ output z v u) y h = (fderiv ℝ output y h) v u :=
    DFunLike.congr_fun hu.fderiv h
  exact hpair.symm.trans (DFunLike.congr_fun ((heq v u).fderiv_eq (𝕜 := ℝ)) h)


end

end CriticalEmbedding.Stress
