import CriticalEmbedding.Endpoint.PhysicalHermiteTransport

/-! The oscillator count needs the actual weight loss of the chirp:
an order j derivative costs j powers. No estimate on the unspecified
growth exponent of an arbitrary temperate function is used. -/
noncomputable section
open Function Set
open scoped Classical ComplexConjugate Topology ContDiff
namespace CriticalEmbedding.Endpoint.PrimaryGaussianTransport
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 6144

private theorem rescale_affine_chirp (m : ℝ) (ξ : X →L[ℝ] ℝ)
    (B : X →L[ℝ] X →L[ℝ] ℝ) (z x : X) (t : ℝ) (ht : 0 < t) :
    let h := t⁻¹ • (x-z)
    let e := t⁻¹ • ξ + (2:ℝ)⁻¹ • (B h + B.flip h)
    let b := (t⁻¹)^2 • B
    let L := t • ContinuousLinearMap.id ℝ X
    (fun y ↦ physicalSchwartzChirp m ξ B (y-z)) =
      physicalSchwartzChirp m ξ B (x-z) •
        (fun y ↦ (physicalSchwartzChirp m e b ∘ L) (y-x)) := by
  intro h e b L
  funext y
  rw [Pi.smul_apply,smul_eq_mul,Function.comp_apply]
  have V : y-z = (x-z)+(y-x) := by abel
  have eqn : physicalRealPhase ξ B (y-z) =
      physicalRealPhase ξ B (x-z) + physicalRealPhase e b (L (y-x)) := by
    rw [V]
    change physicalRealPhase ξ B _ = physicalRealPhase ξ B _ +
      physicalRealPhase e b (t • (y-x))
    simp only [physicalRealPhase,e,h,b,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.flip_apply,map_add,map_smul,smul_eq_mul]
    field_simp
    ring
  simp only [physicalSchwartzChirp,eqn,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem registered_chirp_derivative (R : ℝ) (hR : 0 ≤ R) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (z : X),
        ‖(m,ξ,B,z)‖ ≤ R → ∀ j ≤ N, ∀ x : X,
        ‖iteratedFDeriv ℝ j (fun y => physicalSchwartzChirp m ξ B (y-z)) x‖ ≤
          C*(1+‖x‖)^j := by
  let A := R + R*(1+R)
  have bound : R ≤ A := le_add_of_nonneg_right (by positivity)
  obtain ⟨u,C,hC,growth⟩ :=
    physicalSchwartzChirp_uniform_growth (X:=X) A (hR.trans bound) N
  refine ⟨C,hC,?_⟩
  intro m ξ B z data j hj x
  simp only [Prod.norm_def,max_le_iff] at data
  obtain ⟨hm,hξ,hB,hz⟩ := data
  let t := 1+‖x‖
  have ht : 1 ≤ t := le_add_of_nonneg_right (norm_nonneg _)
  have tp : 0 < t := zero_lt_one.trans_le ht
  let h := t⁻¹ • (x-z)
  let e := t⁻¹ • ξ + (2:ℝ)⁻¹ • (B h + B.flip h)
  let b := (t⁻¹)^2 • B
  let L := t • ContinuousLinearMap.id ℝ X
  have small : ‖h‖ ≤ 1+R := by
    dsimp only [h]
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr tp.le),inv_mul_eq_div]
    apply (div_le_iff₀ tp).mpr
    exact (norm_sub_le x z).trans (by dsimp only [t]; nlinarith [norm_nonneg x])
  have lim : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have lin : ‖t⁻¹ • ξ‖ ≤ R := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr tp.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) lim).trans hξ
  have quad : ‖B h‖ ≤ R*(1+R) :=
    ((B.le_opNorm _).trans (mul_le_mul hB small (norm_nonneg _) hR))
  have flip : ‖B.flip h‖ ≤ R*(1+R) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖B v h‖ ≤ _
    refine ((B v).le_opNorm h).trans ?_
    calc
      _ ≤ (R*‖v‖)*(1+R) := mul_le_mul ((B.le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) small (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have energy : ‖e‖ ≤ A := by
    refine (norm_add_le _ _).trans (add_le_add lin ?_)
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹)]
    linarith [norm_add_le (B h) (B.flip h)]
  have radius : ‖b‖ ≤ R := by
    apply ContinuousLinearMap.opNorm_le_bound _ hR
    intro x₀
    change ‖(t⁻¹)^2 • B x₀‖ ≤ R*‖x₀‖
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg (B x₀))
      (pow_le_one₀ (inv_nonneg.mpr tp.le) lim)).trans
        ((B.le_opNorm x₀).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _)))
  have data' : ‖(m,e,b,(0:X))‖ ≤ A := by
    simp only [Prod.norm_def,max_le_iff,norm_zero]
    exact ⟨hm.trans bound,energy,radius.trans bound,hR.trans bound⟩
  have localBound : ‖iteratedFDeriv ℝ j (physicalSchwartzChirp m e b) 0‖ ≤ C := by
    simpa using growth m e b 0 data' j hj 0
  have hL : ‖L‖ ≤ t := by
    apply ContinuousLinearMap.opNorm_le_bound _ tp.le
    intro y
    change ‖t • y‖ ≤ t*‖y‖
    rw [norm_smul,Real.norm_of_nonneg tp.le]
  let f := physicalSchwartzChirp m e b
  have fReg : ContDiff ℝ ∞ f := (physicalSchwartzChirp_temperate _ _ _).1
  have one : ‖physicalSchwartzChirp m ξ B (x-z)‖ = 1 := by
    simp [physicalSchwartzChirp,Complex.norm_exp,Complex.mul_re]
  have law : (fun y ↦ physicalSchwartzChirp m ξ B (y-z)) =
      (fun y ↦ physicalSchwartzChirp m ξ B (x-z) • (f ∘ L) (y-x)) :=
    rescale_affine_chirp m ξ B z x t tp
  have smooth : ContDiff ℝ ∞ (fun y ↦ (f ∘ L) (y-x)) :=
    (fReg.comp L.contDiff).comp (contDiff_id.sub contDiff_const)
  rw [law,iteratedFDeriv_const_smul_apply' (smooth.contDiffAt.of_le (by simp)),
    norm_smul,one,one_mul,iteratedFDeriv_comp_sub (𝕜:=ℝ) (f:=f ∘ L),sub_self]
  erw [L.iteratedFDeriv_comp_right fReg (0:X) (i:=j) (by simp)]
  have res := (iteratedFDeriv ℝ j f (L 0)).norm_compContinuousLinearMap_le
    (fun _ : Fin j ↦ L)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,map_zero] at res
  rw [map_zero]
  exact res.trans (mul_le_mul localBound (pow_le_pow_left₀ (norm_nonneg _) hL _)
    (by positivity) hC)

private theorem registered_affine_weight (R : ℝ) (hR : 0 ≤ R)
    (e : X ≃L[ℝ] X) (z x : X)
    (hei : ‖e.symm.toContinuousLinearMap‖ ≤ R) (hz : ‖z‖ ≤ R) :
    1+‖x‖ ≤ (1+R)*(1+‖e (x-z)‖) := by
  have eqn : x = e.symm (e (x-z))+z := by simp
  have bound : ‖x‖ ≤ R*‖e (x-z)‖+R := by
    calc
      ‖x‖ = ‖e.symm (e (x-z))+z‖ := congrArg norm eqn
      _ ≤ ‖e.symm (e (x-z))‖+‖z‖ := norm_add_le _ _
      _ ≤ R*‖e (x-z)‖+R := add_le_add
        ((e.symm.toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hei (norm_nonneg _))) hz
  nlinarith only [bound,norm_nonneg (e (x-z))]

/-- One finite rectangular seminorm budget works for every physical datum
in the prescribed bounded family. Its exponent and fee precede the
scalar, phase, centre, real whitening and Schwartz amplitude. -/
theorem registered_transport (R : ℝ) (hR : 1 ≤ R) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ)
        (e : X ≃L[ℝ] X) (z : X),
        ‖(m,ξ,B,z)‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R →
        ‖e.symm.toContinuousLinearMap‖ ≤ R → ∀ f : SchwartzMap X ℂ,
        SchwartzMap.seminorm ℝ k n (physicalSchwartzTransport m ξ B e z f) ≤
          C*((Finset.Iic (n+k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  have hRp : 0 ≤ R := zero_le_one.trans hR
  obtain ⟨A,hA,derivativeBound⟩ := registered_chirp_derivative (X := X) R hRp n
  let l := n
  have growth (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (z : X)
      (data : ‖(m,ξ,B,z)‖ ≤ R) (j : ℕ) (hj : j ≤ n) (x : X) :
      ‖iteratedFDeriv ℝ j (fun y ↦ physicalSchwartzChirp m ξ B (y-z)) x‖ ≤ A*(1+‖x‖)^l :=
    (derivativeBound m ξ B z data j hj x).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj) hA)
  let H : ℝ := (n.choose (n/2):ℝ)*A*R^n*(1+R)^(l+k)*2^(l+k)
  refine ⟨((n:ℝ)+1)*H,by dsimp only [H]; positivity,?_⟩
  intro m ξ B e z hdata he hei f
  have hz : ‖z‖ ≤ R := by
    simp only [Prod.norm_def] at hdata
    exact (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hdata))
  let Q := ((Finset.Iic (n+k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f
  have hQ : 0 ≤ Q := apply_nonneg _ _
  let g := physicalSchwartzAffine e z f
  let a := fun x : X => physicalSchwartzChirp m ξ B (x-z)
  have ha : a.HasTemperateGrowth :=
    (physicalSchwartzChirp_temperate m ξ B).comp (by fun_prop)
  have same : (physicalSchwartzTransport m ξ B e z f : X → ℂ) =
      fun x => a x*g x := by
    funext x
    exact physicalSchwartzTransport_apply m ξ B e z f x
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (by dsimp only [H]; positivity)
  intro x
  let y := e (x-z)
  have point (j : ℕ) (hj : j ≤ n) :
      (1+‖y‖)^(l+k)*‖iteratedFDeriv ℝ j f y‖ ≤ 2^(l+k)*Q :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (n+k,n)) (k := l+k) (n := j) le_rfl hj f y
  have derivative (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j g x‖ ≤ R^n*‖iteratedFDeriv ℝ j f y‖ := by
    apply (physicalSchwartzAffine_jet e z f x j).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg e.toContinuousLinearMap) he j).trans
      (pow_le_pow_right₀ hR hj)
  have weight : ‖x‖^k*(1+‖x‖)^l ≤ (1+R)^(l+k)*(1+‖y‖)^(l+k) := by
    calc
      _ ≤ (1+‖x‖)^k*(1+‖x‖)^l := by gcongr; exact le_add_of_nonneg_left zero_le_one
      _ = (1+‖x‖)^(l+k) := by rw [pow_add]; ring
      _ ≤ ((1+R)*(1+‖y‖))^(l+k) :=
        pow_le_pow_left₀ (by positivity) (registered_affine_weight R hRp e z x hei hz) _
      _ = _ := mul_pow _ _ _
  have term (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      ‖x‖^k*((n.choose i:ℝ)*‖iteratedFDeriv ℝ i a x‖*
        ‖iteratedFDeriv ℝ (n-i) g x‖) ≤ H*Q := by
    have hin : i ≤ n := Finset.mem_range_succ_iff.mp hi
    have hc : (n.choose i:ℝ) ≤ (n.choose (n/2):ℝ) := by exact_mod_cast i.choose_le_middle n
    have hg := growth m ξ B z hdata i hin x
    have hd := derivative (n-i) (Nat.sub_le n i)
    calc
      _ ≤ ‖x‖^k*((n.choose (n/2):ℝ)*(A*(1+‖x‖)^l)*
          (R^n*‖iteratedFDeriv ℝ (n-i) f y‖)) := by
        gcongr
      _ = ((n.choose (n/2):ℝ)*A*R^n)*
          (‖x‖^k*(1+‖x‖)^l)*‖iteratedFDeriv ℝ (n-i) f y‖ := by ring
      _ ≤ ((n.choose (n/2):ℝ)*A*R^n)*
          ((1+R)^(l+k)*(1+‖y‖)^(l+k))*‖iteratedFDeriv ℝ (n-i) f y‖ := by
        gcongr
      _ = ((n.choose (n/2):ℝ)*A*R^n*(1+R)^(l+k))*
          ((1+‖y‖)^(l+k)*‖iteratedFDeriv ℝ (n-i) f y‖) := by ring
      _ ≤ ((n.choose (n/2):ℝ)*A*R^n*(1+R)^(l+k))*(2^(l+k)*Q) := by
        apply mul_le_mul_of_nonneg_left (point (n-i) (Nat.sub_le n i))
        positivity
      _ = H*Q := by dsimp only [H]; ring
  rw [same]
  calc
    _ ≤ ‖x‖^k*∑ i ∈ Finset.range (n+1),
        (n.choose i:ℝ)*‖iteratedFDeriv ℝ i a x‖*‖iteratedFDeriv ℝ (n-i) g x‖ :=
      mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le ha.1 g.smooth' x (n := n) (by simp))
        (pow_nonneg (norm_nonneg x) k)
    _ = ∑ i ∈ Finset.range (n+1), ‖x‖^k*
        ((n.choose i:ℝ)*‖iteratedFDeriv ℝ i a x‖*‖iteratedFDeriv ℝ (n-i) g x‖) := Finset.mul_sum _ _ _
    _ ≤ ∑ _i ∈ Finset.range (n+1), H*Q := Finset.sum_le_sum term
    _ = ((n:ℝ)+1)*H*Q := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]; ring

/-- Bound the actual forcing after undoing the centred physical chart used
by the two Hermite rows. The chirp is removed in the physical variable
before composition with the inverse whitening. -/
theorem registered_untransport
    (R : ℝ) (hR : 1 ≤ R) (k n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : ℝ) (ξ : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (e : X ≃L[ℝ] X),
        ‖(m,ξ,B,(0 : X))‖ ≤ R → ‖e.toContinuousLinearMap‖ ≤ R →
        ‖e.symm.toContinuousLinearMap‖ ≤ R → ∀ f : SchwartzMap X ℂ,
        SchwartzMap.seminorm ℝ k n (physicalSchwartzUntransport m ξ B e 0 f) ≤
          C*((Finset.Iic (n+k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f := by
  obtain ⟨A,hA,paid⟩ := registered_transport (X := X) R hR k n
  have hRp : 0 ≤ R := zero_le_one.trans hR
  refine ⟨R^(k+n)*A,by positivity,?_⟩
  intro m ξ B e hp he hei f
  let idE := ContinuousLinearEquiv.refl ℝ X
  have hid : ‖idE.toContinuousLinearMap‖ ≤ R := by
    apply le_trans _ hR
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp [idE]
  let g := physicalSchwartzTransport (-m) ξ B idE 0 f
  have factor : physicalSchwartzUntransport m ξ B e 0 f = physicalSchwartzAffine e.symm 0 g := by
    ext x
    simp [g,idE,physicalSchwartzUntransport_apply,physicalSchwartzTransport_apply]
  have chirpPrice := paid (-m) ξ B idE 0 (by simpa only [Prod.norm_def,norm_neg] using hp)
    hid (show ‖idE.symm.toContinuousLinearMap‖ ≤ R from hid) f
  let Q := ((Finset.Iic (n+k,n)).sup (schwartzSeminormFamily ℝ X ℂ)) f
  have hQ : 0 ≤ Q := apply_nonneg _ _
  rw [factor]
  apply SchwartzMap.seminorm_le_bound ℝ k n _ (by change 0 ≤ R^(k+n)*A*Q; positivity)
  intro x
  have hx : ‖x‖ ≤ R*‖e.symm x‖ := by
    calc
      ‖x‖ = ‖e (e.symm x)‖ := by rw [e.apply_symm_apply]
      _ ≤ ‖e.toContinuousLinearMap‖*‖e.symm x‖ := e.toContinuousLinearMap.le_opNorm _
      _ ≤ R*‖e.symm x‖ := mul_le_mul_of_nonneg_right he (norm_nonneg _)
  have hd := physicalSchwartzAffine_jet e.symm 0 g x n
  rw [sub_zero] at hd
  have grad := hd.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hei n) (norm_nonneg _))
  calc
    _ ≤ (R*‖e.symm x‖)^k * (R^n*‖iteratedFDeriv ℝ n g (e.symm x)‖) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k) grad (norm_nonneg _) (by positivity)
    _ = R^(k+n)*(‖e.symm x‖^k*‖iteratedFDeriv ℝ n g (e.symm x)‖) := by
      rw [mul_pow,pow_add]
      ring
    _ ≤ R^(k+n)*(A*Q) := mul_le_mul_of_nonneg_left
      ((SchwartzMap.le_seminorm ℝ k n g (e.symm x)).trans chirpPrice) (pow_nonneg hRp _)
    _ = _ := by change R^(k+n)*(A*Q) = R^(k+n)*A*Q; ring


#print axioms registered_chirp_derivative
#print axioms registered_transport
#print axioms registered_untransport
end CriticalEmbedding.Endpoint.PrimaryGaussianTransport
end
