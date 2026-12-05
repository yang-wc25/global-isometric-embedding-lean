# Actual exterior parity representation: CP18 frozen interface

Frozen before implementation against main `2a5ffede6cbd84f8ec5c9e2e9f3b40401895845a`, after reading all 247 Issue 1 comments then available and independently checking both original-window-6 and B04 sources. Time: 2026-12-05 18:22:27 UTC. Claim: [Issue 1 comment 7443077531](https://github.com/yang-wc25/global-isometric-embedding-lean/issues/1#issuecomment-7443077531), followed by exact full-text readback.

## Reuse and ownership

Original window 6 already publishes `P02/ExteriorParitySum.lean`: `parityExteriorSpace`, `parityExteriorAction`, and its trace theorem. Its current `ExteriorCharacterClosure` owns the action/sign, trace and divisibility calculations; its `ExteriorBidegree` owns the algebraic grading projections. B04 owns the Hardy degree and total-degree projections, the bounded Koszul differential, and the completed harmonic argument. Those producers and their files are unchanged.

This leaf identifies the same original parity representation with the corresponding coordinates in CP14's actual full blade Hilbert space. The original dependent Pi of exterior powers is an algebraic vector space. Its coordinate equivalence below is linear. The isometric inclusion is from a new Euclidean coordinate space to the already fixed full Euclidean space. No norm or global instance is installed on the original Pi or exterior powers.

Use Mathlib `Set.powersetCard.prodEquiv`, restricted to the original degree filter, with the actual inverse blade degree equal to `Finset.card`. The dimension upper bound follows from `Finset.card_le_univ` and the existing `finrank_fin_fun`. Use `LinearEquiv.piCongrRight`, `LinearEquiv.piCurry`, `LinearEquiv.piCongrLeft`, and `WithLp.linearEquiv`; CP14e supplies each genuine exterior-power basis equivalence. The inclusion is the existing `LinearIsometry.piLpExtendByZero`. The action square uses `exteriorPower.coe_map` and linearity of the true full exterior-algebra map.

Mathlib's existing `TensorProduct.commIsometry` and `TensorProduct.mapL_comp_commIsometry` already handle the tensor-order difference between CP15 and the original Fredholm tensor modules. They are direct reuse, not new CP18 declarations.

## Frozen public signatures

All names are in `CriticalEmbedding.CompactParametrix`. The abbreviation `P02` below denotes `CriticalEmbedding.SignedPencils.P02`. There are exactly eight planned public declarations, including two abbreviations.

### CP18a–b: `ExteriorParity.lean`, owner reuse_bridge

```lean
abbrev ExteriorParityDegrees (m : ℕ) (b : Bool) :=
  (Finset.range (Module.finrank ℂ (Fin m → ℂ) + 1)).filter
    (fun q => decide (Even q) = b)

abbrev ExteriorParityHilbert (m : ℕ) (b : Bool) :=
  EuclideanSpace ℂ {s : Finset (Fin m) // decide (Even s.card) = b}

def exteriorParityBladeIndexEquiv (m : ℕ) (b : Bool) :
  (Σ q : ExteriorParityDegrees m b, Set.powersetCard (Fin m) (q : ℕ)) ≃
    {s : Finset (Fin m) // decide (Even s.card) = b}

def exteriorParityEquiv (m : ℕ) (b : Bool) :
  P02.parityExteriorSpace (Fin m → ℂ) b ≃ₗ[ℂ] ExteriorParityHilbert m b

theorem exteriorParityEquiv_apply (m : ℕ) (b : Bool)
    (x : P02.parityExteriorSpace (Fin m → ℂ) b)
    (q : ExteriorParityDegrees m b) (s : Set.powersetCard (Fin m) (q : ℕ)) :
  exteriorParityEquiv m b x (exteriorParityBladeIndexEquiv m b ⟨q, s⟩) =
    exteriorDegreeEquiv m (q : ℕ) (x q) s
```

The forward index map retains the same underlying blade; the inverse retains that blade and its cardinality. The coordinate theorem is part of the interface, so an arbitrary same-dimension isomorphism cannot satisfy the contract without this identity.

### CP18c–d: `ExteriorParityTransport.lean`, owner proof

```lean
def exteriorParityInclusion (m : ℕ) (b : Bool) :
  ExteriorParityHilbert m b →ₗᵢ[ℂ] ExteriorHilbert m

theorem exteriorParityInclusion_apply_equiv (m : ℕ) (b : Bool)
    (x : P02.parityExteriorSpace (Fin m → ℂ) b) :
  exteriorParityInclusion m b (exteriorParityEquiv m b x) =
    ∑ q : ExteriorParityDegrees m b,
      exteriorHilbertEquiv m (x q : ExteriorAlgebra ℂ (Fin m → ℂ))

theorem exteriorParityInclusion_action (m : ℕ) (b : Bool)
    (x : P02.parityExteriorSpace (Fin m → ℂ) b) :
  exteriorParityInclusion m b
      (exteriorParityEquiv m b (P02.parityExteriorAction (Fin m → ℂ) b x)) =
    exteriorHilbertOperator
      (ExteriorAlgebra.map (-(LinearMap.id : Module.End ℂ (Fin m → ℂ)))).toLinearMap
      (exteriorParityInclusion m b (exteriorParityEquiv m b x))
```

The full action is the exterior functor applied to negative identity on the generating vector space. In particular it fixes the vacuum. It is not negative identity on the entire exterior algebra. No action/sign or trace theorem is re-proved here, and this interface introduces no new parity projection.

## Fine dependency graph and validation

CP18a: published original degree filter + existing restricted powerset-card equivalence → actual index equivalence. CP18b: CP18a + CP14e actual degree coordinates + existing Pi linear equivalences → parity coordinates and their evaluation law. CP18c: CP18b + CP14e inclusion square + Mathlib extension by zero → actual finite-sum inclusion diagram. CP18d: CP18c + published original `parityExteriorAction` + Mathlib `exteriorPower.coe_map` → actual representation-intertwining diagram.

The independent auditor owns `ExteriorParityChecks.lean`, querying all eight exact public names. Required consumers include dimension-zero even vacuum and zero odd space; dimension-one actual odd generator; a dimension-two even family retaining both its degree-zero and degree-two components; and the actual full-action diagram in arbitrary dimension. Both Boolean parities, an empty degree filter and the genuine degree bounds must be retained.

At this freeze no CP18 source is implemented or compiled. CP14e is a repaired draft awaiting its next real check. CP14 basic and CP15 have all strict producers/consumers verified and are in the sole explicit Lake queue. No proof of the full Hilbert Koszul kernel, Fredholm index or Theorem 1 is inferred from this node.

## Actual module-format compatibility, recorded after the first check

The initial CP18 direct check at 2026-12-05 18:40:14 UTC exited one at the import boundary:
Lean 4.35 rejects importing the original legacy `P02.ExteriorParitySum` from a
file using the new `module` format. Its mathematical body was not checked in
that run. Only this packet's three CP18 files were changed to ordinary Lean
format, retaining the original published dependency and all eight frozen
mathematical signatures. No other team's source or compiler/linter setting was
changed. The next strict check remains a separate actual gate. Any Lake
compatibility notices will be retained in its raw output.

