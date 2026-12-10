module

public import TauCeti.MeasureTheory.Integral.SieveSystem
public import Lib.General.Groups.BesselGroups
public import Lib.General.Measure.IntegralOperators

/-!
# Sieve systems over places: a constructor, the decay and the head weights

An abstract sieve. A system `TauCeti.SieveSystem` over a ring `C` with a measure (a place, or a
product of places) consists of forms `J i p q`, `i ≤ n + 1`, on pairs of sequences ("heads"), each
but the last the integral of the next one over a common entry, with bounds `En`, `Λ`, `β`. Tau Ceti
proves that finite products of systems are systems, and that sums of the forms over finite families
of heads are integrable, nonnegative and lower semicontinuous.

* `New.sieveSystem_of_integrable_and_integral_update`: a system from the descent proved in one
  piece, with and without a twist.
* `New.dampedPower`, `New.headWeight`: the decay in the frequency and the weights `Λ` of the heads
  at the real places.

## Relation to the literature

See `New.Spanning.MainTerm.GlobalSieve` for related work.
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Function Matrix ComplexOrder

namespace New

/-- The gain at the ratio `r`: the function `r ^ k * min 1 r ^ 6`. -/
def dampedPower (k : ℕ) (r : ℝ) : ℝ := r ^ k * min 1 r ^ 6

/-- The weight of a head `p` (with entries in `ℂˣ`) of length `i` at a real place. It is zero unless
the partial products `δ = p 0 * ⋯ * p l`, `l < i`, have modulus at most `R`, and then it is the
product of the numbers `max 1 ‖δ‖⁻¹ ^ K`. -/
def headWeight (R : ℝ) (K i : ℕ) (p : ℕ → ℂˣ) : ℝ :=
  ∏ l ∈ range i,
    let δ : ℂ := ∏ a ∈ range (l + 1), (p a : ℂ)
    if ‖δ‖ ≤ R then max 1 ‖δ‖⁻¹ ^ K else 0

lemma headWeight_nonneg (R : ℝ) (K i : ℕ) (p : ℕ → ℂˣ) : 0 ≤ headWeight R K i p :=
  prod_nonneg fun _ _ ↦ ite_nonneg (by positivity) le_rfl

variable {C U : Type} [CommRing C] [MeasureSpace C] [TopologicalSpace U]
  {u : C → U} {ι : U → C} {n : ℕ} {J : ℕ → (ℕ → U) → (ℕ → U) → ℂ} {ψ : C → ℂ} {En : ℝ}
  {Λ : ℕ → (ℕ → U) → ℝ} {β : C → ℝ}

/-- The axioms `TauCeti.SieveSystem` of the sieve, with the descent proved in one piece: for
`i ≤ n`, give both heads the entry `u c` at position `i`. Then `ψ (ξ * c)` times the form
`J (i + 1)` is integrable in `c`; its integral is `J i p q` if `ξ = 0`, and has modulus at most
`β ξ * (Λ i p * Λ i q)` if `ξ` is a unit. The other conditions are those of
`TauCeti.SieveSystem`. -/
lemma sieveSystem_of_integrable_and_integral_update (psi_zero : ψ 0 = 1)
    (integrable_and_integral_update : ∀ (i : ℕ) (p q : ℕ → U) (ξ : C), i ≤ n →
      let f (c : C) : ℂ := ψ (ξ * c) * J (i + 1) (update p i (u c)) (update q i (u c))
      Integrable f ∧
      (ξ = 0 → ∫ c : C, f c = J i p q) ∧
      (IsUnit ξ → ‖∫ c : C, f c‖ ≤ β ξ * (Λ i p * Λ i q)))
    (posSemidef : ∀ {κ : Type} [Fintype κ] (a : κ → ℕ → U) (t : U), (∀ k, a k n = t) →
      (Matrix.of fun k l : κ ↦ J (n + 1) (a k) (a l)).PosSemidef)
    (continuous : Continuous (J (n + 1)).uncurry) (norm_bot_le : ∀ p q : ℕ → U, ‖J 0 p q‖ ≤ En)
    (norm_le_of_isUnit_sub : ∀ (i : ℕ), i < n → ∀ p q : ℕ → U, IsUnit (ι (p i) - ι (q i)) →
      ‖J (i + 1) p q‖ ≤ β (ι (p i) - ι (q i)) * (Λ (i + 1) p * Λ (i + 1) q)) :
    TauCeti.SieveSystem u ι n J ψ En Λ β where
  psi_zero := psi_zero
  integrable_mul_update i hi p q ξ := (integrable_and_integral_update i p q ξ hi).1
  integral_update i hi p q := by
    simpa only [zero_mul, psi_zero, one_mul] using (integrable_and_integral_update i p q 0 hi).2.1 rfl
  norm_integral_mul_update_le i hi p q _ hξ := (integrable_and_integral_update i p q _ hi).2.2 hξ
  posSemidef := posSemidef
  continuous := continuous
  norm_bot_le := norm_bot_le
  norm_le_of_isUnit_sub := norm_le_of_isUnit_sub

end New

end
