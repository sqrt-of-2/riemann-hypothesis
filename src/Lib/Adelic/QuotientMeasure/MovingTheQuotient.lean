module

public import Lib.Adelic.QuotientMeasure.Basic

/-!
# Moving a quotient from one variable to another

Let `Λ → R` be a homomorphism from a countable group to a subgroup `R` of a group `G`, and let `F`
on `R × G` be invariant under the diagonal action of `Λ`. The integral of `F` over
`Λ \ (R × G)` may be computed as an integral over `R × (Λ \ G)` or over `(Λ \ R) × G`; this is
Tau Ceti's `MeasureTheory.integral_cutoff_swap`. This file gives the integrability of the functions
`(s, x) ↦ a s * e (g * s⁻¹ * x)` to which it is applied.

## Relation to the literature

A consequence of a known result: the integral over a quotient does not depend on the cutoff. See
`Lib.Adelic.QuotientMeasure.Basic`.
-/

@[expose] public section

open MeasureTheory Measure

namespace New

/-- If `a` is integrable on a subgroup `R` of `G` and `e` is integrable on `G` for a left invariant
measure, then `(s, x) ↦ a s * e (g * s⁻¹ * x)` is integrable on `R × G`. -/
lemma integrable_mul_comp_inv_mul {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] {R : Subgroup G} {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {ν : Measure R} [SFinite ν] {a : R → ℂ} (ha : Integrable a ν) {e : G → ℂ}
    (he : Integrable e μ) (g : G) :
    Integrable (fun p : R × G ↦ a p.1 * e (g * (p.1 : G)⁻¹ * p.2)) (ν.prod μ) := by
  -- The shear `(s, x) ↦ (s, g * s⁻¹ * x)` preserves the product measure.
  have h_shear : MeasurePreserving (fun p : R × G ↦ (p.1, g * (p.1 : G)⁻¹ * p.2))
      (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun (s : R) (x : G) ↦ g * (s : G)⁻¹ * x)
      (by fun_prop) (.of_forall fun s ↦ map_mul_left_eq_self μ (g * (s : G)⁻¹))
  exact h_shear.integrable_comp_of_integrable (ha.mul_prod he)

end New
