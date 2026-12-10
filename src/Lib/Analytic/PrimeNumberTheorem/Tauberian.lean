module

import TauCeti.Analysis.Complex.Taylor.RapidDecay
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Probability.Distributions.Gamma.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Probability.Distributions.Gamma
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.HalfPlane
public import Lib.Speed
import Lib.Analytic.EntireLFunction

/-!
# A Tauberian theorem with a power of the logarithm

Let `R` be measurable and Lipschitz on `v ≥ 0`, and let its transform `∫₀^∞ R(v) e^{(1 - s) v} dv`
be `(F s - F 1) / (s - 1)` in `re s > 2`. Suppose that for all large `l` the function `F` is
holomorphic and at most `l ^ A` on `re s ≥ 1 - l ^ (-A)`, `|s| ≤ e ^ l`. Then `R(v) = O(v ^ (-B))`
for every `B`. The theorem is meant for the remainder in the prime number theorem for a sum over
prime powers with weights that vanish at the cutoff `x`: at `x = e ^ v` it is Lipschitz in `v`.

The proof reads one Taylor coefficient of the transform at a far point `1 + H` in two ways. It is a
mean of `R` against a Gamma density that is concentrated at the given point `u`, hence close to
`R(u)`; and it is small by Cauchy's estimate on a disc that reaches left of the line `re s = 1`
(`TauCeti.eventually_norm_normalized_iteratedDeriv_dslope_le_inv_pow`).

## Relation to the literature

Known result: the passage from a zero-free region to the error term of the prime number theorem.
Source: Montgomery and Vaughan, Multiplicative Number Theory I, 2007, Section 6.2, where a contour
integral is used in place of the Taylor coefficient.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology

open scoped Nat Real

namespace New

/-- Differentiation under the integral sign. Let `R` be measurable with `|R v| ≤ C e^v` for
`v ≥ 0`, and let `Φ s` be its transform `∫₀^∞ R(v) e^{(1 - s) v} dv` in `re s > 2`. Then, for such
`s`, the function `(-v)^k R(v) e^{(1 - s) v}` is integrable on `(0, ∞)`, and its integral is the
`k`-th derivative of `Φ` at `s`. -/
lemma iteratedDeriv_transform {R : ℝ → ℝ} {C : ℝ} {Φ : ℂ → ℂ} (hR : Measurable R)
    (R_le : ∀ v : ℝ, 0 ≤ v → |R v| ≤ C * rexp v)
    (Φ_eq : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v)) (k : ℕ) (s : ℂ)
    (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ (-v) ^ k * R v * cexp ((1 - s) * v)) (Ioi 0) ∧
      iteratedDeriv k Φ s = ∫ v in Ioi (0 : ℝ), (-v) ^ k * R v * cexp ((1 - s) * v) := by
  have h_integrand (z : ℂ) (v : ℝ) :
      cexp (-z * v) • ((R v * Real.exp v : ℝ) : ℂ) = R v * cexp ((1 - z) * v) := by
    push_cast
    rw [smul_eq_mul, show (1 - z) * v = -z * v + v by ring, Complex.exp_add]
    ring
  have h_transform : ∀ᶠ z in 𝓝 s,
      TauCeti.HasLaplace (fun v ↦ ((R v * Real.exp v : ℝ) : ℂ)) z (Φ z) := by
    filter_upwards [(isOpen_re_gt _).mem_nhds hs] with z hz
    rw [TauCeti.hasLaplace_iff]
    simp only [h_integrand]
    exact ⟨integrableOn_laplace_of_abs_le hR R_le hz, (Φ_eq z hz).symm⟩
  have h_weighted (v : ℝ) :
      cexp (-s * v) • ((-(v : ℂ)) ^ k • ((R v * Real.exp v : ℝ) : ℂ)) =
        (-v : ℂ) ^ k * R v * cexp ((1 - s) * v) := by
    rw [smul_comm, h_integrand, smul_eq_mul, mul_assoc]
  obtain ⟨h_int, h_eq⟩ :=
    TauCeti.hasLaplace_iff.mp (TauCeti.hasLaplace_neg_pow_smul_iteratedDeriv h_transform k)
  simp only [h_weighted] at h_int h_eq
  exact ⟨h_int, h_eq.symm⟩

variable {R : ℝ → ℝ} {F Φ : ℂ → ℂ} {C L : ℝ}

/-- If `|R v - R u| ≤ L (v - u)` for all steps `0 ≤ u ≤ v ≤ u + 1`, then `R` is Lipschitz with
constant `L` on `[0, ∞)`. -/
lemma abs_sub_le_of_unit_steps
    (h_step_le : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u)) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : |R v - R u| ≤ L * |v - u| := by
  have hL : 0 ≤ L := by
    simpa using (abs_nonneg _).trans (h_step_le 0 1 le_rfl zero_le_one (by simp))
  have h_lip : LipschitzOnWith (NNReal.mk L hL) R (Ici (0 : ℝ)) := by
    refine (convex_Ici _).lipschitzOnWith_of_locally_dist_le fun x hx ↦ ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x zero_lt_one),
      self_mem_nhdsWithin] with y hy hy0
    simp only [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_mk]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact h_step_le x y hx hxy (by linarith [hy.2])
    · rw [abs_sub_comm (R y), abs_sub_comm y, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h_step_le y x hy0 hyx (by linarith [hy.1])
  simpa only [Real.dist_eq, NNReal.coe_mk] using h_lip.dist_le_mul v hv u hu

/-- The mean absolute deviation is at most the standard deviation. -/
private lemma integral_abs_sub_mean_le_stdDev {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ x, |X x - ∫ t, X t ∂μ| ∂μ) ≤ √(variance X μ) := by
  let Y := fun x ↦ X x - ∫ t, X t ∂μ
  have hY : MemLp Y 2 μ := hX.sub (memLp_const _)
  have h := variance_nonneg (fun x ↦ ‖Y x‖) μ
  rw [variance_eq_sub hY.norm] at h
  apply Real.le_sqrt_of_sq_le
  rw [variance_eq_integral hX.aemeasurable]
  simpa [Y, Real.norm_eq_abs] using sub_nonneg.mp h

/-- Suppose `Φ s = ∫₀^∞ R(v) e^{(1 - s) v} dv` for `re s > 2`, where `R` is measurable and
`|R(v)| ≤ C e^v` for `v ≥ 0`. For `H > 1`, the coefficient `(-H)^k H Φ⁽ᵏ⁾(1 + H) / k!` is
the expectation of `R` under the Gamma law of shape `k + 1` and rate `H`. -/
lemma taylorCoeff_transform_eq_integral_gammaMeasure {H : ℝ} (hR : Measurable R)
    (R_le : ∀ v : ℝ, 0 ≤ v → |R v| ≤ C * rexp v)
    (Φ_eq : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v))
    (hH : 1 < H) (k : ℕ) :
    (-H) ^ k * H / k ! * iteratedDeriv k Φ (1 + H) = (∫ v, R v ∂gammaMeasure (k + 1) H : ℝ) := by
  obtain ⟨_, h_deriv⟩ := iteratedDeriv_transform hR R_le Φ_eq k (1 + H)
    (by simpa using (by linarith : 2 < 1 + H))
  rw [h_deriv, TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi
    (by positivity) (by positivity), ← integral_complex_ofReal, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast, ← Nat.cast_succ,
    Real.rpow_natCast, pow_succ]
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_exp]
  have hsign : (-(H : ℂ)) ^ k * (-(v : ℂ)) ^ k = (H : ℂ) ^ k * (v : ℂ) ^ k := by simp [← mul_pow]
  simp only [sub_add_cancel_left, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul]
  linear_combination (H / k ! * (R v : ℂ) * cexp (-(H * v : ℂ))) * hsign

/-- Let `R` be measurable and `L`-Lipschitz on `[0, ∞)`, with transform
`Φ s = ∫₀^∞ R(v) e^{(1 - s) v} dv` for `re s > 2`. For `u > 0` and `H = (k + 1) / u > 1`,
`(-H)^k H Φ⁽ᵏ⁾(1 + H) / k!` differs from `R(u)` by at most `L u / √(k + 1)`, the Lipschitz
constant times the standard deviation of the Gamma law. -/
lemma norm_taylorCoeff_transform_sub_le_of_lipschitz (hR : Measurable R)
    (h_lip : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → |R y - R x| ≤ L * |y - x|)
    (Φ_eq : ∀ s : ℂ, 2 < s.re → Φ s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v))
    {u H : ℝ} {k : ℕ} (hu : 0 < u) (H_eq : H = (k + 1) / u) (hH : 1 < H) :
    ‖(-H) ^ k * H / k ! * iteratedDeriv k Φ (1 + H) - R u‖ ≤ L * (u / √(k + 1)) := by
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (h_lip 0 le_rfl 1 zero_le_one)
  have R_le (v : ℝ) (hv : 0 ≤ v) : |R v| ≤ (|R 0| + L) * rexp v := by
    have h_sub : |R v - R 0| ≤ L * v := by simpa [abs_of_nonneg hv] using h_lip 0 le_rfl v hv
    nlinarith [abs_sub_abs_le_abs_sub (R v) (R 0), Real.add_one_le_exp v, abs_nonneg (R 0)]
  let P := gammaMeasure ((k : ℝ) + 1) H
  have hshape : 0 < (k : ℝ) + 1 := by positivity
  have hrate : 0 < H := one_pos.trans hH
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_gammaMeasure hshape hrate
  have hX : MemLp id 2 P := TauCeti.Probability.memLp_id_gammaMeasure hshape hrate
  have hmean : ∫ v, v ∂P = u := by
    rw [TauCeti.Probability.integral_id_gammaMeasure hshape hrate, H_eq,
      div_div_cancel₀ (by positivity)]
  have hvar : variance id P = (u / √(k + 1 : ℝ)) ^ 2 := by
    rw [TauCeti.Probability.variance_id_gammaMeasure hshape hrate, H_eq]
    simp only [div_pow, Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) + 1)]
    field
  have habs : Integrable (fun v ↦ L * |v - u|) P := by
    simpa [Real.norm_eq_abs] using
      ((hX.sub (memLp_const u)).norm.integrable (by norm_num)).const_mul L
  have hbound : ∀ᵐ v ∂P, ‖R v - R u‖ ≤ L * |v - u| := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (k + 1) H] with v hv
    exact h_lip u hu.le v hv.le
  have hsub := habs.mono' (show AEStronglyMeasurable (fun v ↦ R v - R u) P by fun_prop) hbound
  -- Center the integrand before applying the Lipschitz bound.
  have hcent := integral_add hsub (integrable_const (R u))
  simp only [sub_add_cancel, integral_const, probReal_univ, one_smul] at hcent
  rw [taylorCoeff_transform_eq_integral_gammaMeasure hR R_le Φ_eq hH k, ← ofReal_sub, norm_real]
  change ‖(∫ v, R v ∂P) - R u‖ ≤ _
  rw [sub_eq_of_eq_add hcent]
  calc ‖∫ v, R v - R u ∂P‖ ≤ ∫ v, L * |v - u| ∂P := norm_integral_le_of_norm_le habs hbound
    _ ≤ L * (u / √(k + 1)) := by
      rw [integral_const_mul]
      gcongr
      simpa [id_eq, hmean, hvar, Real.sqrt_sq (by positivity : 0 ≤ u / √(k + 1 : ℝ))]
        using integral_abs_sub_mean_le_stdDev P hX

/-- **Tauberian theorem.** Let `R` be measurable and Lipschitz on `v ≥ 0` (it suffices to test steps
of length at most `1`), with transform `∫₀^∞ R(v) e^{(1 - s) v} dv = (F s - F 1) / (s - 1)` in
`re s > 2`. Suppose that for all large `l` the function `F` is holomorphic and at most `l ^ A` on
`re s ≥ 1 - l ^ (-A)`, `|s| ≤ e ^ l`. Then `|R(u)| ≤ u ^ (-B)` for every `B` and all large `u`. -/
theorem eventually_abs_le_inv_pow_of_transform (hR : Measurable R)
    (h_lip : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u))
    (h_transform : ∀ s : ℂ, 2 < s.re →
      (F s - F 1) / (s - 1) = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v)) {A : ℕ}
    (hF : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ rexp l →
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ A) (B : ℕ) :
    ∀ᶠ u : ℝ in atTop, |R u| ≤ 1 / u ^ B := by
  have hL : 0 ≤ L := by simpa using (abs_nonneg _).trans (h_lip 0 1 le_rfl zero_le_one (by simp))
  have Φ_eq (s : ℂ) (hs : 2 < s.re) :
      dslope F 1 s = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v) := by
    have hs_ne : s ≠ 1 := fun h ↦ by norm_num [h] at hs
    rw [← h_transform s hs, dslope_of_ne _ hs_ne, slope_def_field]
  -- Compare `R u` with one normalised Taylor coefficient of `dslope F 1` at a point `1 + H`: the
  -- two differ by `O(u ^ (-(B + 1)))`, and Cauchy's estimate on a disc reaching left of `re s = 1`
  -- makes the coefficient as small.
  filter_upwards [TauCeti.eventually_norm_normalized_iteratedDeriv_dslope_le_inv_pow hF (2 * B + 3)
    (B + 1), eventually_ge_atTop (L + 8)] with u h_cauchy hu_large
  -- Take `k + 1 ≈ u ^ (2 B + 4)` and `H = (k + 1) / u`, so that the Gamma density has mean `u` and
  -- standard deviation `u / √(k + 1) ≤ u ^ (-(B + 1))`.
  have hu_one : 1 ≤ u := by linarith
  have hu_pos : 0 < u := one_pos.trans_le hu_one
  let k : ℕ := ⌊u ^ (2 * B + 4)⌋₊
  have hk_ge : u ^ (2 * B + 4) ≤ k + 1 := (Nat.lt_floor_add_one _).le
  let H : ℝ := (k + 1) / u
  have hH_gt : 1 < H :=
    (one_lt_div hu_pos).2 ((lt_self_pow₀ (by linarith) (by omega)).trans_le hk_ge)
  let coeff : ℂ := (-H) ^ k * H / k ! * iteratedDeriv k (dslope F 1) (1 + H)
  have h_close : ‖coeff - R u‖ ≤ L / u ^ (B + 1) := by
    refine (norm_taylorCoeff_transform_sub_le_of_lipschitz hR
      (fun x hx y hy ↦ abs_sub_le_of_unit_steps h_lip hx hy) Φ_eq hu_pos rfl hH_gt).trans ?_
    grw [← hk_ge, show 2 * B + 4 = (B + 2) * 2 by omega, pow_mul, Real.sqrt_sq (by positivity)]
    exact le_of_eq (by field)
  have h_small : ‖coeff‖ ≤ 1 / u ^ (B + 1) := by
    rw [one_div]
    exact h_cauchy
  calc |R u| = ‖coeff - (coeff - R u)‖ := by simp
    _ ≤ 1 / u ^ (B + 1) + L / u ^ (B + 1) := norm_sub_le_of_le h_small h_close
    _ = (1 + L) / u / u ^ B := by field
    _ ≤ 1 / u ^ B := by grw [(div_le_one hu_pos).2 (by linarith : 1 + L ≤ u)]

end New
