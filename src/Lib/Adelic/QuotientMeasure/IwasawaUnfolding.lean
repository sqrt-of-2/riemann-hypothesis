module

import TauCeti.MeasureTheory.Group.OrbitCutoff.Iwasawa
import TauCeti.MeasureTheory.Group.OrbitCutoff.OrbitSum
public import Lib.Adelic.QuotientMeasure.Basic

/-!
# Unfolding over orbits and integration in Iwasawa coordinates

This file proves integration formulas on a quotient `Γ \ G` by a discrete subgroup `Γ`. An integral
over `Γ \ G` of a sum over translates is unfolded to an integral over the quotient by the subgroup
that keeps a block, in particular by the stabiliser of a point. Integrals of functions invariant
under a closed subgroup `N` are then written in Iwasawa coordinates `G = N · i(M) · K`.

* `Γ.quotMeasure μ`: the measure on `G` that integrates left `Γ`-invariant functions over `Γ \ G`.
* `N.FixesLeft F`: `F (γ * g) = F g` for all `γ ∈ N` and `g ∈ G`.

## Main definitions and results

* `New.integral_tsum_block`: the integral over `Γ \ G` of the sum over all
  translates of a block `C` is the integral over `S \ G` of the sum over `C`, where `S` is the
  group that keeps `C`. The theorem also gives integrability and termwise integration.
* `New.integral_tsum_orbit_eq_integral_stabilizer`: the case of one orbit, with `S` the image of the
  stabiliser of a point.
* `New.integral_quotMeasure_iwasawa`: the integral over `Γ \ G` of a function `F` invariant under
  `N` and `Γ` is a nonzero constant times the integral of `w m * F (i m * k)`, where conjugation by
  `i m` scales the Haar measure of `N` by `w m`.

The proofs are Tau Ceti's (`Subgroup.integral_tsum_block`,
`MeasureTheory.exists_integral_cutoffMeasure_iwasawa`); the statements here take the acting group
through an injective homomorphism and complex-valued functions.

## Relation to the literature

Known result: The unfolding trick and the integration formula in Iwasawa coordinates on a quotient
by a discrete subgroup. Weil's formula for invariant integration on a quotient is in
`Lib.Adelic.QuotientMeasure.Basic`.
-/

@[expose] public section

/-!
## Unfolding a sum over an orbit

The unfolding trick for sums over a countable set `Y` with an action of a group `Λ`, which `i`
identifies with a discrete subgroup `Γ` of `G`. The summands `k y : G → ℂ` are measurable and
equivariant: `k (γ • y) (i γ * x) = k y x`.
-/

section OrbitUnfolding

open MeasureTheory Measure MulAction ProbabilityTheory ENNReal Set

variable {Λ G Y : Type*} [Group Λ] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [MulAction Λ Y] [Countable Y] {i : Λ →* G}

omit [Group G] [TopologicalSpace G] in
/-- If the `k y` are almost everywhere strongly measurable and `∑ ‖k y‖` has finite integral, then
the integrals of the `k y` sum to the integral of `∑ k y`. -/
lemma New.hasSum_integral_of_lintegral_tsum_lt_top {k : Y → G → ℂ} {ν : Measure G}
    (h_fin : ∫⁻ x : G, ∑' y : Y, ‖k y x‖ₑ ∂ν < ∞)
    (h_meas : ∀ y : Y, AEStronglyMeasurable (k y) ν := by fun_prop) :
    HasSum (fun y : Y ↦ ∫ x : G, k y x ∂ν) (∫ x : G, ∑' y : Y, k y x ∂ν) := by
  rw [lintegral_tsum (by fun_prop)] at h_fin
  rw [integral_tsum h_meas h_fin.ne]
  have h_le : ∑' y : Y, ‖∫ x, k y x ∂ν‖ₑ ≤ ∑' y : Y, ∫⁻ x, ‖k y x‖ₑ ∂ν :=
    tsum_le_tsum fun y ↦ eNorm_integral_le_lintegral_eNorm (k y)
  exact (Summable.of_eNorm (h_le.trans_lt h_fin).ne).hasSum

/-- Transport the action, the description of the block and the equivariance of the summands
along the isomorphism from `Λ` to its image. -/
private lemma New.exists_range_action_on_block {G Λ Y V : Type*} [Group G] [Group Λ]
    [MulAction Λ Y] {i : Λ →* G} (hi : Function.Injective i) {S : Subgroup G} {C D : Set Y}
    (hC : ∀ γ : Λ, ∀ y ∈ C, γ • y ∈ C ↔ i γ ∈ S)
    (hD : ∀ y : Y, y ∈ D ↔ ∃ γ : Λ, γ • y ∈ C) {k : Y → G → V}
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x) :
    ∃ action : MulAction i.range Y, letI := action
      (∀ γ : i.range, ∀ y ∈ C, γ • y ∈ C ↔ (γ : G) ∈ S) ∧
      (∀ y : Y, y ∈ D ↔ ∃ γ : i.range, γ • y ∈ C) ∧
      (∀ (γ : i.range) (y : Y) (x : G), k (γ • y) ((γ : G) * x) = k y x) := by
  let e := MonoidHom.ofInjective hi
  refine ⟨MulAction.compHom Y e.symm.toMonoidHom, ?_, ?_, ?_⟩
  · intro γ y hy
    change e.symm γ • y ∈ C ↔ (γ : G) ∈ S
    simpa only [e, MonoidHom.apply_ofInjective_symm] using hC (e.symm γ) y hy
  · intro y
    rw [hD]
    exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨e γ, (show e.symm (e γ) • y ∈ C by simpa using hγ)⟩,
      fun ⟨γ, hγ⟩ ↦ ⟨e.symm γ, hγ⟩⟩
  · intro γ y x
    change k (e.symm γ • y) ((γ : G) * x) = k y x
    simpa only [e, MonoidHom.apply_ofInjective_symm] using hk (e.symm γ) y x

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [BorelSpace G]

/-- Unfolding of a sum over the translates of a block. The group `Λ` acts on `Y` and `i` maps it
isomorphically onto the discrete subgroup `Γ` of `G`; the terms are measurable and satisfy
`k (γ • y) (i γ * x) = k y x`. The block `C ⊆ Y` is such that `γ` carries a point of `C` into `C`
exactly when `i γ` lies in `S ≤ Γ`, and `D` is the union of the translates of `C`. Suppose that
`∑_D ‖k y‖` has finite integral over `Γ \ G` or that `∑_C ‖k y‖` has finite integral over `S \ G`.
Then `∑_C k y` is integrable over `S \ G`. Its integral equals the integral of `∑_D k y` over
`Γ \ G`. It also equals the sum over `D` of the integrals of `k y` against the measure of `Γ \ G`.
-/
lemma New.integral_tsum_block (hi : Function.Injective i) {Γ S : Subgroup G}
    [DiscreteTopology Γ] (hΓ : i.range = Γ) {μ : Measure G} [IsHaarMeasure μ] {C D : Set Y}
    (hS : S ≤ Γ) (hC : ∀ γ : Λ, ∀ y ∈ C, γ • y ∈ C ↔ i γ ∈ S)
    (hD : ∀ y : Y, y ∈ D ↔ ∃ γ : Λ, γ • y ∈ C) {k : Y → G → ℂ} (hk_meas : ∀ y : Y, Measurable (k y))
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x)
    (h_fin : ∫⁻ x : G, ∑' y : D, ‖k y x‖ₑ ∂Γ.quotMeasure μ < ∞ ∨
      ∫⁻ x : G, ∑' y : C, ‖k y x‖ₑ ∂S.quotMeasure μ < ∞) :
    Integrable (fun x : G ↦ ∑' y : C, k y x) (S.quotMeasure μ) ∧
    ∫ x : G, ∑' y : D, k y x ∂Γ.quotMeasure μ = ∫ x : G, ∑' y : C, k y x ∂S.quotMeasure μ ∧
    ∑' y : D, ∫ x : G, k y x ∂Γ.quotMeasure μ = ∫ x : G, ∑' y : C, k y x ∂S.quotMeasure μ := by
  subst Γ
  obtain ⟨action, hC, hD, hk⟩ := exists_range_action_on_block hi hC hD hk
  obtain ⟨hD_fin, _, _, hC_int, h_eq⟩ := Subgroup.integral_tsum_block hS hC hD hk_meas hk h_fin
  exact ⟨hC_int, h_eq, (hasSum_integral_of_lintegral_tsum_lt_top hD_fin
    (fun y : D ↦ (hk_meas y).aestronglyMeasurable)).tsum_eq.trans h_eq⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [Countable Y] in
/-- If `k (γ • y) (i γ * x) = k y x`, then the term `k y` is invariant on the left under the image
`S` of the stabiliser of `y`. -/
lemma New.fixesLeft_map_stabilizer {S : Subgroup G} {k : Y → G → ℂ}
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x)
    {y : Y} (h_stab : (stabilizer Λ y).map i = S) : S.FixesLeft (k y) := by
  subst h_stab
  rintro _ ⟨γ, hγ, rfl⟩ x
  rw [← hk γ y x, mem_stabilizer_iff.1 hγ]

/-- Unfolding of a sum over an orbit. Let `i` be injective with discrete range `Γ`, let the terms
`k z` be measurable and equivariant, and let `S` be the image under `i` of the stabiliser of `y`.
Suppose that the sum of the `‖k z‖` over the orbit of `y` has finite integral over `Γ \ G`, or that
`k y` is integrable over `S \ G`. Then `k y` is integrable over `S \ G`, and its integral equals the
integral over `Γ \ G` of the sum of the `k z` over the orbit, and also the sum of their
integrals. -/
lemma New.integral_tsum_orbit_eq_integral_stabilizer (hi : Function.Injective i)
    [DiscreteTopology i.range] {μ : Measure G} [IsHaarMeasure μ]
    {k : Y → G → ℂ} (hk_meas : ∀ y : Y, Measurable (k y))
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x) {y : Y}
    (h_fin : ∫⁻ x : G, ∑' z : orbit Λ y, ‖k z x‖ₑ ∂i.range.quotMeasure μ < ∞ ∨
      Integrable (k y) (((stabilizer Λ y).map i).quotMeasure μ)) :
    Integrable (k y) (((stabilizer Λ y).map i).quotMeasure μ) ∧
    ∫ x : G, ∑' z : orbit Λ y, k z x ∂i.range.quotMeasure μ =
      ∫ x : G, k y x ∂((stabilizer Λ y).map i).quotMeasure μ ∧
    ∑' z : orbit Λ y, ∫ x : G, k z x ∂i.range.quotMeasure μ =
      ∫ x : G, k y x ∂((stabilizer Λ y).map i).quotMeasure μ := by
  -- The case `C = {y}` of `integral_tsum_block`: the orbit is the union of the translates of `{y}`.
  have hC : ∀ γ : Λ, ∀ z ∈ ({y} : Set Y), γ • z ∈ ({y} : Set Y) ↔ i γ ∈ (stabilizer Λ y).map i := by
    simp [Subgroup.mem_map_iff_mem hi]
  have hD (z : Y) : z ∈ orbit Λ y ↔ ∃ γ : Λ, γ • z ∈ ({y} : Set Y) := by
    simp [mem_orbit_symm (a₁ := z), mem_orbit_iff]
  have h_block : ∫⁻ x, ∑' z : orbit Λ y, ‖k z x‖ₑ ∂i.range.quotMeasure μ < ∞ ∨
      ∫⁻ x, ∑' z : ({y} : Set Y), ‖k z x‖ₑ ∂((stabilizer Λ y).map i).quotMeasure μ < ∞ :=
    h_fin.imp_right fun h_int ↦ by simpa [HasFiniteIntegral] using h_int.hasFiniteIntegral
  simpa using integral_tsum_block hi rfl ((stabilizer Λ y).map_le_range i) hC hD hk_meas hk h_block

/-- Unfolding of a sum over an orbit, with the subgroups and the orbit given by equations: `Γ` is
the discrete range of the injective map `i`, `S` the image of the stabiliser of `y`, and `D` the
orbit of `y`. Here `Γ.quotMeasure μ` is the measure on `G` that computes integrals over `Γ \ G`: the
Haar measure `μ` weighted by a cutoff for `Γ`, and likewise for `S`. The terms `k z` are measurable
and equivariant. Suppose that `∑ ‖k z‖`, over all `z : Y`, has finite integral over `Γ \ G` or that
`k y` is integrable over `S \ G`. Then `k y` is integrable over `S \ G`, and its integral equals the
integral of `∑_D k z` over `Γ \ G` and also the sum over `D` of the integrals of `k z` against
`Γ.quotMeasure μ`. -/
lemma New.integral_tsum_orbit_of_lt_top_or_integrable (hi : Function.Injective i) {Γ S : Subgroup G}
    [DiscreteTopology Γ] (hΓ : i.range = Γ) {μ : Measure G} [IsHaarMeasure μ] {D : Set Y}
    {k : Y → G → ℂ} (hk_meas : ∀ y : Y, Measurable (k y))
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x)
    {y : Y} (h_stab : (stabilizer Λ y).map i = S) (h_orbit : ∀ z : Y, z ∈ D ↔ y ∈ orbit Λ z)
    (h_fin : ∫⁻ x : G, ∑' z : Y, ‖k z x‖ₑ ∂Γ.quotMeasure μ < ∞ ∨
      Integrable (k y) (S.quotMeasure μ)) :
    Integrable (k y) (S.quotMeasure μ) ∧
    ∫ x : G, ∑' z : D, k z x ∂Γ.quotMeasure μ = ∫ x : G, k y x ∂S.quotMeasure μ ∧
    ∑' z : D, ∫ x : G, k z x ∂Γ.quotMeasure μ = ∫ x : G, k y x ∂S.quotMeasure μ := by
  obtain rfl : D = orbit Λ y := Set.ext fun z ↦ (h_orbit z).trans mem_orbit_symm
  subst hΓ h_stab
  -- The sum over the orbit is at most the sum over all of `Y`.
  exact integral_tsum_orbit_eq_integral_stabilizer hi hk_meas hk <| h_fin.imp_left <|
    (lintegral_mono fun x ↦ tsum_comp_le_tsum_of_injective Subtype.val_injective _).trans_lt

/-- Left invariance of `k y` and unfolding over the orbit `D` of `y`, as one statement. Here `i`
maps `Λ` isomorphically onto the discrete subgroup `Γ`, `S` is the image under `i` of the stabiliser
of `y`, and the `k z` are measurable and equivariant. The conclusion has two parts. The first says
that `k y` is left `S`-invariant (`S.FixesLeft (k y)`). The second is the implication proved in
`integral_tsum_orbit_of_lt_top_or_integrable`: if `∑ ‖k z‖` has finite integral over `Γ \ G` or
`k y` is integrable over `S \ G`, then `k y` is integrable over `S \ G`, and its integral equals
both the integral of `∑_D k z` over `Γ \ G` and the sum over `D` of the integrals of the `k z`. -/
lemma New.integral_tsum_orbit (hi : Function.Injective i) {Γ S : Subgroup G}
    [DiscreteTopology Γ] (hΓ : i.range = Γ) {μ : Measure G} [IsHaarMeasure μ] {D : Set Y}
    {k : Y → G → ℂ} (hk_meas : ∀ y : Y, Measurable (k y))
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x)
    {y : Y} (h_stab : (stabilizer Λ y).map i = S) (h_orbit : ∀ z : Y, z ∈ D ↔ y ∈ orbit Λ z) :
    S.FixesLeft (k y) ∧
    ((∫⁻ x : G, ∑' z : Y, ‖k z x‖ₑ ∂Γ.quotMeasure μ < ∞ ∨ Integrable (k y) (S.quotMeasure μ)) →
      Integrable (k y) (S.quotMeasure μ) ∧
      ∫ x : G, ∑' z : D, k z x ∂Γ.quotMeasure μ = ∫ x : G, k y x ∂S.quotMeasure μ ∧
      ∑' z : D, ∫ x : G, k z x ∂Γ.quotMeasure μ = ∫ x : G, k y x ∂S.quotMeasure μ) :=
  ⟨fixesLeft_map_stabilizer hk h_stab,
    integral_tsum_orbit_of_lt_top_or_integrable hi hΓ hk_meas hk h_stab h_orbit⟩

end OrbitUnfolding

/-!
## Iwasawa integration formula

Integration in Iwasawa coordinates on a unimodular group `G = N · i(M) · K`, with `N` closed, `K`
compact and `i : M →* G` continuous. It is used for constant terms along a unipotent radical `N`.
-/

section IwasawaIntegration

open MeasureTheory Measure

open scoped ENNReal

variable {G M : Type*} [Group G] [Group M] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] [LocallyCompactSpace G] (w : M → ℝ) [MeasurableSpace G] [BorelSpace G]
  [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ]
  (ν : Measure M) [IsHaarMeasure ν]
  {N K Γ : Subgroup G} [IsMulRightInvariant ν] [CompactSpace K]
  (κ : Measure K) [IsHaarMeasure κ]
  {lam : Measure N} [IsHaarMeasure lam] (i : M →* G)

/-- Unfolding in Iwasawa coordinates. Let `μ`, `ν`, `κ`, `lam` be Haar measures on the unimodular
group `G`, the unimodular group `M`, the compact subgroup `K` and the closed subgroup `N`, and let
`i` and `w` be continuous. Suppose that `G = N · i(M) · K`, that conjugation by `i m` multiplies
integrals over `N` by `w m > 0`, and that `i a` lies in `N` only for `a = 1`. Let `δ` be injective,
and let `Γ` be discrete, contain every `i (δ d)` and lie in the union of the `N · i (δ d)⁻¹`, with
`Γ ∩ N` cocompact in `N` (`IsCocompact`: every element of `N` has a left translate by `Γ ∩ N` in a
fixed compact set). Let `α` be a measure on `M` that unfolds to `ν` along `δ`. There is `c ≠ 0` such
that for measurable `F`, left invariant under `N` and `Γ` (`FixesLeft`): if
`(m, k) ↦ w m * F (i m * k)` is integrable for `α × κ`, then `F` is integrable over `Γ \ G` (against
`Γ.quotMeasure μ`), and its integral is `c` times the integral of `w m * F (i m * k)`. -/
lemma New.integral_quotMeasure_iwasawa [PolishSpace M] [LocallyCompactSpace M]
    (hN : IsClosed (N : Set G)) (hw : Continuous w) (hw_pos : ∀ m : M, 0 < w m) (hi : Continuous i)
    (h_dec : ∀ g : G, ∃ n : N, ∃ m : M, ∃ k : K, g = n * i m * k)
    (h_conj : ∀ (m : M) (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = ENNReal.ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    (h_triv : ∀ a : M, i a ∈ N → a = 1) {D : Type*}
    [Countable D] {δ : D → M} (hδ : δ.Injective) (α : Measure M) [SFinite α]
    (hα : ∀ f : M → ℝ≥0∞, Measurable f → ∫⁻ m : M, f m ∂ν = ∫⁻ m : M, ∑' d : D, f (δ d * m) ∂α)
    (hδ_mem : ∀ d : D, i (δ d) ∈ Γ) (hΓ : ∀ g ∈ Γ, ∃ d : D, g * i (δ d) ∈ N) [DiscreteTopology Γ]
    (h_cocpt : (Γ.subgroupOf N).IsCocompact) :
    ∃ c ≠ (0 : ℝ), ∀ F : G → ℂ, Measurable F → N.FixesLeft F → Γ.FixesLeft F →
      Integrable (fun p : M × K ↦ (w p.1 : ℂ) * F (i p.1 * p.2)) (α.prod κ) →
      Integrable F (Γ.quotMeasure μ) ∧
      ∫ g : G, F g ∂Γ.quotMeasure μ = c * ∫ p : M × K, (w p.1 : ℂ) * F (i p.1 * p.2) ∂α.prod κ := by
  -- Tau Ceti asks for a compact `C` with `(Γ ∩ N) C = N`, and writes `w m • F` for `w m * F`.
  obtain ⟨C, hC, hΓC⟩ := h_cocpt.exists_mul_eq_univ
  obtain ⟨c, hc, h_iwa⟩ := exists_integral_cutoffMeasure_iwasawa (E := ℂ) (ν := ν) (κ := κ)
    (lam := lam) μ hN hw.measurable hw_pos hi h_dec h_conj h_triv hδ α hα hδ_mem hΓ hC hΓC
  refine ⟨c, hc, fun F hF hFN hFΓ h_int ↦ ?_⟩
  simp only [← Complex.real_smul] at h_int ⊢
  exact h_iwa F hF hFN hFΓ h_int

end IwasawaIntegration
