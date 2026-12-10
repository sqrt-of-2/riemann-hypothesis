module

public import Mathlib.MeasureTheory.Group.ModularCharacter
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.MeasureTheory.Measure.Count.Basic
import TauCeti.MeasureTheory.Measure.Haar.Unique
import Mathlib.Dynamics.Ergodic.Action.Regular
import Mathlib.Topology.Algebra.ProperAction.Torsor
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf
public import Lib.Speed
public import TauCeti.MeasureTheory.Measure.Count.Topology
import Lib.General.Measure.IdempotentKernel

/-!
# Quotient measures via cutoffs: unfolding, covolume, unimodularity, periodic means

A group `H` with a measure `ν` acts on a measure space `(X, μ)`. Integration over `H \ X` is done on
`X` itself, against `ν.cutoffMeasure μ`: the measure `μ` weighted by an orbit cutoff, a measurable
`β : X → [0, ∞]` with `∫ β (h • x) dν(h) = 1` for every `x` (`MeasureTheory.IsOrbitCutoff`). This
theory is Tau Ceti's (`TauCeti.MeasureTheory.Group.OrbitCutoff`). For a discrete subgroup `Γ` of a
group `G` with counting measure, and a Haar measure `μ` on `G`, `Γ.quotMeasure μ` integrates over
`Γ \ G`, and its total mass is the covolume of `Γ`.

## Main definitions and results

* `Subgroup.quotMeasure`, `AddSubgroup.quotMeasure`: the measure on `G` that integrates over
  `Γ \ G`. An additive subgroup acts through `Multiplicative`, as Tau Ceti states orbit cutoffs for
  multiplicative actions.
* `New.isMulRightInvariant_of_finite_covolume`: a group with a discrete subgroup of finite covolume
  is unimodular.
* `New.isFiniteMeasure_quotMeasure_of_cocompact`: a cocompact discrete subgroup has finite
  covolume.
* `New.quotMean_tsum_eq_integral`: the mean of `x ↦ ∑ γ, F (γ + x)` is `∫ F dμ` divided by the
  covolume.

## Relation to the literature

Known result: Invariant integration on a quotient (Weil's formula), unfolding and unimodularity.
Here the quotient integral is integration against a measurable weight of total mass one on each
orbit, so no orbit space or section is needed to define it; existence is proved for proper actions
and for discrete subgroups. Source: O. Kallenberg, Invariant measures and disintegrations with
applications to Palm and related kernels, Probab. Theory Related Fields 139 (2007) 285-310 (as
cited in D. Gentner, G. Last, Math. Z. 267 (2011), §2); for the classical form, N. Bourbaki,
Intégration VII, 1963.
-/

@[expose] public section

/-!
## The quotient measure

* `Subgroup.IsCocompact`: every element of `G` has a translate by the subgroup in a fixed compact
  set.
-/

section QuotientMeasureDefs

open MeasureTheory Measure

variable {G : Type*} [Group G] (N : Subgroup G)

/-- The subgroup N of G is cocompact: there is a compact C ⊂ G such that every g has a translate
γg in C with γ ∈ N. -/
@[to_additive /-- The additive subgroup N of G is cocompact: there is a compact C ⊂ G such that
every g has a translate γ + g in C with γ ∈ N. -/]
abbrev Subgroup.IsCocompact [TopologicalSpace G] : Prop :=
  ∃ C : Set G, IsCompact C ∧ ∀ g : G, ∃ γ ∈ N, γ * g ∈ C

/-- The function F on G is left invariant under the subgroup N: F(γg) = F(g) for all γ ∈ N and g
∈ G. -/
@[simp]
abbrev Subgroup.FixesLeft {W : Sort*} (F : G → W) : Prop := ∀ γ ∈ N, ∀ g : G, F (γ * g) = F g

namespace New

/-- Shortcut: the `MulAction` instance of a subgroup `N` on its ambient group `G`. -/
@[to_additive]
instance (priority := high) mulActionSubgroupSelf : MulAction N G := inferInstance

/-- Shortcut: the `SMul` instance of a subgroup `N` on its ambient group `G`. -/
@[to_additive]
instance (priority := high) smulSubgroupSelf : SMul N G := inferInstance

/-- The measure on G that computes integrals over N\G, when N with counting measure has an orbit
cutoff (for example when N is discrete) and μ is invariant under N. It is Tau Ceti's
`Subgroup.cutoffMeasure`: μ weighted by an orbit cutoff chosen for the action of N, with counting
measure, on G. By default μ is `volume`. -/
noncomputable abbrev _root_.Subgroup.quotMeasure [MeasurableSpace G]
    (μ : Measure G := by volume_tac) : Measure G :=
  N.cutoffMeasure μ

/-- The measure on G that computes integrals over the quotient of G by the additive subgroup N,
when N with counting measure has an orbit cutoff (for example when N is discrete) and μ is
invariant under N. It is μ weighted by an orbit cutoff chosen for the action of N, with counting
measure, on G; the action is written multiplicatively, through `Multiplicative N`. By default μ is
`volume`. -/
noncomputable abbrev _root_.AddSubgroup.quotMeasure {G : Type*} [AddGroup G] [MeasurableSpace G]
    (N : AddSubgroup G) (μ : Measure G := by volume_tac) : Measure G :=
  (count : Measure (Multiplicative N)).cutoffMeasure μ

end New

end QuotientMeasureDefs

/-!
## Unfolding with the chosen cutoff
-/

section QuotientMeasure

open MeasureTheory Measure

namespace New

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X] [Group H] [MulAction H X]
  [MeasurableInv H] [MeasurableSMul₂ H X] {ν : Measure H} [SFinite (α := H) ν] [ν.IsInvInvariant]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] [HasOrbitCutoff ν X]

@[to_additive]
instance {S : Subgroup H} : MeasurableSMul₂ S X := ⟨.smul (by fun_prop) measurable_snd⟩

/-- Unfold the cutoff measure in the second factor of a product, keeping the first variable
fixed. -/
lemma measurePreserving_prod_cutoffMeasure {Z : Type*} [MeasurableSpace Z] (m : Measure Z)
    [SFinite m] :
    MeasurePreserving (fun p : (Z × X) × H ↦ (p.1.1, p.2 • p.1.2))
      ((m.prod (ν.cutoffMeasure μ)).prod ν) (m.prod μ) :=
  ((MeasurePreserving.id m).prod measurePreserving_cutoffMeasure).comp
    (measurePreserving_prodAssoc m (ν.cutoffMeasure μ) ν)

/-- Let the action of H on X have an orbit cutoff for the inversion invariant measure ν and let
the invariant measure μ be positive on nonempty open sets. An H-stable property that holds almost
everywhere for the quotient measure `ν.cutoffMeasure μ` holds on a dense subset of X. -/
lemma dense_of_ae_cutoffMeasure [TopologicalSpace X] [BorelSpace X] [μ.IsOpenPosMeasure]
    {p : X → Prop} (h_stable : ∀ (h : H) (x : X), p x → p (h • x))
    (h_ae : ∀ᵐ x : X ∂ν.cutoffMeasure μ, p x) :
    Dense {x : X | p x} := by
  -- The closure of `{x | p x}` is measurable, so unfolding shows that it has full measure for `μ`.
  have h_full : ∀ᵐ x ∂μ, x ∈ closure {x | p x} := by
    rw [← (measurePreserving_cutoffMeasure (ν := ν)).hasLaw.ae_iff (by measurability)]
    have h_ae_prod : ∀ᵐ z : X × H ∂(ν.cutoffMeasure μ).prod ν, p z.1 :=
      quasiMeasurePreserving_fst.ae h_ae
    exact h_ae_prod.mono fun z hz ↦ subset_closure (h_stable z.2 z.1 hz)
  exact .of_closure (dense_of_ae h_full)

/-- A nonnegative integrable invariant function with zero integral for the cutoff measure
vanishes on a dense set if the original measure is positive on nonempty open sets. -/
lemma dense_eq_zero_of_integral_cutoffMeasure_eq_zero [TopologicalSpace X] [BorelSpace X]
    [μ.IsOpenPosMeasure] {ρ : X → ℝ} (hρ_nonneg : 0 ≤ ρ)
    (hρ_inv : ∀ (a : H) (x : X), ρ (a • x) = ρ x)
    (hρ_int : Integrable ρ (ν.cutoffMeasure μ)) (h_zero : ∫ x, ρ x ∂ν.cutoffMeasure μ = 0) :
    Dense {x | ρ x = 0} :=
  dense_of_ae_cutoffMeasure (fun a x hx ↦ (hρ_inv a x).trans hx)
    ((integral_eq_zero_iff_of_nonneg hρ_nonneg hρ_int).1 h_zero)

end New

end QuotientMeasure

/-!
## Counting measure and discrete subgroups
-/

section CutoffExistence

open MeasureTheory Measure Set ENNReal

namespace New

variable {I G : Type*} [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I] [Group G]
  [TopologicalSpace G]

/-! ### Counting measure and sums of weights -/

/-- The integral of a complex function against the counting measure of a countable set is its sum
(both are zero when the function is not summable). The argument applies to any finite-dimensional
real normed space, where summability implies summability of the norms. -/
lemma integral_count_eq_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : I → E) : ∫ x : I, f x ∂count = ∑' x : I, f x := by
  simpa [count] using integral_sum_dirac (f := f) (c := 1) (x := id) fun _ ↦ ENNReal.one_ne_top

/-- If nonnegative weights `f x` in `[0, ∞]` sum to one, the sum of their multiples of a complex
number `z` is `z`. -/
lemma tsum_toReal_smul_of_tsum_eq_one {I : Type*} {f : I → ℝ≥0∞} (h : ∑' x : I, f x = 1) (z : ℂ) :
    ∑' x : I, (f x).toReal • z = z := by
  -- Each `f x` is finite, so `toReal` and the cast to `ℂ` commute with the sum.
  have h_fin (x : I) : f x ≠ ∞ := ne_top_of_tsum_ne_top (by simp [h]) x
  have h_real : ∑' x : I, (f x).toReal = 1 := by rw [← tsum_toReal_eq h_fin, h, toReal_one]
  simp [tsum_mul_right, ← Complex.ofReal_tsum, h_real]

/-! ### Cosets of a subgroup and subgroups of discrete subgroups -/

variable (Γ N : Subgroup G) [DiscreteTopology Γ]

/-- For a subgroup `N` of `G`, the bijection `(G ⧸ N) × N ≃ G` sending `(q, u)` to `u * r⁻¹`,
where `r = q.out` is the chosen representative of the left coset `q`. The elements `r⁻¹`
represent the right cosets of `N`. -/
noncomputable abbrev cosetProdEquiv : (G ⧸ N) × N ≃ G where
  toFun := fun (q, u) ↦ u * q.out⁻¹
  invFun γ :=
    -- with `q` the coset of `γ⁻¹`, the element `γ * q.out` lies in `N`
    (↑γ⁻¹, ⟨γ⁻¹⁻¹ * (↑γ⁻¹ : G ⧸ N).out, QuotientGroup.eq.1 (↑γ⁻¹ : G ⧸ N).out_eq.symm⟩)
  left_inv x := by simp [QuotientGroup.mk_mul_of_mem]
  right_inv x := by simp

instance : DiscreteTopology (Γ.subgroupOf N) :=
  have h_cont : Continuous (Subtype.val : N → G) := continuous_subtypeVal
  .preimage_of_continuous_injective Γ.carrier h_cont Subtype.val_injective

instance : DiscreteTopology ↥(Γ ⊓ N) :=
  .of_subset (s := (Γ : Set G)) (inferInstanceAs (DiscreteTopology Γ)) (by simp)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {S X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [SetLike S X] {N : S} {μ : Measure G} [IsHaarMeasure μ]

@[to_additive]
instance : Countable Γ := countable_of_Lindelof_of_discrete

instance : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _

/-- A closed set `N` in a locally compact space is locally compact, as a subspace. -/
instance locallyCompactSpace_of_isClosed [hN : IsClosed (X := X) N] : LocallyCompactSpace N :=
  hN.locallyCompactSpace

/-! ### Discrete subgroups of a locally compact group -/

/-- Shortcut: a discrete subgroup `Γ` of `G`, with counting measure, acting on `G` by left
translation has an orbit cutoff (`MeasureTheory.hasOrbitCutoff_of_properSMul`). -/
instance hasOrbitCutoff_count : HasOrbitCutoff (count : Measure Γ) G := inferInstance

/-- For the trivial subgroup of `G` and a left Haar measure `μ`, the quotient measure is `μ`. -/
lemma quotMeasure_bot : Subgroup.quotMeasure ⊥ μ = μ := by
  -- The constant `1` is an orbit cutoff for the trivial group, and the quotient measure does not
  -- depend on the cutoff.
  have h_cut : IsOrbitCutoff (count : Measure (⊥ : Subgroup G)) (1 : G → ℝ≥0∞) :=
    ⟨measurable_one, by simp⟩
  have h_map : (Subgroup.quotMeasure ⊥ μ).map id = (μ.withDensity 1).map id :=
    (h_cut.identDistrib_cutoffMeasure measurable_id (by simp)).map_eq
  simpa using h_map

end New

end CutoffExistence

/-!
## Unimodularity and finite covolume of cocompact discrete subgroups

* `New.isFiniteMeasure_quotMeasure_of_cocompact`: a cocompact discrete subgroup has finite covolume.
-/

section Unimodular

open MeasureTheory Set Measure NeZero

open scoped Pointwise

namespace New

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ]
  {Γ : Subgroup G} [DiscreteTopology Γ]

/-- A group with a lattice is unimodular: if Γ is discrete in the locally compact second
countable Hausdorff group G and Γ\G has finite volume for the left Haar measure μ, then μ is
right invariant. -/
lemma isMulRightInvariant_of_finite_covolume (_h_finite : IsFiniteMeasure (Γ.quotMeasure μ)) :
    IsMulRightInvariant μ :=
  Γ.isMulRightInvariant_of_isFiniteMeasure_cutoffMeasure

instance [CompactSpace G] : IsMulRightInvariant μ :=
  isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure μ

instance [IsMulRightInvariant μ] : IsInvInvariant μ := isInvInvariant_of_isMulRightInvariant μ

/-- A subgroup `Γ` that is cocompact (every `g` has a translate `γ g` in a compact set `C`)
satisfies `Γ C = G`. -/
@[to_additive /-- An additive subgroup `Γ` that is cocompact (every `g` has a translate `γ + g` in a
compact set `C`) satisfies `Γ + C = G`. -/]
lemma _root_.Subgroup.IsCocompact.exists_mul_eq_univ {G : Type*} [Group G] [TopologicalSpace G]
    {Γ : Subgroup G} (hΓ : Γ.IsCocompact) :
    ∃ C : Set G, IsCompact C ∧ (Γ : Set G) * C = univ := by
  -- `g` is `γ⁻¹ * (γ * g)` with `γ * g ∈ C`.
  obtain ⟨C, hC, h_meets⟩ := hΓ
  refine ⟨C, hC, eq_univ_of_forall fun g ↦ ?_⟩
  obtain ⟨γ, hγ, hγC⟩ := h_meets g
  exact ⟨γ⁻¹, inv_mem hγ, γ * g, hγC, by simp⟩

variable (μ)

/-- A cocompact discrete subgroup `Γ` of `G` has finite covolume: if some compact set `C` meets
every orbit `Γ g`, the quotient measure of the left Haar measure `μ` on `Γ \ G` is finite. -/
lemma isFiniteMeasure_quotMeasure_of_cocompact (hΓ : Γ.IsCocompact) :
    IsFiniteMeasure (Γ.quotMeasure μ) :=
  let ⟨_, hC, hΓC⟩ := hΓ.exists_mul_eq_univ
  Γ.isFiniteMeasure_cutoffMeasure_of_isCompact hC hΓC

omit [T2Space G] in
/-- If the left Haar measure `μ` is also right invariant, every s-finite right invariant measure
is `d • μ` for some `d` in `[0, ∞]`. -/
lemma exists_eq_smul_haar [μ.IsMulRightInvariant] {ν : Measure G} [SFinite ν]
    (_hν : ν.IsMulRightInvariant) :
    ∃ d : ENNReal, ν = d • μ :=
  exists_eq_smul_of_isMulRightInvariant μ

end New

end Unimodular

/-!
## Quotients by additive subgroups

Tau Ceti states orbit cutoffs for multiplicative actions, so an additive subgroup `N` of `G` acts
on `G` through `Multiplicative N`. The instances below give `Multiplicative N`, for `N` discrete,
what Tau Ceti asks of the acting group and its counting measure; then the results on unfolding
apply to `N.quotMeasure μ`.
-/

section AddQuotient

open MeasureTheory Measure Set

open scoped Pointwise

namespace New

variable {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] {N : AddSubgroup G} [DiscreteTopology N]

instance : Countable (Multiplicative N) := inferInstanceAs (Countable N)

instance : MeasurableSingletonClass (Multiplicative N) :=
  inferInstanceAs (MeasurableSingletonClass N)

instance : DiscreteTopology (Multiplicative N) := inferInstanceAs (DiscreteTopology N)

instance : MeasurableInv (Multiplicative N) := ⟨measurable_of_countable _⟩

instance : MeasurableMul (Multiplicative N) :=
  ⟨fun _ ↦ measurable_of_countable _, fun _ ↦ measurable_of_countable _⟩

instance : MeasurableSMul₂ (Multiplicative N) G :=
  ⟨measurable_from_prod_countable_right fun h ↦ measurable_const_add (h.toAdd : G)⟩

instance : (count : Measure (Multiplicative N)).IsInvInvariant :=
  ⟨(Equiv.inv _).measurePreserving_count.map_eq⟩

instance : (count : Measure (Multiplicative N)).IsMulRightInvariant :=
  ⟨fun h ↦ (Equiv.mulRight h).measurePreserving_count.map_eq⟩

instance : ProperSMul (Multiplicative N) G :=
  ⟨(inferInstance : ProperVAdd N G).isProperMap_vadd_pair⟩

instance {μ : Measure G} [μ.IsAddLeftInvariant] : SMulInvariantMeasure (Multiplicative N) G μ :=
  ⟨fun h _ _ ↦ measure_preimage_add μ (h.toAdd : G) _⟩

/-- Shortcut: a discrete additive subgroup `N` of `G`, with counting measure, acting on `G` by
translation has an orbit cutoff (`MeasureTheory.hasOrbitCutoff_of_properSMul`). -/
instance : HasOrbitCutoff (count : Measure (Multiplicative N)) G := inferInstance

variable {μ : Measure G} [μ.IsAddHaarMeasure]

/-- Unfolding over a discrete additive subgroup: `(x, γ) ↦ γ + x` carries `N.quotMeasure μ` times
counting measure to the Haar measure `μ`. -/
lemma measurePreserving_addQuotMeasure :
    MeasurePreserving (fun p : G × N ↦ p.2 +ᵥ p.1) ((N.quotMeasure μ).prod count) μ :=
  measurePreserving_cutoffMeasure (ν := (count : Measure (Multiplicative N)))

/-- Unfolding over a discrete additive subgroup for `lintegral`: integrating the orbit integral
`x ↦ ∫⁻ γ, f (γ + x) ∂count` against `N.quotMeasure μ` gives `∫⁻ x, f x ∂μ`. -/
lemma lintegral_addQuotMeasure_lintegral {f : G → ENNReal} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ γ : N, f (γ +ᵥ x) ∂count ∂N.quotMeasure μ = ∫⁻ x, f x ∂μ := by
  rw [← (measurePreserving_addQuotMeasure (N := N)).lintegral_comp hf]
  exact lintegral_lintegral (by fun_prop)

instance : NeZero (N.quotMeasure μ) :=
  -- Unfolding carries `N.quotMeasure μ ⊗ count` to `μ`, which is not zero.
  ⟨fun h_zero ↦ by
    have h_map : ((N.quotMeasure μ).prod count).map (fun p : G × N ↦ p.2 +ᵥ p.1) = μ :=
      measurePreserving_addQuotMeasure.map_eq
    simp [h_zero, NeZero.ne'] at h_map⟩

variable (μ)

/-- A cocompact discrete additive subgroup `N` of `G` has finite covolume: if some compact set `C`
meets every orbit `N + g`, the quotient measure of the Haar measure `μ` on `G ⧸ N` is finite. -/
lemma isFiniteMeasure_addQuotMeasure_of_cocompact (hN : N.IsCocompact) :
    IsFiniteMeasure (N.quotMeasure μ) := by
  -- Unfolding: the mass of the quotient is at most the integral over it of the number of `γ` with
  -- `γ + x ∈ C` (that number is at least one), and this integral is at most `μ C < ∞`.
  obtain ⟨C, hC, hNC⟩ := hN.exists_add_eq_univ
  set σ : Measure G := N.quotMeasure μ
  let E : Set (G × N) := (fun p : G × N ↦ p.2 +ᵥ p.1) ⁻¹' C
  have h_one_le (x : G) : 1 ≤ count (Prod.mk x ⁻¹' E) := by
    obtain ⟨γ, hγ, c, hc, rfl⟩ : x ∈ (N : Set G) + C := hNC ▸ mem_univ _
    have h_mem : (⟨-γ, N.neg_mem hγ⟩ : N) ∈ Prod.mk (γ + c) ⁻¹' E := by
      simpa [E, AddSubgroup.vadd_def] using hc
    exact (le_tsum (fun _ ↦ 1) (⟨_, h_mem⟩ : Prod.mk (γ + c) ⁻¹' E)).trans le_count_apply
  constructor
  calc σ univ = ∫⁻ _, 1 ∂σ := lintegral_one.symm
    _ ≤ ∫⁻ x, count (Prod.mk x ⁻¹' E) ∂σ := lintegral_mono h_one_le
    _ = σ.prod count E := (prod_apply (hC.measurableSet.preimage (by fun_prop))).symm
    _ ≤ μ C := measurePreserving_addQuotMeasure.measure_preimage_le C
    _ < ⊤ := hC.measure_lt_top

end New

end AddQuotient

namespace New

/-!
## The mean of a periodic function over a compact quotient

The mean of a periodic function on a topological abelian group `B` over a compact quotient `B ⧸ B₀`,
for the Haar probability measure. Functions stay on `B`; they are read on the quotient through
chosen representatives `q.out`.

* `New.quotMean_quotMean`: the mean may be computed in two steps, along a continuous homomorphism
  from a product `A × A'` onto `B`.
-/

section PeriodicMean
/- `B₀` and `A₀` are subgroups with compact quotient, `F` is a function on `B` and `φ` is a
homomorphism from `A` to `B`. -/
variable {B A : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  (B₀ : AddSubgroup B) [CompactSpace (B ⧸ B₀)]
  (F : B → ℂ) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  (A₀ : AddSubgroup A) [CompactSpace (A ⧸ A₀)] (φ : A →+ B)

/-- The property that a function F on a topological abelian group B is continuous and satisfies
F(γ+x)=F(x) for all γ in the subgroup B₀ and all x. -/
def IsContPeriodic : Prop := Continuous F ∧ ∀ γ ∈ B₀, ∀ x : B, F (γ + x) = F x

/-- The Borel σ-algebra on the quotient B/B₀ of a topological abelian group B by a subgroup B₀. -/
scoped instance IsDualFamily.quotMeasurableSpace : MeasurableSpace (B ⧸ B₀) := borel _

open IsDualFamily MeasureTheory QuotientAddGroup Function

instance : BorelSpace (B ⧸ B₀) := ⟨rfl⟩

instance : IsProbabilityMeasure (α := B ⧸ B₀) (Measure.addHaarMeasure ⊤) :=
  ⟨Measure.addHaarMeasure_self⟩

/-- The mean of a complex-valued function `F` over the compact quotient `B ⧸ B₀`. It is the integral
of `F q.out` against the Haar probability measure, where `q.out` is a chosen coset
representative. -/
noncomputable def quotMean : ℂ := ∫ q : B ⧸ B₀, F q.out ∂Measure.addHaarMeasure ⊤

/-- A bound for `F` bounds its mean, the measure being a probability measure. -/
lemma norm_quotMean_le {F : B → ℂ} {C : ℝ} (h : ∀ x : B, ‖F x‖ ≤ C) : ‖quotMean B₀ F‖ ≤ C := by
  simpa [quotMean] using norm_integral_le_of_norm_le_const (μ := .addHaarMeasure ⊤)
    (.of_forall fun q : B ⧸ B₀ ↦ h q.out)

variable {B₀ F}

@[simp]
lemma quotMean_const_mul (c : ℂ) (F : B → ℂ) :
    quotMean B₀ (fun x : B ↦ c * F x) = c * quotMean B₀ F :=
  integral_const_mul c _

@[simp]
lemma quotMean_const (c : ℂ) : quotMean B₀ (fun _ : B ↦ c) = c := by simp [quotMean]

omit [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] in
/-- A continuous `B₀`-periodic function takes at the chosen representative of the coset of `x`
the same value as at `x`. -/
lemma IsContPeriodic.apply_out_mk (h : IsContPeriodic B₀ F) (x : B) :
    F (mk x : B ⧸ B₀).out = F x := by
  obtain ⟨γ, hγ⟩ : ∃ γ : B₀, (mk x : B ⧸ B₀).out = x + γ := mk_out_eq_add B₀ x
  rw [hγ, add_comm, h.2 γ γ.property x]

omit [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] in
/-- A continuous `B₀`-periodic function, read at coset representatives, is continuous on
`B ⧸ B₀`. -/
lemma IsContPeriodic.continuous_out (h : IsContPeriodic B₀ F) :
    Continuous fun q : B ⧸ B₀ ↦ F q.out := by
  -- the composite with the projection is `F`
  refine (isQuotientMap_mk B₀).continuous_iff.2 ?_
  simpa [comp_def, h.apply_out_mk] using h.1

/-- A continuous `B₀`-periodic function, read at coset representatives, is integrable on the
compact quotient `B ⧸ B₀`. -/
lemma IsContPeriodic.integrable_out (h : IsContPeriodic B₀ F) :
    Integrable (fun q : B ⧸ B₀ ↦ F q.out) (Measure.addHaarMeasure ⊤) :=
  h.continuous_out.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- A translate of a continuous `B₀`-periodic function has the same mean over `B ⧸ B₀`. -/
lemma quotMean_translate (h : IsContPeriodic B₀ F) (a : B) :
    quotMean B₀ (fun x : B ↦ F (x + a)) = quotMean B₀ F := by
  -- Haar measure on the quotient is invariant under translation by the class of `a`
  calc
    _ = ∫ q : B ⧸ B₀, F (q + a).out ∂.addHaarMeasure ⊤ := by simp [quotMean, ← h.apply_out_mk]
    _ = _ := integral_add_right_eq_self (fun q : B ⧸ B₀ ↦ F q.out) ↑a

/-- Let `φ : A × A' → B` be a continuous surjective homomorphism that sends `A₀ × A₁` into `B₀`; all
three quotients are compact and `A` is second countable. For `F` continuous and `B₀`-periodic, the
mean of `F (φ (a, a'))` over `A' ⧸ A₁` and then over `A ⧸ A₀` is the mean of `F` over `B ⧸ B₀`. -/
lemma quotMean_quotMean (h : IsContPeriodic B₀ F) [SecondCountableTopology A] {A' : Type*}
    [AddCommGroup A'] [TopologicalSpace A'] [IsTopologicalAddGroup A'] (A₁ : AddSubgroup A')
    [CompactSpace (A' ⧸ A₁)] (φ : A × A' →+ B) (hφ : Continuous φ)
    (h₀ : ∀ a ∈ A₀, ∀ b ∈ A₁, φ (a, b) ∈ B₀) (hs : Surjective φ) :
    quotMean A₀ (fun a : A ↦ quotMean A₁ fun b : A' ↦ F (φ (a, b))) = quotMean B₀ F := by
  -- `φ` induces a continuous surjective homomorphism `ψ` of the compact quotients, so `ψ`
  -- preserves the Haar probability measures; then Fubini.
  have h_le : A₀.prod A₁ ≤ B₀.comap φ := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp_all
  let ψ : (A ⧸ A₀) × (A' ⧸ A₁) →+ B ⧸ B₀ :=
    (map (A₀.prod A₁) B₀ φ h_le).comp (prodAddEquiv A₀ A₁).symm.toAddMonoidHom
  have hψ_mk (x : A × A') : (φ x : B ⧸ B₀) = ψ (x.1, x.2) := rfl
  -- continuity of a map on a quotient is tested after composing with the projection
  have hψ_cont : Continuous ψ :=
    (isOpenQuotientMap_mk.prodMap isOpenQuotientMap_mk).continuous_comp_iff.1
      (continuous_mk.comp hφ)
  have hψ_surj : Surjective ψ := fun q ↦ by
    obtain ⟨x, hx⟩ := (mk_surjective.comp hs) q
    grind
  have hψ_preserving : MeasurePreserving ψ
      ((Measure.addHaarMeasure ⊤).prod (.addHaarMeasure ⊤)) (.addHaarMeasure ⊤) :=
    ψ.measurePreserving hψ_cont hψ_surj (by simp)
  -- periodicity lets `F` be read at any representative
  have h_read (p : (A ⧸ A₀) × (A' ⧸ A₁)) : F (φ (p.1.out, p.2.out)) = F (ψ p).out := by
    rw [← h.apply_out_mk, hψ_mk]
    simp
  calc quotMean A₀ (fun a : A ↦ quotMean A₁ fun b : A' ↦ F (φ (a, b)))
      = ∫ p : A ⧸ A₀, ∫ q : A' ⧸ A₁, F (ψ (p, q)).out ∂.addHaarMeasure ⊤ ∂.addHaarMeasure ⊤ := by
        simp only [quotMean, ← h_read]
    _ = quotMean B₀ F := (hψ_preserving.fubini h.integrable_out).2

/-- The mean of a continuous `B₀`-periodic function may be computed after pull-back along a
continuous surjective homomorphism `φ : A → B` that sends `A₀` into `B₀`. -/
lemma quotMean_comp (h : IsContPeriodic B₀ F) (h₀ : ∀ a ∈ A₀, φ a ∈ B₀) (hs : Surjective φ)
    (hφ : Continuous φ := by
      simp
      fun_prop) :
    quotMean A₀ (fun a : A ↦ F (φ a)) = quotMean B₀ F := by
  -- `quotMean_quotMean` with the trivial group as first factor
  have h_surj : Surjective (φ.comp (AddMonoidHom.snd Unit A)) := hs.comp Prod.snd_surjective
  have h_two : quotMean (⊤ : AddSubgroup Unit) (fun _ : Unit ↦ quotMean A₀ fun a : A ↦ F (φ a)) =
      quotMean B₀ F :=
    quotMean_quotMean (A := Unit) ⊤ h A₀ (φ.comp (AddMonoidHom.snd Unit A)) hφ.snd'
      (fun _ _ ↦ h₀) h_surj
  -- the mean over the trivial quotient is evaluation of the constant
  simp_all

end PeriodicMean

/-!
## The periodic mean as an average against the quotient measure

Let `B₀` be a discrete cocompact subgroup of a locally compact abelian group `B` with Haar measure
`μ`. The measure `B₀.quotMeasure μ` on `B`, assumed finite, plays the role of the restriction of
`μ` to a fundamental domain; its mass is the covolume of `B₀`.

* `New.average_quotMeasure_eq_quotMean`: the mean `New.quotMean` of a continuous periodic function
  over `B ⧸ B₀` is its average against `B₀.quotMeasure μ`.
-/

section PeriodicUnfolding

open MeasureTheory Measure QuotientAddGroup IsDualFamily

variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [MeasurableSpace B] [BorelSpace B] [PolishSpace B] [LocallyCompactSpace B] (B₀ : AddSubgroup B)
  (μ : Measure B) [CompactSpace (B ⧸ B₀)] [DiscreteTopology B₀] [μ.IsAddHaarMeasure]
  [IsFiniteMeasure (B₀.quotMeasure μ)]

/-- Here `B₀.quotMeasure μ` is μ weighted by a cutoff for the action of B₀, a measure on B that
computes integrals over B ⧸ B₀. `quotMean B₀ F` is the integral of F over B ⧸ B₀ against the Haar
probability measure. For B₀ discrete and cocompact in B, μ a Haar measure with `B₀.quotMeasure μ`
finite, and F continuous and B₀-periodic, the average of F against `B₀.quotMeasure μ` equals
`quotMean B₀ F`. -/
lemma average_quotMeasure_eq_quotMean {F : B → ℂ} (hF : IsContPeriodic B₀ F) :
    ⨍ x : B, F x ∂B₀.quotMeasure μ = quotMean B₀ F := by
  have h_mk : Measurable (mk : B → B ⧸ B₀) := continuous_mk.measurable
  -- The image `m` of `B₀.quotMeasure μ` in the quotient is translation invariant, because `μ` is:
  -- `identDistrib_cutoffMeasure_comp` transports the distribution of an invariant function, here
  -- `mk`, along an equivariant measure preserving map, here the translation by `a`.
  set m : Measure (B ⧸ B₀) := (B₀.quotMeasure μ).map mk with hm
  have h_translate (a : B) : (B₀.quotMeasure μ).map (fun x : B ↦ (mk (a + x) : B ⧸ B₀)) = m := by
    have h_equiv (γ : Multiplicative B₀) (x : B) : a + γ • x = γ • (a + x) :=
      add_left_comm a (γ.toAdd : B) x
    have h_mk_inv (γ : Multiplicative B₀) (x : B) : (mk (γ • x) : B ⧸ B₀) = mk x :=
      show (mk ((γ.toAdd : B) + x) : B ⧸ B₀) = mk x by
        rw [add_comm]
        exact mk_add_of_mem x γ.toAdd.2
    exact (identDistrib_cutoffMeasure_comp (.id (count : Measure (Multiplicative B₀)))
      (measurePreserving_add_left μ a) h_equiv h_mk h_mk_inv).map_eq
  have h_inv : m.IsAddLeftInvariant :=
    ⟨forall_mk.2 fun a ↦ (Measure.map_map (measurable_const_add _) h_mk).trans (h_translate a)⟩
  -- So it is the Haar probability measure times the total mass of `B₀.quotMeasure μ`.
  have h_haar : m = (B₀.quotMeasure μ) Set.univ • addHaarMeasure ⊤ := by
    simpa [hm, h_mk] using addHaarMeasure_unique m ⊤
  have h_integral : ∫ x : B, F x ∂B₀.quotMeasure μ =
      (B₀.quotMeasure μ).real Set.univ • quotMean B₀ F :=
    calc ∫ x : B, F x ∂B₀.quotMeasure μ = ∫ x : B, F (mk x : B ⧸ B₀).out ∂B₀.quotMeasure μ := by
          simp only [hF.apply_out_mk]
      _ = ∫ q : B ⧸ B₀, F q.out ∂m := (integral_map h_mk.aemeasurable
          hF.continuous_out.aestronglyMeasurable).symm
      _ = (B₀.quotMeasure μ).real Set.univ • quotMean B₀ F := by
          rw [h_haar, integral_smul_measure, ← real_def, quotMean]
  -- The mass is finite and not zero, and the average divides by it.
  rw [average_eq, h_integral, inv_smul_smul₀ measureReal_univ_ne_zero]

/-- Unfolding: if `F` is integrable on `B` and `G x = ∑_{γ ∈ B₀} F (γ + x)` converges everywhere
and is continuous and `B₀`-periodic, then the mean of `G` over `B ⧸ B₀` is `∫ F dμ` divided by the
covolume of `B₀` (the mass of `B₀.quotMeasure μ`). -/
lemma quotMean_tsum_eq_integral {F G : B → ℂ} (hF : Integrable F μ) (hG : IsContPeriodic B₀ G)
    (h_sum : ∀ x : B, HasSum (fun γ : B₀ ↦ (F (γ +ᵥ x) : ℂ)) (G x)) :
    quotMean B₀ G = ((B₀.quotMeasure μ).real Set.univ)⁻¹ • ∫ x : B, F x ∂μ := by
  -- Average `G` against `B₀.quotMeasure μ` and unfold `∫ F` into the sums over `B₀`.
  have h_unfold : ∫ x : B, ∫ γ : B₀, F (γ +ᵥ x) ∂count ∂B₀.quotMeasure μ = ∫ x : B, F x ∂μ :=
    (measurePreserving_addQuotMeasure.fubini hF).2
  have h_orbit (x : B) : ∫ γ : B₀, F (γ +ᵥ x) ∂count = G x := by
    rw [integral_count_eq_tsum, (h_sum x).tsum_eq]
  rw [← average_quotMeasure_eq_quotMean B₀ μ hG, average_eq, ← h_unfold]
  simp only [h_orbit]

end PeriodicUnfolding

end New

open MeasureTheory Measure in
/-- Let `μ` be a left invariant measure on a group `G` and `J` an open subgroup.
The integral of a function on the cosets `y J` is the volume of `J` times its sum over the cosets.
If the sum does not converge, both sides are zero. -/
lemma New.integral_comp_quotientMk {G E : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] [TopologicalSpace.SeparableSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (μ : Measure G)
    [μ.IsMulLeftInvariant] {J : Subgroup G} (hJ : IsOpen (J : Set G))
    (f : G ⧸ J → E) : ∫ y : G, f y ∂μ = μ.real J • ∑' q : G ⧸ J, f q := by
  -- The image of `μ` on the countable discrete quotient is `μ J` times the counting measure.
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology hJ
  have : TopologicalSpace.SeparableSpace (G ⧸ J) :=
    (QuotientGroup.isQuotientMap_mk J).separableSpace
  have : Countable (G ⧸ J) := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  let : MeasurableSpace (G ⧸ J) := ⊤
  have h_meas : Measurable (QuotientGroup.mk : G → G ⧸ J) := fun s _ ↦
    ((isOpen_discrete s).preimage QuotientGroup.continuous_mk).measurableSet
  have h_map : μ.map QuotientGroup.mk = μ J • (count : Measure (G ⧸ J)) := by
    refine ext_of_singleton fun q ↦ ?_
    obtain ⟨a : G, rfl⟩ := QuotientGroup.mk_surjective q
    have h_coset : QuotientGroup.mk ⁻¹' {(a : G ⧸ J)} = (fun y : G ↦ a⁻¹ * y) ⁻¹' J :=
      Set.ext fun y ↦ by simp [eq_comm (b := (a : G ⧸ J)), QuotientGroup.eq]
    simp [map_apply h_meas (measurableSet_singleton _), h_coset]
  have h_count : ∫ q : G ⧸ J, f q ∂count = ∑' q : G ⧸ J, f q :=
    New.integral_count_eq_tsum f
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  rw [← integral_map h_meas.aemeasurable measurable_from_top.aestronglyMeasurable, h_map,
    integral_smul_measure, h_count, Measure.real]
