module

import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Sheaves.Presheaf
public import Lib.Weil.Construction.HeisenbergModel
import Lib.General.Analysis.HolomorphicIntegrals
import Lib.General.Measure.HaarNormalisation
public import TauCeti.Analysis.HeisenbergModel.OrthogonalSum
public import TauCeti.Analysis.HeisenbergModel.WeilOperators
import TauCeti.Analysis.HeisenbergModel.Wiener

/-!
# Weil operators, orthogonal sums and transport of the reproducing model

This file defines the Weil operators of a multiplier action of a group `G` on `W` on the
reproducing model of a vacuum. It proves their cocycle relation, and shows that they preserve the
inner product. For cocycle `1` it defines the Weil representation and proves that it intertwines
the Heisenberg operators and is continuous. The file then treats orthogonal sums `W = W₁ × W₂`,
with tensor products of model vectors and Wiener's bound, and the transport of the model along
isomorphisms. The proofs are those of Tau Ceti (`TauCeti.ReproducingModel.weilOp`,
`TauCeti.HeisenbergDatum.OrthogonalSum`, `TauCeti.ReproducingModel.transport`), read through
`New.Heisenberg.MultiplierAction.toMultiplier` and `New.Heisenberg.OrthogonalSum.toTau`.

## Main definitions and results

* `New.Heisenberg.IsVacuum.weilOp_mul`, `New.Heisenberg.IsVacuum.modelInner_weilOp`: if c(g, 1) = 1,
  the Weil operators `New.Heisenberg.IsVacuum.weilOp` multiply up to the cocycle c and preserve the
  inner product.
* `New.Heisenberg.IsVacuum.weilRep`: for c = 1 the Weil representation; it intertwines ρ(x) and
  ρ(gx) (`New.Heisenberg.IsVacuum.weilRep_heisenbergOp`) and, for first countable G, is jointly
  continuous (`New.Heisenberg.IsVacuum.continuous_weilRep`). Elements that preserve `e` act by Δ(g)
  times substitution (`New.Heisenberg.IsVacuum.weilRep_apply_of_vacuum_smul`). The operator of g
  has norm at most ‖vac‖ |Δ(g)| (`New.Heisenberg.IsVacuum.norm_weilRep_le`).

Notions from other files:
* `New.Heisenberg.IsVacuum.Model`: the integrable functions v with v x = ∫ v y β(y, x) e(x - y),
  with the L¹ norm and the inner product `New.Heisenberg.IsVacuum.modelInner`.
* `New.Heisenberg.MultiplierAction`: an action of `G` on `W` preserving `β` and `μ`, with a
  multiplier `Δ` and a cocycle `c`.
* `New.Heisenberg.IsVacuum.heisenbergOp`, `New.Heisenberg.IsVacuum.vacElem`: the Heisenberg
  operators ρ(x) on the model and the vacuum `e` as an element of the model.

## Relation to the literature

This file contributes to the adelic Weil representation of a unitary group and the invariant theta
functional. See `Lib.Weil.MixedModel.ZeroTerm`. Sources: Weil; Kudla.

The usual proof of the product rule ω(g) ω(h) = ω(gh) compares ω with a Schrödinger model on a
Siegel parabolic subgroup of a split space, and then uses the Iwasawa decomposition and the sum
V ⊕ V⁻. The proof here does not use a Schrödinger model. The scalar c(g, h) in
ω(g) ω(h) = c(g, h) ω(gh) is an integral of three vacua times values of the multiplier
(`New.Heisenberg.IsVacuum.weilOp_inv_mul_weilOp_mul_weilOp`). Later files show directly that it is
1, from three local facts: a Gaussian determinant at the real places (`New.Fock.realAction`),
positivity at the split places and the sign of a Gauss sum at the inert places
(`New.stdLattice.mem_cocycleRadical`). The formulas of the Schrödinger model are then proved for the
slices in `Lib.Weil.MixedModel.ZeroTerm`.
-/

@[expose] public section

noncomputable section

/-!
## Weil operators: cocycle relation, unitarity and continuity

Below, `B` is an action of `G` on `W` with multiplier `Δ` and cocycle `c`
(`New.Heisenberg.MultiplierAction`), `A` one with cocycle `1`, `ρ = heisenbergOp` and
`vac = vacElem`.

* `New.Heisenberg.IsVacuum.weilOp`: the operator v ↦ Δ(g) ∫ v(y) ρ(gy) vac dμ(y).
* `New.Heisenberg.IsVacuum.cocycleRadical`: the elements s with c(g, s) = 1 for all g, a subgroup.
-/

namespace New.Heisenberg.MultiplierAction

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] [MeasurableSpace W] {H : Heisenberg W}
  {μ : MeasureTheory.Measure W} {e : W → ℂ} {G : Type*} [Group G] [TopologicalSpace G]
  [DistribMulAction G W] {c : G → G → ℂ} (B : H.MultiplierAction μ e G c)

/-- The multiplier of `B` as a multiplier of Tau Ceti for the datum `H.toDatum`. -/
def toMultiplier : H.toDatum.Multiplier μ G :=
  ⟨B.Δ, B.beta_smul, B.measurePreserving, B.continuous_delta, B.Δ_one, B.Δ_inv⟩

@[simp]
lemma toMultiplier_apply (g : G) : B.toMultiplier g = B.Δ g := rfl

/-- The cocycle of `B.toMultiplier` for `e` is the cocycle `c` of `B`. -/
lemma cocycle_toMultiplier (g h : G) : B.toMultiplier.cocycle e g h = c g h := by
  rw [TauCeti.HeisenbergDatum.Multiplier.cocycle_def]
  exact B.cocycle g h

end New.Heisenberg.MultiplierAction

namespace New.Heisenberg.IsVacuum

open MeasureTheory Heisenberg.Rep ContinuousLinearMap

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {e : W → ℂ} [he : IsVacuum H μ e]
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (B : H.MultiplierAction μ e G c) (A : H.MultiplierAction μ e G) (g h k : G)
  (x : W) (v w : Model H)

/-! ### The operators of an action with a cocycle -/

/-- The Weil operator of `g` for the action `B`: the operator v ↦ Δ(g) ∫ v(y) ρ(g • y) vac dμ(y) on
the model space, where `Δ = B.Δ`, `ρ = heisenbergOp` and `vac = vacElem`. The integral is the
integrated action of `v` on `vac` for the representation `y ↦ ρ (g • y)`
(`New.Heisenberg.Rep.moveBy`). -/
def weilOp : Model H →L[ℂ] Model H := B.Δ g • (heisenbergRep.moveBy B g).integrated.flip vacElem

/-- `weilOp B g` is the Weil operator `TauCeti.ReproducingModel.weilOp` of Tau Ceti. -/
lemma weilOp_eq_weilOp : weilOp B g = TauCeti.ReproducingModel.weilOp e B.toMultiplier g := by
  ext v x
  rw [TauCeti.ReproducingModel.weilOp_apply]
  simp [weilOp, integrated_apply_eq_integral]

/-- Let `e` be a vacuum for the Heisenberg datum `H` and Haar measure `μ`, and let `Model H` be the
space of integrable `v` with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y). Then the pairing ∫ conj(e) v dμ
(`modelInner`) of the vacuum `vacElem` (the function `e` itself) with any `v` in `Model H` equals
v(0). -/
@[simp]
lemma modelInner_vacElem : he.modelInner vacElem v = v 0 := by
  rw [vacElem_eq_vacuum]
  exact TauCeti.ReproducingModel.innerSL_vacuum v

/-- The cocycle relation: the product of the Weil operators of (gh)⁻¹, g and h, in this order, is
the scalar c(g, h). -/
lemma weilOp_inv_mul_weilOp_mul_weilOp : weilOp B (g * h)⁻¹ * weilOp B g * weilOp B h = c g h •
  1 := by
  simpa only [weilOp_eq_weilOp, B.cocycle_toMultiplier] using
    TauCeti.ReproducingModel.weilOp_inv_mul_weilOp_mul_weilOp (e := e) B.toMultiplier g h

/-- The Weil representation operator associated to the identity element is the identity. -/
lemma weilOp_one : weilOp B 1 = 1 := by
  rw [weilOp_eq_weilOp, TauCeti.ReproducingModel.weilOp_one]

/-- Cocycle relation for the Weil operators ω = `weilOp B` of an action with cocycle c: if
c(g, 1) = 1 for all g, then ω(g)ω(h) = c(g, h)·ω(gh). -/
lemma weilOp_mul (hc_one : ∀ g : G, c g 1 = 1) (h : G) :
    weilOp B g * weilOp B h = c g h • weilOp B (g * h) := by
  simpa only [weilOp_eq_weilOp, B.cocycle_toMultiplier] using
    TauCeti.ReproducingModel.weilOp_mul (e := e) B.toMultiplier g h
      (by simpa only [B.cocycle_toMultiplier] using hc_one)

/-- If c(g, 1) = 1, the Weil operator `weilOp B g` preserves the inner product
`New.Heisenberg.IsVacuum.modelInner` (v, w) ↦ ∫ conj(v) w dμ of the model space. -/
lemma modelInner_weilOp (hc_one : c g 1 = 1) :
    modelInner (weilOp B g v) (weilOp B g w) = modelInner v w := by
  rw [weilOp_eq_weilOp]
  exact TauCeti.ReproducingModel.innerSL_weilOp B.toMultiplier g v w
    ((B.cocycle_toMultiplier g 1).trans hc_one)

/-- For an action `B` with cocycle c such that c(g, 1) = 1 for all g, the subgroup of those s in G
with c(g, s) = 1 for every g. -/
def cocycleRadical (h1 : ∀ g : G, c g 1 = 1) : Subgroup G :=
  have h_assoc (g h k : G) := mul_assoc (weilOp B g) (weilOp B h) (weilOp B k)
  -- Apply both products to the vacuum and pair with the unit vector `weilOp B (g * h * k) vacElem`:
  -- by `weilOp_mul` this is the cocycle identity for `c`.
  have h_cocycle (g h k : G) : c g h * c (g * h) k = c h k * c g (h * k) := by
    simpa [weilOp_mul, h1, he.apply_zero, mul_assoc g, modelInner_weilOp] using
      congr(modelInner (weilOp B (g * h * k) vacElem) ($(h_assoc g h k) vacElem))
  { carrier := {s : G | ∀ g : G, c g s = 1}
    one_mem' := h1
    mul_mem' {s t} hs ht g := by grind
    inv_mem' {s} hs g := by simpa [hs _, h1] using h_cocycle g s⁻¹ s }

/-! ### The Weil representation -/

/-- The Weil representation of an action `A` with cocycle 1: the homomorphism
g ↦ (v ↦ Δ(g) ∫ v(y) ρ(g • y) vac dμ(y)) from G to the bounded operators on the model space, whose
value at g is `weilOp A g`. -/
def weilRep : G →* Model H →L[ℂ] Model H :=
  MonoidHom.mk ⟨weilOp A, weilOp_one A⟩ (by simp [weilOp_mul])

/-- `weilRep A g` is the Weil representation `TauCeti.ReproducingModel.weilRep` of Tau Ceti. -/
lemma weilRep_eq_weilRep :
    weilRep A g = TauCeti.ReproducingModel.weilRep e A.toMultiplier A.cocycle_toMultiplier g := by
  ext1 v
  rw [TauCeti.ReproducingModel.weilRep_apply_eq]
  exact congr($(weilOp_eq_weilOp A g) v)

/-- Let `e` be a vacuum for `H` and `μ`, with model space `Model H` of integrable `v` satisfying
v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y). Let `A` be an action of `G` on `W` that preserves β and μ and has
multiplier Δ and cocycle 1. Then each Weil operator `weilRep A g`, v ↦ Δ(g) ∫ v(y) ρ(g • y) e dμ(y),
preserves the pairing `modelInner` (v, w) = ∫ conj(v) w dμ. -/
lemma modelInner_weilRep : modelInner (weilRep A g v) (weilRep A g w) = modelInner v w := by
  simp [weilRep, modelInner_weilOp]

attribute [simp] weilOp modelInner_weilRep

/-- The Weil operator of `g` intertwines ρ(x) with ρ(g • x): ω(g) ρ(x) v = ρ(g • x) ω(g) v. Here
ρ(x) is `heisenbergOp x`, v ↦ (z ↦ β(x,z) v(z − x)), acting on the model space of the vacuum `e`.
`A` is an action of `G` on `W` that preserves β and μ and has multiplier Δ and cocycle 1. -/
lemma weilRep_heisenbergOp :
    weilRep A g (heisenbergOp x v) = heisenbergOp (g • x) (weilRep A g v) := by
  rw [weilRep_eq_weilRep]
  exact TauCeti.ReproducingModel.weilRep_heisenbergRep _ g x v _

/-- The Weil operator of `g` sends `v` to Δ(g) ∫ v(y) ρ(g • y) vac dμ(y). -/
lemma weilRep_eq_smul_integral :
    weilRep A g v = A.Δ g • ∫ y : W, v y • heisenbergOp (g • y) vacElem ∂μ := by
  simp [weilRep, Rep.integrated_apply, Rep.moveBy]

/-- The Weil operator of `g` sends `v` to Δ(g) ∫ v(g⁻¹ • y) ρ(y) vac dμ(y). -/
lemma weilRep_eq_integral :
    weilRep A g v = A.Δ g • ∫ y : W, v (g⁻¹ • y) • heisenbergOp y vacElem ∂μ := by
  -- Substitute `y ↦ g • y`, which preserves `μ`.
  rw [weilRep_eq_smul_integral, ← (A.measurePreserving g).integral_comp' (f := .smul g)
    fun y ↦ v (g⁻¹ • y) • heisenbergOp y vacElem]
  simp only [MeasurableEquiv.smul_apply, inv_smul_smul]

/-- Let `A` be a multiplier action of `G` on the vacuum datum (`H`, `μ`, `e`) with cocycle 1 and
multiplier `A.Δ`, and let ω = `weilRep A` be its Weil representation on the model space of `e`. If
`g` preserves the vacuum function, that is e(g • y) = e(y) for all `y`, then `g` acts by
substitution up to its multiplier: for every model vector `v`, `(ω g v) x = Δ g * v (g⁻¹ x)`. -/
lemma weilRep_apply_of_vacuum_smul (hg : ∀ y : W, e (g • y) = e y) (x : W) :
    weilRep A g v x = A.Δ g * v (g⁻¹ • x) := by
  rw [weilRep_eq_weilRep]
  exact TauCeti.ReproducingModel.weilRep_apply_of_vacuum _ g x v _ hg

/-- Let e be a vacuum for β and μ, and let `A` be a multiplier action of G on W with trivial
cocycle, that is, an action preserving β and μ with multiplier Δ. Let ω = `weilRep A` be the Weil
representation on `Model H` (the integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y)), given by
ω(g)v = Δ(g) ∫ v(y) ρ(g • y) e dμ(y). Then the overlap ⟨vac, ω(g) vac⟩ = (ω(g) vac)(0) of the Weil
operator of `g` is the inverse of conj Δ(g): conj Δ(g) · (ω(g) e)(0) = 1. -/
lemma conj_delta_mul_weilRep_vacElem : starRingEnd ℂ (A.Δ g) * weilRep A g vacElem 0 = 1 := by
  rw [weilRep_eq_weilRep, vacElem_eq_vacuum]
  exact TauCeti.ReproducingModel.conj_mul_weilRep_vacuum_apply_zero A.toMultiplier g
    A.cocycle_toMultiplier

/-- For a multiplier action `A` of `G` on `W` with cocycle 1, preserving β and `μ`, with vacuum `e`,
consider the Weil operator `weilRep A g` on the model space `Model H`, which carries the L¹ norm.
Its operator norm is at most the norm of `he.vacElem` (the vacuum `e` as an element of the model
space) times the modulus of the complex multiplier `A.Δ g`. -/
lemma norm_weilRep_le : ‖weilRep A g‖ ≤ ‖he.vacElem‖ * ‖A.Δ g‖ := by
  rw [weilRep_eq_weilRep, vacElem_eq_vacuum]
  exact TauCeti.ReproducingModel.norm_weilRep_le A.toMultiplier g A.cocycle_toMultiplier

/-- Let e be a vacuum for β and μ, and let `A` be a multiplier action of G on W with trivial
cocycle, that is, a continuous action preserving β and μ with multiplier Δ. For a first countable
group `G`, the map (g, v) ↦ `weilRep A g v` on `G × Model H` is continuous, where ω(g)v = Δ(g) ∫
v(y) ρ(g • y) e dμ(y) and `Model H` is the space of integrable v with v(x) = ∫ v(y) β(y,x) e(x−y)
dμ(y), with the L¹ norm. -/
@[fun_prop]
lemma continuous_weilRep [FirstCountableTopology G] :
    Continuous ↿(fun (g : G) (v : Model H) ↦ weilRep A g v) := by
  have h := TauCeti.ReproducingModel.continuous_weilRep A.toMultiplier A.cocycle_toMultiplier
  simp only [← weilRep_eq_weilRep] at h
  exact h

attribute [irreducible] weilRep

end New.Heisenberg.IsVacuum

/-!
## Orthogonal sums, tensor products of model vectors and Wiener's bound

* `New.Heisenberg.IsVacuum.wiener_bound`: a sum of coefficients along a group homomorphism into `W₁`
  is bounded by the number of terms that fall in a fixed compact set, times a constant `M` and the
  norm of the model vector `v`.
* `New.Heisenberg.OrthogonalSum.tmul`: the tensor product of model vectors, a product of functions.
  It is multiplicative for inner products (`New.Heisenberg.OrthogonalSum.modelInner_tmul`).
* `New.Heisenberg.OrthogonalSum.weilRep_tmul`, `New.Heisenberg.Rep.integrated_tmul`: the tensor
  product is compatible with the Weil representation and with the integrated action.
-/

namespace New.Heisenberg

open MeasureTheory Heisenberg.Rep IsVacuum Measure ENNReal Set MultiplierAction

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure] {e : W → ℂ}
  {W₁ : Type*} [AddCommGroup W₁] [TopologicalSpace W₁]
  {H₁ : Heisenberg W₁} [MeasurableSpace W₁] [IsTopologicalAddGroup W₁] [BorelSpace W₁]
  [SecondCountableTopology W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure] {e₁ : W₁ → ℂ}
  {W₂ : Type*} [AddCommGroup W₂] [TopologicalSpace W₂]
  {H₂ : Heisenberg W₂} [MeasurableSpace W₂] [IsTopologicalAddGroup W₂] [BorelSpace W₂]
  [SecondCountableTopology W₂] {μ₂ : Measure W₂} [μ₂.IsAddHaarMeasure] {e₂ : W₂ → ℂ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- An isomorphism φ: W₁ × W₂ → W of topological groups under which the bicharacter of H and the
function e are the products of those of the factors (β₁β₂, e₁e₂). -/
structure OrthogonalSum (H : Heisenberg W) (H₁ : Heisenberg W₁) (H₂ : Heisenberg W₂) (e : W → ℂ)
    [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂] where
  /-- The isomorphism of topological groups from `W₁ × W₂` onto `W`. -/
  equiv : W₁ × W₂ ≃ₜ+ W
  /-- Along `equiv`, the cocycle of `H` is the product of the cocycles of `H₁` and `H₂`. -/
  beta_equiv (x y : W₁ × W₂) : β H (equiv x) (equiv y) = β H₁ x.1 y.1 * β H₂ x.2 y.2
  /-- Along `equiv`, the function `e` is the product of the two vacua `e₁` and `e₂`. -/
  vac_equiv (x : W₁ × W₂) : e (equiv x) = e₁ x.1 * e₂ x.2

variable (R : Rep H X) [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂]
  (S : H.OrthogonalSum H₁ H₂ e) [he : H.IsVacuum μ e]
  (v : Model H₁) (w : Model H₂) (x : W) (f : X)

/-- The orthogonal sum `S` as an orthogonal sum of Tau Ceti. -/
def OrthogonalSum.toTau : H.toDatum.OrthogonalSum H₁.toDatum H₂.toDatum e e₁ e₂ :=
  ⟨S.equiv, S.beta_equiv, S.vac_equiv⟩

/-! ### Wiener's bound -/

/-- If `B ⊆ W₁` contains `-a + b` for all `a, b ∈ K` and `φ : I →+ W₁` is an additive group
homomorphism, then every point `y : W₁` lies in at most `(φ ⁻¹' B).encard` of the translates
`(· - φ i) ⁻¹' K`. -/
private lemma encard_preimage_sub_le {W₁ I : Type*} [AddCommGroup W₁] [AddGroup I]
    {K B : Set W₁} (mem_B : ∀ a ∈ K, ∀ b ∈ K, -a + b ∈ B) (φ : I →+ W₁) (y : W₁) :
    {i : I | y ∈ (· - φ i) ⁻¹' K}.encard ≤ (φ ⁻¹' B).encard := by
  -- If `y` lies in the translates of `K` by `φ i` and `φ i₀`, then `φ (i - i₀)` lies in `B`.
  obtain h_empty | ⟨i₀, hi₀⟩ := {i : I | y ∈ (· - φ i) ⁻¹' K}.eq_empty_or_nonempty
  · rw [h_empty, encard_empty]
    exact zero_le
  · have h_mem (i : I) (hi : y - φ i ∈ K) : φ (i - i₀) ∈ B := by
      simpa using mem_B (y - φ i) hi (y - φ i₀) hi₀
    exact encard_le_encard_of_injOn (f := (· - i₀)) h_mem sub_left_injective.injOn

/-- For a bounded linear map `T : Model H →L[ℂ] X`, vectors `u, v₀ : Model H`, and `x, y : W`,
`‖u (-x)‖ₑ * ‖T (heisenbergOp y v₀)‖ₑ ≤ ∫⁻ z, ‖v₀ z‖ₑ * ‖T (heisenbergOp (z + (y + x)) u)‖ₑ ∂μ`. -/
private lemma IsVacuum.enorm_mul_enorm_heisenbergOp_le (T : Model H →L[ℂ] X) (u v₀ : Model H)
    (x y : W) :
    ‖u (-x)‖ₑ * ‖T (heisenbergOp y v₀)‖ₑ ≤
      ∫⁻ z : W, ‖v₀ z‖ₑ * ‖T (heisenbergOp (z + (y + x)) u)‖ₑ ∂μ := by
  -- By `integrated_eq_smul`, `∫ v₀ z • heisenbergOp(z) heisenbergOp(x) u dz` is `v₀` times the
  -- value of `heisenbergOp(x) u` at `0`, which has norm `‖u (-x)‖`; apply `T ∘ heisenbergOp(y)`.
  have h_bound :
      ‖(T ∘L heisenbergOp y) (heisenbergRep.integrated v₀ (heisenbergOp x u))‖ₑ ≤
        ∫⁻ z : W,
          ‖v₀ z • (T ∘L heisenbergOp y) (heisenbergOp z (heisenbergOp x u))‖ₑ ∂μ := by
    rw [heisenbergRep.map_integrated_eq_integral (T ∘L heisenbergOp y)]
    exact eNorm_integral_le_lintegral_eNorm _
  simpa [norm_smul, ← ofReal_norm, add_left_comm, mul, norm_eq_one] using h_bound

omit [CompleteSpace X] in
/-- If `‖T (heisenbergOp (z + κ s) u)‖ₑ = ‖g (t z + s)‖ₑ` with `∫⁻ s, ‖g s‖ₑ ∂μ₁ = M`, then
`∫⁻ s, ∫⁻ z, ‖v₀ z‖ₑ * ‖T (heisenbergOp (z + κ s) u)‖ₑ ∂μ ∂μ₁ = M * ‖v₀‖ₑ`. -/
private lemma IsVacuum.lintegral_lintegral_enorm_heisenbergOp [LocallyCompactSpace W]
    [LocallyCompactSpace W₁] (T : Model H →L[ℂ] X) {u : Model H} (κ : W₁ →ₜ+ W) {g : W₁ → X}
    (t : W → W₁)
    (h_enorm_eq : ∀ (z : W) (s : W₁), ‖T (heisenbergOp (z + κ s) u)‖ₑ = ‖g (t z + s)‖ₑ)
    {M : NNReal} (hM : ∫⁻ s : W₁, ‖g s‖ₑ ∂μ₁ = M) (v₀ : Model H) :
    ∫⁻ s : W₁, ∫⁻ z : W, ‖v₀ z‖ₑ * ‖T (heisenbergOp (z + κ s) u)‖ₑ ∂μ ∂μ₁ = M * ‖v₀‖ₑ := by
  -- The norm of a model vector is its `L¹` norm.
  have h_norm_toL1 : ‖Integrable.toL1 (v₀ : W → ℂ) v₀.integrable‖ₑ = ‖v₀‖ₑ := rfl
  -- For fixed `z` the integral over `s` is that of a translate of `g`.
  have h_inner (z : W) :
      ∫⁻ s : W₁, ‖v₀ z‖ₑ * ‖T (heisenbergOp (z + κ s) u)‖ₑ ∂μ₁ = M * ‖v₀ z‖ₑ := by
    simp_rw [h_enorm_eq]
    rw [lintegral_const_mul' _ _ eNorm_ne_top, lintegral_add_left_eq_self (‖g ·‖ₑ), hM, mul_comm]
  calc ∫⁻ s : W₁, ∫⁻ z : W, ‖v₀ z‖ₑ * ‖T (heisenbergOp (z + κ s) u)‖ₑ ∂μ ∂μ₁
    _ = ∫⁻ z : W, ∫⁻ s : W₁, ‖v₀ z‖ₑ * ‖T (heisenbergOp (z + κ s) u)‖ₑ ∂μ₁ ∂μ :=
      (lintegral_lintegral_swap (by fun_prop)).symm
    _ = M * ∫⁻ z : W, ‖v₀ z‖ₑ ∂μ := by
      simp_rw [h_inner]
      exact lintegral_const_mul' _ _ coe_ne_top
    _ = M * ‖v₀‖ₑ := by rw [← h_norm_toL1, Integrable.eNorm_toL1]

/-- For a Heisenberg group `H` on `W` (with Haar measure `μ`) with vacuum `e`, a complex Banach
space `X`, a bounded linear map `T : Model H →L[ℂ] X` on its model space, a locally compact
Hausdorff topological group `W₁` (with Haar measure `μ₁`), and a continuous homomorphism
`κ : W₁ →ₜ+ W`, suppose `u : Model H`, `g : W₁ → X` with `∫⁻ s, ‖g s‖ₑ ∂μ₁ = M`, and
`t : W → W₁` satisfy `‖T (heisenbergOp (z + κ s) u)‖ₑ = ‖g (t z + s)‖ₑ` for all `z : W` and
`s : W₁`. Let `K ⊆ W₁` be compact, `B ⊆ W₁` contain `-a + b` for all `a, b ∈ K`, and `r : ℕ`
satisfy `1 < r * ∫⁻ s in K, ‖u (-κ s)‖ₑ ∂μ₁`. If an additive group homomorphism `φ : I →+ W₁`
satisfies `(φ ⁻¹' B).encard = N` for some `N : ℕ`, then for every `v₀ : Model H`,
`∑' i : I, ‖T (heisenbergOp (κ (φ i)) v₀)‖ₑ ≤ N * (r * M) * ‖v₀‖ₑ`. -/
private lemma IsVacuum.tsum_enorm_heisenbergOp_le [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [T2Space W₁] (T : Model H →L[ℂ] X) {u : Model H} (κ : W₁ →ₜ+ W) {g : W₁ → X} (t : W → W₁)
    (h_enorm_eq : ∀ (z : W) (s : W₁), ‖T (heisenbergOp (z + κ s) u)‖ₑ = ‖g (t z + s)‖ₑ)
    {K B : Set W₁} (hK : IsCompact K) (mem_B : ∀ a ∈ K, ∀ b ∈ K, -a + b ∈ B)
    {r : ℕ} (hr : 1 < r * ∫⁻ s in K, ‖u (-κ s)‖ₑ ∂μ₁)
    {M : NNReal} (hM : ∫⁻ s : W₁, ‖g s‖ₑ ∂μ₁ = M)
    {I : Type*} [AddGroup I] (φ : I →+ W₁) (v₀ : Model H) {N : ℕ}
    (hN : (φ ⁻¹' B).encard = N) :
    ∑' i : I, ‖T (heisenbergOp (κ (φ i)) v₀)‖ₑ ≤ N * (r * M) * ‖v₀‖ₑ := by
  -- Put `G s = ∫ ‖v₀ z‖ ‖T heisenbergOp(z + κ s) u‖ dz`, so that `∫ G = M ‖v₀‖`. The value at `y`
  -- is bounded by a multiple of the integral of `G` over `y + K`, and a point lies in at most
  -- `N = #φ⁻¹(B)` of the translates `φ i + K`.
  have h_encard_le (y : W₁) : {i : I | y ∈ (· - φ i) ⁻¹' K}.encard ≤ N :=
    hN ▸ encard_preimage_sub_le mem_B φ y
  let G (s : W₁) : ℝ≥0∞ := ∫⁻ z : W, ‖v₀ z‖ₑ * ‖T (heisenbergOp (z + κ s) u)‖ₑ ∂μ
  have G_int : ∫⁻ s : W₁, G s ∂μ₁ = M * ‖v₀‖ₑ :=
    lintegral_lintegral_enorm_heisenbergOp T κ t h_enorm_eq hM v₀
  -- Multiply `enorm_mul_enorm_heisenbergOp_le` by `r`, integrate over `s ∈ K` and use `hr`.
  have h_enorm_le_setLIntegral (i : I) :
      ‖T (heisenbergOp (κ (φ i)) v₀)‖ₑ ≤ r * ∫⁻ s in (· - φ i) ⁻¹' K, G s ∂μ₁ := by
    grw [← (measurePreserving_add_left μ₁ (φ i)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft (φ i)), ← one_mul ‖T (heisenbergOp (κ (φ i)) v₀)‖ₑ, hr,
      mul_assoc, lintegral_mul_const_le]
    gcongr
    · simp [preimage]
    · simpa only [G, map_add] using enorm_mul_enorm_heisenbergOp_le T u v₀ (κ _) (κ (φ i))
  calc ∑' i : I, ‖T (heisenbergOp (κ (φ i)) v₀)‖ₑ
    _ ≤ ∑' i : I, r * ∫⁻ s in (· - φ i) ⁻¹' K, G s ∂μ₁ :=
        tsum_le_tsum h_enorm_le_setLIntegral
    _ = r * ∫⁻ s : W₁, G s ∂.sum fun i : I ↦ μ₁.restrict ((· - φ i) ⁻¹' K) := by
      rw [lintegral_sum_measure, ENNReal.tsum_mul_left]
    _ ≤ r * ∫⁻ s : W₁, G s ∂N • μ₁ := by
      grw [sum_restrict_le (fun i ↦ measurable_sub_const (φ i) hK.measurableSet) h_encard_le,
        μ₁.restrict_le_self]
    _ = N * (r * M) * ‖v₀‖ₑ := by simp [G_int, mul_assoc, mul_left_comm]

/-- Wiener's bound. Let `T` be a bounded map from the model space of the vacuum `e` to a space `X`,
and let `W` act on the model space by `ρ = heisenbergOp`. Assume that a vector `u` has `u 0 ≠ 0`,
that `W₁` is Hausdorff, that `κ : W₁ → W` is a continuous homomorphism, and that
`‖T ρ(z + κ x) u‖ = ‖g (t z + x)‖` for all `z` in `W` and `x` in `W₁`, with an integrable `g` on
`W₁` and some function `t : W → W₁`. Then there are a compact set `B` in `W₁` and a constant `M`
with the following property. For every additive group `I`, every homomorphism `φ : I → W₁` and
every `v`, the sum over `i` of `‖T ρ(κ (φ i)) v‖` is at most `M ‖v‖` times the number of `i` with
`φ i ∈ B`. -/
lemma IsVacuum.wiener_bound [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [T2Space W₁] (T : Model H →L[ℂ] X) {u : Model H} (hu : u 0 ≠ 0)
    (κ : W₁ →ₜ+ W) {g : W₁ → X} (hg : Integrable g μ₁) (t : W → W₁)
    (h_enorm_eq : ∀ (z : W) (x : W₁), ‖T (heisenbergOp (z + κ x) u)‖ₑ = ‖g (t z + x)‖ₑ) :
    ∃ B : Set W₁,
      IsCompact B ∧
      ∃ M : NNReal, ∀ {I : Type*} [AddGroup I] (φ : I →+ W₁) (v : Model H),
        ∑' i : I, ‖T (heisenbergOp (κ (φ i)) v)‖ₑ ≤ (φ ⁻¹' B).encard * M * ‖v‖ₑ := by
  -- Choose a compact neighbourhood `K` of `0`, put `B = -K + K`, choose `r` and `M`, and apply
  -- `tsum_enorm_heisenbergOp_le` when `φ ⁻¹' B` is finite.
  obtain ⟨K, hK, hK₀⟩ : ∃ K : Set W₁, IsCompact K ∧ K ∈ nhds 0 := exists_compact_mem_nhds 0
  obtain ⟨B, hB, mem_B⟩ : ∃ B : Set W₁, IsCompact B ∧ ∀ a ∈ K, ∀ b ∈ K, -a + b ∈ B :=
    ⟨_, hK.neg.add hK, fun a ha b hb ↦ add_mem_add (neg_mem_neg.mpr ha) hb⟩
  have u_cont : Continuous fun s : W₁ ↦ ‖u (-κ s)‖ₑ :=
    (continuous u).eNorm.comp (map_continuous κ).neg
  -- `u (-κ s) ≠ 0` for `s` near `0`, so the integral of its norm over `K` is positive.
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 1 < r * ∫⁻ s in K, ‖u (-κ s)‖ₑ ∂μ₁ := by
    refine exists_nat_mul_gt ((setLIntegral_pos_iff u_cont.measurable).mpr ?_).ne' one_ne_top
    have hu_zero : ‖u (-κ 0)‖ₑ ≠ 0 := by simpa using hu
    exact μ₁.measure_pos_of_mem_nhds ((u_cont.continuousAt.eventually_ne hu_zero).and hK₀)
  obtain ⟨M, hM⟩ : ∃ M : NNReal, ∫⁻ x : W₁, ‖g x‖ₑ ∂μ₁ = M :=
    ⟨_, (coe_toNNReal hg.hasFiniteIntegral.ne).symm⟩
  -- The constant is nonzero, so that the bound is trivial when `φ ⁻¹' B` is infinite.
  refine ⟨B, hB, r * M + 1, fun {I} _ φ v ↦ ?_⟩
  obtain hN | ⟨N, hN⟩ : (φ ⁻¹' B).encard = ⊤ ∨ ∃ N : ℕ, (φ ⁻¹' B).encard = N := by
    cases (φ ⁻¹' B).encard <;> simp
  · by_cases hv : v = 0 <;> simp [hN, hv]
  calc ∑' i : I, ‖T (heisenbergOp (κ (φ i)) v)‖ₑ
    _ ≤ N * (r * M) * ‖v‖ₑ :=
      he.tsum_enorm_heisenbergOp_le T κ t h_enorm_eq hK mem_B hr hM φ v hN
    _ ≤ (φ ⁻¹' B).encard * (r * M + 1 : NNReal) * ‖v‖ₑ := by
      simp [hN, mul_le_mul_left, mul_le_mul_right]

/-! ### Tensor products along a splitting -/

/-- For a representation `R` of `H` on `X` and an orthogonal splitting `S` with `φ = S.equiv`, the
representation x ↦ R.ρ(φ(x, 0)) of `H₁` on `X`. -/
@[local simp]
def Rep.left : H₁.Rep X where
  ρ x := R.ρ (S.equiv (x, 0))
  mul := by simp [mul, OrthogonalSum.beta_equiv, ← map_add]
  norm_map := by simp [norm_map]
  cont := by fun_prop

/-- For a representation `R` of `H` on `X` and an orthogonal splitting `S` with `φ = S.equiv`, the
representation x ↦ R.ρ(φ(0, x)) of `H₂` on `X`. -/
@[local simp]
def Rep.right : H₂.Rep X where
  ρ x := R.ρ (S.equiv (0, x))
  mul := by simp [mul, OrthogonalSum.beta_equiv, ← map_add]
  norm_map := by simp [norm_map]
  cont := by fun_prop

namespace OrthogonalSum

/-- The tensor product of model vectors, a bounded bilinear map
`Model H₁ →L[ℂ] Model H₂ →L[ℂ] Model H`. With `φ = S.equiv`, it sends `v`, `w` to the iterated
integral `∫ v(y₁) ρ(φ(y₁, 0)) (∫ w(y₂) ρ(φ(0, y₂)) e dμ₂) dμ₁`, where `ρ` acts on the model space of
`e`. As a function it is `φ(x₁, x₂) ↦ v x₁ * w x₂`, see
`New.Heisenberg.OrthogonalSum.tmul_apply`. -/
noncomputable def tmul : Model H₁ →L[ℂ] Model H₂ →L[ℂ] Model H :=
  ((heisenbergRep.left S).integrated.flip ∘L (heisenbergRep.right S).integrated.flip vacElem).flip

/-- Let `S` split `H` along `S.equiv : W₁ × W₂ ≃ W`, with `e` the product of the vacua `e₁` (for
`μ₁`) and `e₂` (for `μ₂`). Then `e` is a vacuum for `H` and the image of `μ₁ × μ₂` under
`S.equiv`. -/
lemma isVacuum [LocallyCompactSpace W₁] [LocallyCompactSpace W₂] :
    H.IsVacuum ((μ₁.prod μ₂).map S.equiv) e := by
  have h := S.toTau.isVacuum (isVacuum_toDatum (he := ‹IsVacuum H₁ μ₁ e₁›))
    (isVacuum_toDatum (he := ‹IsVacuum H₂ μ₂ e₂›))
  exact ⟨h.continuous, h.apply_zero, h.apply_neg, h.conj_apply, h.integral_mul_apply, h.integrable⟩

/-- A vacuum fixes the normalisation of the Haar measure, so `S.equiv` carries `μ₁ × μ₂` to `μ`. -/
lemma measurePreserving_equiv [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] : MeasurePreserving S.equiv (μ₁.prod μ₂) μ where
  measurable := by fun_prop
  map_eq :=
    addHaar_eq_of_integral_eq_one he.integral_norm_sq_eq_one S.isVacuum.integral_norm_sq_eq_one

omit [CompleteSpace X] in
lemma integral_eq_integral_prod [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] (f : W → X) :
    ∫ x : W, f x ∂μ = ∫ x : W₁ × W₂, f (S.equiv x) ∂μ₁.prod μ₂ := by
  rw [← S.measurePreserving_equiv.map_eq]
  exact S.equiv.isClosedEmbedding.integral_map f

/-- Integrate a product of functions on the two factors of an orthogonal sum. -/
private lemma integral_eq_mul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] (F : W → ℂ) (f₁ : W₁ → ℂ) (f₂ : W₂ → ℂ)
    (h : ∀ x : W₁ × W₂, F (S.equiv x) = f₁ x.1 * f₂ x.2) :
    ∫ x, F x ∂μ = (∫ a, f₁ a ∂μ₁) * ∫ b, f₂ b ∂μ₂ := by
  rw [S.integral_eq_integral_prod]
  simp_rw [h]
  exact integral_prod_mul _ _

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
/-- Let `S` be an orthogonal sum, that is, an isomorphism φ = `S.equiv` : W₁ × W₂ → W of topological
groups under which β and e are the products β₁β₂ and e₁e₂. Let v and w lie in the model spaces of e₁
and e₂, the integrable functions reproduced by e₁ and e₂. Read through φ, the tensor product
`S.tmul v w` is the function (x₁, x₂) ↦ v x₁ * w x₂, so its value at x is
v((φ⁻¹x).1) · w((φ⁻¹x).2). -/
@[local simp]
lemma tmul_apply : S.tmul v w x = v (S.equiv.symm x).1 * w (S.equiv.symm x).2 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := S.equiv.surjective x
  -- The translate of the vacuum by `S.equiv (y₁, y₂)` is the product of the two reproducing
  -- kernels, so the double integral that defines `S.tmul` reproduces `v` at `a` and `w` at `b`.
  have h_kernel (y₁ : W₁) (y₂ : W₂) :
      (heisenbergRep.left S).ρ y₁ ((heisenbergRep.right S).ρ y₂ vacElem) (S.equiv (a, b)) =
        H₁.β y₁ a * e₁ (a - y₁) * (H₂.β y₂ b * e₂ (b - y₂)) := by
    simp [mul, beta_equiv, ← map_add, ← map_sub, vac_equiv, mul_mul_mul_comm]
  have h_inner (y₂ : W₂) :
      (heisenbergRep.left S).integrated v ((heisenbergRep.right S).ρ y₂ vacElem) (S.equiv (a, b)) =
        v a * (H₂.β y₂ b * e₂ (b - y₂)) := by
    rw [← valueAt_apply, map_integrated_eq_integral, ← v.integral_mul_beta_mul_eq a,
      ← integral_mul_const]
    simp_rw [valueAt_apply, h_kernel, smul_eq_mul, mul_assoc]
  rw [S.equiv.symm_apply_apply]
  calc S.tmul v w (S.equiv (a, b))
    _ = ∫ y₂ : W₂, w y₂ * (heisenbergRep.left S).integrated v
          ((heisenbergRep.right S).ρ y₂ vacElem) (S.equiv (a, b)) ∂μ₂ :=
      (heisenbergRep.right S).map_integrated_eq_integral
        (valueAt (S.equiv (a, b)) ∘L (heisenbergRep.left S).integrated v) w vacElem
    _ = v a * ∫ y₂ : W₂, w y₂ * (H₂.β y₂ b * e₂ (b - y₂)) ∂μ₂ := by
      simp_rw [h_inner, ← integral_const_mul, mul_left_comm (v a)]
    _ = v a * w b := by rw [w.integral_mul_beta_mul_eq b]

open scoped ComplexConjugate in
/-- Let `S` be an orthogonal sum, that is, an isomorphism φ: W₁ × W₂ → W of topological groups under
which β and e are the products β₁β₂ and e₁e₂. The tensor product `S.tmul` of model vectors (elements
of the reproducing spaces of e₁ and e₂) is multiplicative for the inner products ⟨v, w⟩ = ∫ conj(v)
w dμ: `⟨v ⊗ w, v' ⊗ w'⟩ = ⟨v, v'⟩ ⟨w, w'⟩`. -/
lemma modelInner_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] (v v' : Model H₁) (w w' : Model H₂) :
    modelInner (S.tmul v w) (S.tmul v' w') = modelInner v v' * modelInner w w' :=
  S.toTau.innerSL_tmul v v' w w'

/-- The product rule for the Weil representation of an orthogonal sum. Identify `W` with
`W₁ × W₂` by `S.equiv`, and let `A`, `A₁`, `A₂` be actions with cocycle 1 of groups `G`, `G₁`,
`G₂` on `W`, `W₁`, `W₂`. If `g` acts as `(g₁, g₂)` and its multiplier is the product of theirs,
then the Weil operator of `g` is the tensor product of those of `g₁` and `g₂`. -/
lemma weilRep_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] {G G₁ G₂ : Type*} [Group G] [TopologicalSpace G]
    [DistribMulAction G W] [ContinuousSMul G W] [Group G₁] [TopologicalSpace G₁]
    [DistribMulAction G₁ W₁] [ContinuousSMul G₁ W₁] [Group G₂] [TopologicalSpace G₂]
    [DistribMulAction G₂ W₂] [ContinuousSMul G₂ W₂] (A : H.MultiplierAction μ e G)
    (A₁ : H₁.MultiplierAction μ₁ e₁ G₁) (A₂ : H₂.MultiplierAction μ₂ e₂ G₂) {g : G} {g₁ : G₁}
    {g₂ : G₂} (h_delta_eq : Δ A g = Δ A₁ g₁ * Δ A₂ g₂)
    (h_smul_equiv : ∀ x : W₁ × W₂, g • S.equiv x = S.equiv (g₁ • x.1, g₂ • x.2)) (v : Model H₁)
    (w : Model H₂) :
    weilRep A g (S.tmul v w) = S.tmul (weilRep A₁ g₁ v) (weilRep A₂ g₂ w) := by
  rw [weilRep_eq_weilRep, weilRep_eq_weilRep, weilRep_eq_weilRep]
  exact S.toTau.weilRep_tmul v w A.toMultiplier A₁.toMultiplier A₂.toMultiplier _ _ _ h_delta_eq
    h_smul_equiv

end OrthogonalSum

/-- Integrating `v ⊗ w` against `R` is integrating `w` against the restriction `R.right S` of `R` to
`W₂`, then `v` against its restriction `R.left S` to `W₁`. -/
lemma Rep.integrated_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] :
    R.integrated (S.tmul v w) f = (R.left S).integrated v ((R.right S).integrated w f) := by
  -- Rewrite the LHS via Fubini's theorem and simplify the iterated integral on the RHS.
  rw [integrated_apply, (R.left S).integrated_apply, S.integral_eq_integral_prod]
  simp_rw [S.tmul_apply, S.equiv.symm_apply_apply]
  rw [integral_prod (fun x : W₁ × W₂ ↦ (v x.1 * w x.2) • R.ρ (S.equiv x) f)
    ((v.integrable.mul_prod w.integrable).smul_bdd ‖f‖ (by fun_prop) (by simp [norm_map]))]
  simp_rw [map_integrated_eq_integral, ← integral_smul, smul_smul]
  simp [mul, OrthogonalSum.beta_equiv, ← map_add]

namespace OrthogonalSum

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
/-- Let `S` be an orthogonal sum: an isomorphism φ : W₁ × W₂ ≃ W of topological groups under which
β = β₁β₂ and e = e₁e₂. Then the tensor product `S.tmul`, which sends `v`, `w` to the function φ(x₁,
x₂) ↦ v(x₁) w(x₂) in `Model H`, takes the pair of vacua `vacElem` (e₁ and e₂) to the vacuum
`vacElem` (e). -/
lemma tmul_vacElem : S.tmul vacElem vacElem = vacElem := by
  simp [tmul_apply, ← S.vac_equiv, IsVacuum.ext_iff]

/-- Let `S` be an orthogonal sum φ : W₁ × W₂ ≃ W, under which β = β₁β₂ and e = e₁e₂, and let
v ⊗ w = `S.tmul v w` be the model vector φ(x₁, x₂) ↦ v(x₁) w(x₂). Then ρ(x) of `v ⊗ w` is ρ₁(x₁)
v ⊗ ρ₂(x₂) w, where (x₁, x₂) = `S.equiv.symm x` and ρ(x) is `heisenbergOp x`, v ↦ (z ↦ β(x,z)
v(z − x)). -/
lemma heisenbergOp_tmul :
    IsVacuum.heisenbergOp x (S.tmul v w) =
      S.tmul (IsVacuum.heisenbergOp (S.equiv.symm x).1 v)
        (IsVacuum.heisenbergOp (S.equiv.symm x).2 w) := by
  simp [tmul_apply, map_sub, mul_mul_mul_comm, ← S.beta_equiv, IsVacuum.ext_iff]

/-- A translate of the vacuum is the product of translates of the two vacua. -/
lemma heisenbergOp_equiv_vacElem (a : W₁) (b : W₂) :
    IsVacuum.heisenbergOp (S.equiv (a, b)) vacElem =
      S.tmul (IsVacuum.heisenbergOp a vacElem) (IsVacuum.heisenbergOp b vacElem) := by
  simp only [vacElem_eq_vacuum]
  exact S.toTau.heisenbergRep_equiv_vacuum a b

/-- Restriction of functions to `W₂` along `φ = S.equiv` is a bounded map `r` from the model of `e`
to the model of `e₂`, and ∫ v(y) ρ(φ(y, 0)) u dμ₁(y) = v ⊗ r u for `v` in the model of `e₁` and
`u` in the model of `e`. -/
lemma exists_restriction :
    ∃ r : Model H →L[ℂ] Model H₂,
      (∀ (u : Model H) (b : W₂), r u b = u (S.equiv (0, b))) ∧
      ∀ (v : Model H₁) (u : Model H), (heisenbergRep.left S).integrated v u = S.tmul v (r u) := by
  -- The integrated actions of `heisenbergRep.left S` and of its Tau Ceti counterpart agree.
  obtain ⟨r, hr, h_integrated⟩ := S.toTau.exists_restriction (μ := μ) (μ₁ := μ₁) (μ₂ := μ₂)
  refine ⟨r, hr, fun v u ↦ ext fun x ↦ ?_⟩
  have h := congr(TauCeti.ReproducingModel.evalCLM x $(h_integrated v u))
  simp only [TauCeti.HeisenbergDatum.Representation.map_integrated,
    TauCeti.HeisenbergDatum.Representation.restrictLeft_apply,
    TauCeti.ReproducingModel.evalCLM_apply] at h
  rw [← valueAt_apply, Rep.map_integrated_eq_integral]
  simp only [valueAt_apply]
  exact h

end OrthogonalSum

end New.Heisenberg

/-!
## Transport of the model along a linear or conjugate linear isomorphism

Let `e`, `e'` be vacua (`New.Heisenberg.IsVacuum`) for Heisenberg cocycles on `W`, `W'`, and let
`φ : W' ≃ W` be an isomorphism of topological groups that matches the vacua and matches the cocycles
up to `σ`, the identity or the conjugation of `ℂ`. `New.Heisenberg.IsVacuum.transport` is the
`σ`-semilinear map `v ↦ σ ∘ v ∘ φ` between the models `New.Heisenberg.IsVacuum.Model` (integrable
functions reproduced by the vacuum kernel); `New.Heisenberg.IsVacuum.map_integral_and_map_vacuum` is
the change of variables behind it.
-/

section ModelTransport

open MeasureTheory Measure Complex

namespace New.Heisenberg.IsVacuum

variable {W W' : Type*} [AddCommGroup W] [TopologicalSpace W] [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] [LocallyCompactSpace W]
  [AddCommGroup W'] [TopologicalSpace W'] [MeasurableSpace W'] [IsTopologicalAddGroup W']
  [BorelSpace W']
  {H : Heisenberg W} {μ : Measure W} {e : W → ℂ} {H' : Heisenberg W'} {μ' : Measure W'}
  {e' : W' → ℂ} [IsAddHaarMeasure μ] [IsAddHaarMeasure μ'] [he : IsVacuum H μ e]
  [he' : IsVacuum H' μ' e'] {σ : ℂ →+* ℂ} [RingHomIsometric σ] {φ : W' ≃ₜ+ W}

include he he'

variable (H H') in
/-- Let `e`, `e'` be vacua for the Haar measures `μ`, `μ'`. An isomorphism of topological groups
`φ : W' ≃ W` with `e ∘ φ = e'` carries `μ'` to `μ`. -/
lemma measurePreserving_equiv (hφ : ∀ x : W', e (φ x) = e' x) : MeasurePreserving φ μ' μ :=
  TauCeti.ReproducingModel.measurePreserving_of_vacuum (β := H.toDatum) (β' := H'.toDatum) μ μ' hφ

variable (H H') in
/-- Let `e`, `e'` be vacua for the Haar measures `μ`, `μ'`. Change of variables along an isometric
ring map `σ` of `ℂ` (the identity or the conjugation) and an isomorphism `φ : W' ≃ W` with
`e ∘ φ = e'`: `σ (∫ f dμ) = ∫ σ ∘ f ∘ φ dμ'` for every `f`. -/
lemma map_integral_eq_integral_comp_equiv (hφ : ∀ x : W', e (φ x) = e' x) (f : W → ℂ) :
    σ (integral μ f) = ∫ x : W', σ (f (φ x)) ∂μ' := by
  -- `φ` preserves the measures, and `σ`, the identity or the conjugation, commutes with integrals.
  rw [← (measurePreserving_equiv H H' hφ).integral_comp φ.measurableEmbedding f]
  rcases ringHom_eq_id_or_conj_of_continuous σ.isometry.continuous with rfl | rfl
  · simp
  · simp [integral_conj]

omit he in
variable (H' μ') in
omit [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  [LocallyCompactSpace W] [IsTopologicalAddGroup W'] [BorelSpace W'] [IsAddHaarMeasure μ'] in
/-- For an isometric ring map `σ` of `ℂ` and `φ : W' ≃ W` with `e ∘ φ = e'`, also `σ ∘ e ∘ φ = e'`,
as the vacuum `e'` of `H'` and `μ'` is real-valued. -/
lemma map_vacuum_comp_equiv (hφ : ∀ x : W', e (φ x) = e' x) (x : W') : σ (e (φ x)) = e' x := by
  rcases ringHom_eq_id_or_conj_of_continuous σ.isometry.continuous with rfl | rfl
  · simp [hφ]
  · simp [hφ, he'.conj_apply]

variable (H H') in
/-- Change of variables along an isometric ring map `σ` and a topological group isomorphism
`φ : W' ≃ W` that matches the vacua. -/
lemma map_integral_and_map_vacuum
    (hφ : ∀ x : W', e (φ x) = e' x) :
    (∀ f : W → ℂ, σ (integral μ f) = ∫ x : W', σ (f (φ x)) ∂μ') ∧
      ∀ x : W', σ (e (φ x)) = e' x :=
  ⟨map_integral_eq_integral_comp_equiv H H' hφ, map_vacuum_comp_equiv H' μ' hφ⟩

variable [SecondCountableTopology W']

/-- For a topological isomorphism `φ : W' ≃ W` matching the vacua and, up to `σ`, the
bicharacters, the continuous `σ`-semilinear map `v ↦ σ ∘ v ∘ φ` between the reproducing spaces. -/
noncomputable def transport (hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) : Model H →SL[σ] Model H' :=
  TauCeti.ReproducingModel.transport μ μ' hβ hφ

/-- The transport of `v` along `φ` takes the value `σ (v (φ x))` at `x`. -/
@[simp]
lemma transport_apply (hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) (v : Model H) (x : W') :
    transport hβ hφ v x = σ (v (φ x)) :=
  TauCeti.ReproducingModel.transport_apply hβ hφ v x

end New.Heisenberg.IsVacuum

end ModelTransport

end
