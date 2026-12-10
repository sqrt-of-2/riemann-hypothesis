module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.PiTensorProduct
public import Lib.Speed
public import TauCeti.Analysis.HeisenbergModel.Model

/-!
# Heisenberg cocycles, vacua, the reproducing model and Schur's lemma

This file sets up an abstract setting for the Weil representation that covers the real places
and the adeles. The data are a topological abelian group `W` with a measure `μ`, a Heisenberg
cocycle `β` on `W`, and a vacuum `e` for it. It also defines multiplier actions of a group `G` on
`W`. The vacuum defines a space of integrable functions reproduced by a kernel, on which `W` acts
by a Heisenberg representation `ρ`. Superposition and Schur's lemma hold for this model.

The model and its theory are those of Tau Ceti (`TauCeti.ReproducingModel`), read through
`New.Heisenberg.toDatum`; this file states them in the notation of the rest of the project.

## Main definitions and results

* `New.Heisenberg W`: a continuous alternating bicharacter `β`, the cocycle of a Heisenberg group.
* `New.Heisenberg.IsVacuum`: a function `e` on `W` that plays the part of the matrix coefficient of
  a vacuum vector (a Gaussian, or a lattice indicator times a semicharacter).
* `New.Heisenberg.MultiplierAction`: a group `G` acting on `W` by symmetries, with a multiplier `Δ`
  that turns a double integral of `e` and `β` attached to the action into a given `c` (by default
  `1`).
* `New.Heisenberg.IsVacuum.Model`: integrable v with v x = ∫ v y β(y, x) e(x - y), a Banach space
  for the L¹ norm, with the representation `New.Heisenberg.IsVacuum.heisenbergRep`, the vector
  `New.Heisenberg.IsVacuum.vacElem` and the form `New.Heisenberg.IsVacuum.modelInner`.
* `New.Heisenberg.IsVacuum.integral_form_eq_mul_modelInner`: Schur's lemma. An invariant form
  given as an integral of bounded forms is a multiple of the inner product.

## Relation to the literature

Known; see `Lib.Weil.Construction.WeilOperators` for sources.
-/

@[expose] public section

noncomputable section

/-!
## Heisenberg cocycles, representations, vacua and multiplier actions

* `New.Heisenberg.Rep`: isometric operators `ρ x` with `ρ x ∘ ρ y = β x y • ρ (x + y)`.
* `New.Heisenberg.toDatum`, `New.Heisenberg.Rep.toRepresentation`: the same data as Tau Ceti's
  `TauCeti.HeisenbergDatum` and `TauCeti.HeisenbergDatum.Representation`.
-/

section Heisenberg

open MeasureTheory ComplexConjugate

variable (W : Type*) [AddCommGroup W] [TopologicalSpace W]

/-- A continuous function β on W × W, W an abelian group with a topology, with values of modulus
one, multiplicative in each variable, and β(x,x) = 1. -/
structure New.Heisenberg where
  /-- The bicharacter `β x y`, a complex-valued function on `W × W`. -/
  β : W → W → ℂ
  /-- `β` is multiplicative in its first variable. -/
  add_left (x x' y : W) : β (x + x') y = β x y * β x' y
  /-- `β` is multiplicative in its second variable. -/
  add_right (x y y' : W) : β x (y + y') = β x y * β x y'
  /-- `β` is alternating: it is `1` on the diagonal. -/
  self_eq_one (x : W) : β x x = 1
  /-- The values of `β` have modulus one. -/
  norm_eq_one (x y : W) : ‖β x y‖ = 1
  /-- `β` is jointly continuous on `W × W`. -/
  cont : Continuous fun p : W × W ↦ β p.1 p.2

namespace New.Heisenberg

variable {W} [MeasurableSpace W]
  (H : Heisenberg W) (μ : outParam (Measure W)) (e : outParam (W → ℂ))

/-- The bicharacter of `H` as a Heisenberg datum of Tau Ceti. -/
def toDatum : TauCeti.HeisenbergDatum W :=
  ⟨H.β, H.add_left, H.add_right, H.self_eq_one, H.norm_eq_one, H.cont⟩

/-- A representation of the Heisenberg datum `H`: linear isometries `ρ x`, `x : W`, of a complex
normed space `X`, with `ρ x ∘ ρ y = β x y • ρ (x + y)` and `(x, v) ↦ ρ x v` continuous. -/
structure Rep (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The operator `ρ x` on `X` attached to the vector `x` of `W`. -/
  ρ : W → X →L[ℂ] X
  /-- The Heisenberg relation `ρ x ∘ ρ y = β x y • ρ (x + y)`. -/
  mul (x y : W) (v : X) : ρ x (ρ y v) = β H x y • ρ (x + y) v
  /-- Each `ρ x` is an isometry. -/
  norm_map (x : W) (v : X) : ‖ρ x v‖ = ‖v‖
  /-- The map `(x, v) ↦ ρ x v` is jointly continuous on `W × X`. -/
  cont : Continuous fun p : W × X ↦ ρ p.1 p.2

/-- A representation of `H` as a representation of the Tau Ceti datum `H.toDatum`. -/
def Rep.toRepresentation {H : Heisenberg W} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (R : H.Rep X) : H.toDatum.Representation X :=
  ⟨R.ρ, R.mul, R.norm_map, R.cont⟩

/-- The function e: W → ℂ is a vacuum for β and μ: continuous, integrable, even, real-valued,
e(0) = 1, and ∫ e(z)e(x−y−z)β(z,y)β(z+y,x) dμ(z) = e(y)e(x). -/
class IsVacuum where
  /-- `e` is continuous. -/
  cont : Continuous e
  /-- `e` is normalized to take the value `1` at the origin. -/
  apply_zero : e 0 = 1
  /-- `e` is even. -/
  apply_neg (x : W) : e (-x) = e x
  /-- `e` is real-valued. -/
  conj_apply (x : W) : conj (e x) = e x
  /-- The key identity: the convolution of `e` with itself at `x - y`, twisted by
  `β z y * β (z + y) x`, is `e y * e x`. -/
  twisted_conv (y x : W) :
      ∫ z : W, e z * (β H z y * (β H (z + y) x * e (x - (z + y)))) ∂μ = e y * e x
  /-- `e` is integrable for `μ`. -/
  integrable : Integrable e μ

/-- A vacuum of `H` is a vacuum of the Tau Ceti datum `H.toDatum`. -/
instance IsVacuum.isVacuum_toDatum {H : Heisenberg W} {μ : Measure W} {e : W → ℂ}
    [he : H.IsVacuum μ e] : H.toDatum.IsVacuum μ e :=
  ⟨he.cont, he.integrable, he.apply_zero, he.apply_neg, he.conj_apply, he.twisted_conv⟩

/-- The action of G on W preserves β and μ, and a continuous multiplier Δ: G → ℂ has Δ(1) = 1,
Δ(g⁻¹) = conj Δ(g), Δ(g)Δ(h)Δ((gh)⁻¹) ∬ e(hx)e(ghy)β(x,y)e(x+y) = c(g,h). -/
structure MultiplierAction (G : Type*) [Group G] [TopologicalSpace G] [DistribMulAction G W]
    (c : G → G → ℂ := 1) where
  /-- The action of `G` on `W` preserves `β`. -/
  beta_smul (g : G) (x y : W) : β H (g • x) (g • y) = β H x y
  /-- The action of `G` on `W` preserves the measure `μ`. -/
  measurePreserving (g : G) : MeasurePreserving (g • ·) μ μ
  /-- The multiplier `Δ`, a complex-valued function on `G`. -/
  Δ : G → ℂ
  /-- The multiplier is continuous. -/
  continuous_delta : Continuous Δ
  /-- The multiplier is `1` at the identity. -/
  Δ_one : Δ 1 = 1
  /-- The multiplier takes inverses to complex conjugates. -/
  Δ_inv (g : G) : Δ g⁻¹ = conj (Δ g)
  /-- The double integral of `e (h • x) * e ((g * h) • y) * β x y * e (x + y)` times
  `Δ g * Δ h * Δ (g * h)⁻¹` is the prescribed value `c g h` (by default `1`). -/
  cocycle (g h : G) :
      Δ g * Δ h * Δ (g * h)⁻¹ *
        ∫ x : W, ∫ y : W, e (h • x) * e ((g * h) • y) * β H x y * e (x + y) ∂μ ∂μ = c g h

end New.Heisenberg

end Heisenberg

/-!
## First properties of cocycles and representations
-/

section HeisenbergBasic

open MeasureTheory Complex

namespace New.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (R : H.Rep X) (x y : W) (w : X) {mW : MeasurableSpace W} {μ : Measure W} {e : W → ℂ}

attribute [fun_prop] cont Rep.cont

@[simp]
lemma toDatum_apply : H.toDatum x y = H.β x y := rfl

/-- The cocycle coefficient `H.β x y` is nonzero for all elements `x, y`. -/
@[simp]
lemma beta_ne_zero : H.β x y ≠ 0 := H.toDatum.apply_ne_zero x y

/-- The cocycle `H.β 0 y` evaluated at zero on the left equals 1. -/
@[simp]
lemma beta_zero_left : H.β 0 y = 1 := H.toDatum.zero_apply y

/-- The product relation `H.β x y * H.β y x = 1` for the Heisenberg cocycle. -/
@[simp]
lemma beta_mul_beta : H.β x y * H.β y x = 1 := H.toDatum.apply_mul_apply_swap x y

/-- The cocycle `H.β y 0` evaluated at zero on the right equals 1. -/
@[simp]
lemma beta_zero_right : H.β y 0 = 1 := H.toDatum.apply_zero y

/-- Negating the first argument flips the multiplier: `H.β (-x) y = H.β y x`. -/
@[simp]
lemma beta_neg_left : H.β (-x) y = H.β y x := H.toDatum.neg_apply x y

@[simp]
lemma beta_neg_right : H.β x (-y) = H.β y x := H.toDatum.apply_neg x y

/-- Complex conjugation of `H.β x y` yields the transposed multiplier `H.β y x`. -/
@[simp]
lemma conj_beta : starRingEnd ℂ (H.β x y) = H.β y x := H.toDatum.conj_apply x y

/-- In a Heisenberg representation, `ρ 0` is the identity. -/
@[simp]
lemma Rep.rho_zero_apply : R.ρ 0 w = w := R.toRepresentation.zero_apply w

/-- A vacuum has `L²` norm one. -/
lemma IsVacuum.integral_norm_sq_eq_one (he : H.IsVacuum μ e) : ∫ x : W, ‖e x‖ ^ 2 ∂μ = 1 :=
  (isVacuum_toDatum (he := he)).integral_norm_sq_eq_one

/-- A vacuum is bounded by one in absolute value. -/
lemma IsVacuum.norm_le_one (he : H.IsVacuum μ e) : ‖e x‖ ≤ 1 :=
  (isVacuum_toDatum (he := he)).norm_le_one x

end New.Heisenberg

end HeisenbergBasic

/-!
## A Heisenberg representation twisted by a group element

A group `G` acting on `W` and preserving the bicharacter `β` (a part of
`New.Heisenberg.MultiplierAction`) twists any Heisenberg representation: `New.Heisenberg.Rep.moveBy`
is `x ↦ ρ (g • x)`.
-/

namespace New.Heisenberg.Rep

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W]
  {μ : MeasureTheory.Measure W} {e : W → ℂ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : H.Rep X)
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (A : H.MultiplierAction μ e G c) (g : G)

/-- The representation `x ↦ R.ρ (g • x)`; it is again a representation of `H` because `g` preserves
`β`. -/
@[simps]
def moveBy : H.Rep X where
  ρ := (R.ρ <| g • ·)
  mul := by simp [A.beta_smul, mul]
  norm_map := by simp [norm_map]
  cont := by fun_prop

end New.Heisenberg.Rep

/-!
## The L¹ reproducing model of a vacuum and Schur's lemma

* `New.Heisenberg.Rep.integrated`: the integrated action ∫ v y • R.ρ y f on any representation R.
* `New.Heisenberg.IsVacuum.map_eq_integral`, `New.Heisenberg.IsVacuum.hom_ext` (superposition):
  every v is the integral of the translates of the vacuum against v, so these translates determine
  bounded maps.
* `New.Heisenberg.IsVacuum.integrated_eq_smul`: in the model itself, the integrated action of v on
  w is w(0) • v.
-/

section Model

open MeasureTheory ComplexConjugate TauCeti.ReproducingModel

namespace New.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  (H : Heisenberg W) [MeasurableSpace W] {μ : Measure W}
  {e : W → ℂ} [he : IsVacuum H μ e]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The space of integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y), with the L¹ norm: the
reproducing model `TauCeti.ReproducingModel` of Tau Ceti. Its elements are continuous functions
on `W`, and it is a Banach space. We use it on second countable groups only, where the Heisenberg
operators act continuously. -/
abbrev IsVacuum.Model [SecondCountableTopology W] : Type _ := TauCeti.ReproducingModel H.toDatum μ e

variable {H} in
include he in
/-- The kernel β(y, x) e(x - y) of the reproducing identity of a vacuum e has norm at most one. -/
lemma IsVacuum.norm_beta_mul_le_one (x y : W) : ‖H.β y x * e (x - y)‖ ≤ 1 := by
  simpa [H.norm_eq_one] using he.norm_le_one (x - y)

variable {H} in
include he in
/-- Multiplication by the kernel β(y, x) e(x - y) does not increase the absolute value. -/
lemma IsVacuum.norm_mul_beta_mul_le (x y : W) (a : ℂ) : ‖a * (H.β y x * e (x - y))‖ ≤ ‖a‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg a) (norm_beta_mul_le_one x y)

variable [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]

/-- For an integrable f, the function y ↦ f(y) β(y, x) e(x - y) (f times the kernel of the
reproducing identity) is integrable: the kernel is continuous and has norm at most one. -/
lemma IsVacuum.integrable_mul_kernel (x : W) {f : W → ℂ} (hf : Integrable f μ) :
    Integrable (fun y : W ↦ f y * (H.β y x * e (x - y))) μ := by
  -- The kernel `H.β y x * e (x - y)` is continuous and of norm at most one.
  have h_cont : Continuous e := he.cont
  exact hf.mono (by fun_prop) (.of_forall fun y ↦ norm_mul_beta_mul_le x y (f y))

variable [μ.IsAddHaarMeasure]

/-- The complex subspace of integrable functions v on W satisfying the reproducing identity v(x) = ∫
v(y) β(y,x) e(x−y) dμ(y) for every x. -/
def IsVacuum.modelSubmodule : Submodule ℂ (W → ℂ) where
  carrier := {v : W → ℂ | Integrable v μ ∧ ∀ x : W, ∫ y : W, v y * (H.β y x * e (x - y)) ∂μ = v x}
  add_mem' := by simp_all [add_mul, integrable_mul_kernel, integral_add]
  zero_mem' := by simp
  smul_mem' := by simp_all [mul_assoc, Integrable.smul, integral_const_mul]

/-- The space of integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y), as a type; it carries the
L¹ norm. -/
def IsVacuum.Model : Type _ := ↥he.modelSubmodule

deriving instance AddCommGroup, Module ℂ for (he.Model)

-- An element of the model is read as a function on `W`.
instance : CoeFun he.Model fun _ ↦ W → ℂ := ⟨val⟩

/-- The complex-linear map sending a function in the reproducing space to its class in L¹(W, μ). -/
def IsVacuum.toL1 : he.Model →ₗ[ℂ] W →₁[μ] ℂ where
  toFun v := v.property.1.toL1
  map_add' := by tauto
  map_smul' := by tauto

instance : NormedAddCommGroup he.Model :=
  .induced _ _ he.toL1 fun v w h ↦ Subtype.ext <| funext fun x ↦ by
    -- functions that agree almost everywhere have the same reproducing integrals
    rw [← v.prop.2 x, ← w.prop.2 x]
    exact integral_congr_ae (.mul_right (by simp_all [IsVacuum.toL1, coe]))

instance : NormedSpace ℂ he.Model := .induced ..

namespace IsVacuum

variable {H} (x : W) (v w : Model H)

/-! ### The space and its norm -/

section

omit [μ.IsAddHaarMeasure]

@[simp]
lemma add_apply : (v + w) x = v x + w x := TauCeti.ReproducingModel.add_apply v w x

@[simp]
lemma smul_apply (c : ℂ) : (c • v) x = c * v x := TauCeti.ReproducingModel.smul_apply v x c

@[simp]
lemma zero_apply : (0 : Model H) x = 0 := TauCeti.ReproducingModel.zero_apply x

/-- An element of the model is a function in `modelSubmodule H`, and its value as such is its
value as a function. -/
lemma val_eq_coe : v.val = ⇑v := rfl

@[ext]
lemma ext {v w : Model H} : (∀ x : W, v x = w x) → v = w := TauCeti.ReproducingModel.ext

/-- For a vacuum `e` of `H` and `μ`, the model `Model H` is the space of integrable `v` with
v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y). The norm of the model is the L¹ norm ∫ ‖v x‖ dμ. -/
lemma norm_eq_integral_norm : ‖v‖ = ∫ x : W, ‖v x‖ ∂μ :=
  TauCeti.ReproducingModel.norm_eq_integral_norm v

/-- The functions in `modelSubmodule H` are the integrable v with v(x) = ∫ v(y) β(y,x) e(x−y) dμ(y)
for every x. -/
lemma mem_modelSubmodule {f : W → ℂ} : f ∈ he.modelSubmodule ↔
    Integrable f μ ∧ ∀ x : W, ∫ y : W, f y * (H.β y x * e (x - y)) ∂μ = f x := by
  refine ⟨fun hf ↦ ⟨TauCeti.ReproducingModel.integrable (⟨f, hf⟩ : Model H),
    TauCeti.ReproducingModel.integral_mul_kernel (⟨f, hf⟩ : Model H)⟩, fun h ↦ ?_⟩
  -- The element `mk f` of the model has `f` as its underlying function.
  let v : Model H := TauCeti.ReproducingModel.mk f h.1 h.2
  have h_eq : ⇑v = f := funext fun x ↦ TauCeti.ReproducingModel.mk_apply x f h.1 h.2
  rw [← h_eq]
  exact v.property

/-- An element of the model is an integrable function. -/
lemma Model.integrable : Integrable (⇑v) μ := TauCeti.ReproducingModel.integrable v

/-- The reproducing identity of an element v of the model: ∫ v(y) β(y, x) e(x - y) dμ(y) = v(x). -/
lemma Model.integral_mul_beta_mul_eq : ∫ y : W, v y * (H.β y x * e (x - y)) ∂μ = v x :=
  v.integral_mul_kernel x

/-! ### The representation, the vacuum vector and the inner product -/

/-- The function e itself, viewed as an element of the reproducing space it defines. -/
def vacElem : Model H :=
  ⟨e, mem_modelSubmodule.2 ⟨he.integrable, fun x ↦ by
    simpa [he.apply_zero] using he.twisted_conv 0 x⟩⟩

/-- The vacuum vector is the vacuum vector `TauCeti.ReproducingModel.vacuum` of Tau Ceti. -/
lemma vacElem_eq_vacuum : (vacElem : Model H) = vacuum :=
  ext fun x ↦ (vacuum_apply (β := H.toDatum) (μ := μ) (e := e) x).symm

/-- The continuous linear functional on `Model H` that evaluates an element at the point `x`. -/
def valueAt : Model H →L[ℂ] ℂ :=
  LinearMap.mkContinuous ⟨⟨(· x), (add_apply x · ·)⟩, fun c v ↦ smul_apply x v c⟩ 1 fun v ↦ by
    simpa using norm_apply_le v x

/-- The bounded sesquilinear form on the reproducing space sending (v, w) to ∫ conj(v) w dμ,
conjugate-linear in the first argument. -/
def modelInner : Model H →L⋆[ℂ] Model H →L[ℂ] ℂ := innerSL

@[simp]
lemma valueAt_apply : valueAt x v = v x := rfl

@[simp]
lemma vacElem_apply : he.vacElem x = e x := rfl

end

/-- The Heisenberg representation on the model: y acts by the L¹ isometry that sends v to
x ↦ β(y, x) v(x - y), see `New.Heisenberg.IsVacuum.heisenbergOp_apply`. -/
def heisenbergRep : H.Rep he.Model :=
  let ϱ := TauCeti.ReproducingModel.heisenbergRep (β := H.toDatum) (μ := μ) (e := e)
  ⟨fun y ↦ ϱ y, ϱ.apply_apply, ϱ.norm_apply, ϱ.continuous_uncurry⟩

/-- For `x` in `W`, the bounded operator on the reproducing space sending `v` to the function
`z ↦ β x z * v (z - x)`. -/
abbrev heisenbergOp : Model H →L[ℂ] Model H := heisenbergRep.ρ x

@[simp]
lemma heisenbergOp_apply (y : W) : heisenbergOp y v x = H.β y x * v (x - y) :=
  heisenbergRep_apply v x y

omit [μ.IsAddHaarMeasure] in
/-- The function ‖v(·)‖² is integrable for v in the model: v is integrable and bounded by its
norm. -/
lemma integrable_norm_sq : Integrable (‖v ·‖ ^ 2) μ :=
  TauCeti.ReproducingModel.integrable_norm_sq v

omit [μ.IsAddHaarMeasure] in
@[local simp]
lemma modelInner_apply : modelInner v w = ∫ x : W, conj (v x) * w x ∂μ := innerSL_apply v w

omit [μ.IsAddHaarMeasure] in
/-- The inner product is Hermitian: conj ⟨v, w⟩ = ⟨w, v⟩. -/
lemma conj_modelInner : conj (modelInner v w) = modelInner w v := conj_innerSL v w

/-- The Heisenberg operators preserve the inner product of the model. -/
lemma modelInner_heisenbergOp :
    modelInner (heisenbergOp x v) (heisenbergOp x w) = modelInner v w :=
  innerSL_heisenbergRep v w x

/-- Reproducing property: for v in the reproducing space of a vacuum e and x in W, the inner
product ⟨ρ(x)vac, v⟩ equals v(x). -/
@[simp]
lemma modelInner_heisenbergOp_vacElem : modelInner (heisenbergOp x vacElem) v = v x := by
  rw [vacElem_eq_vacuum]
  exact innerSL_heisenbergRep_vacuum v x

omit [μ.IsAddHaarMeasure] in
/-- Expresses `modelInner v v` as the real `L²` integral `∫ x, ‖v x‖ ^ 2 ∂μ`, used in
`eq_zero_of_modelInner_self` to prove definiteness. -/
lemma modelInner_self : modelInner v v = ∫ x : W, ‖v x‖ ^ 2 ∂μ := by
  simp only [modelInner_apply, RCLike.conj_mul]
  -- The integrand is the real function `‖v x‖ ^ 2`, cast to `ℂ`.
  norm_cast

omit [μ.IsAddHaarMeasure] in
/-- The inner product of the model is definite: if ⟨v, v⟩ = 0, then v = 0. -/
lemma eq_zero_of_modelInner_self {v : he.Model} (h : he.modelInner v v = 0) : v = 0 :=
  eq_zero_of_innerSL_self h

end IsVacuum

omit [μ.IsAddHaarMeasure] in
/-- If a sequence `u : ℕ → he.Model` has summable norms, then its pointwise sum satisfies the
reproducing identity `∫ y, (∑' n, u n y) * (H.β y x * e (x - y)) = ∑' n, u n x` at every `x`. -/
private lemma tsum_reproducing_of_summable_norm {u : ℕ → he.Model}
    (hu : Summable fun n : ℕ ↦ ‖u n‖) (x : W) :
    ∫ y : W, (∑' n : ℕ, u n y) * (H.β y x * e (x - y)) ∂μ = ∑' n : ℕ, u n x := by
  -- Exchange the sum and the integral, then use the reproducing identity of each `u n`.
  have h_int_n (n : ℕ) : Integrable (fun y : W ↦ u n y * (H.β y x * e (x - y))) μ :=
    IsVacuum.integrable_mul_kernel H x (u n).integrable
  have h_norm_le (n : ℕ) : ∫ y : W, ‖u n y * (H.β y x * e (x - y))‖ ∂μ ≤ ‖u n‖ := by
    rw [IsVacuum.norm_eq_integral_norm (u n)]
    exact integral_mono (h_int_n n).norm (u n).integrable.norm
      fun y ↦ IsVacuum.norm_mul_beta_mul_le x y (u n y)
  have h_summable : Summable fun n : ℕ ↦ ∫ y : W, ‖u n y * (H.β y x * e (x - y))‖ ∂μ :=
    Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun y ↦ norm_nonneg _) h_norm_le hu
  calc ∫ y : W, (∑' n : ℕ, u n y) * (H.β y x * e (x - y)) ∂μ
      = ∫ y : W, ∑' n : ℕ, u n y * (H.β y x * e (x - y)) ∂μ := by simp_rw [tsum_mul_right]
    _ = ∑' n : ℕ, ∫ y : W, u n y * (H.β y x * e (x - y)) ∂μ :=
      (integral_tsum_of_summable_integral_norm h_int_n h_summable).symm
    _ = ∑' n : ℕ, u n x := tsum_congr fun n ↦ (u n).integral_mul_beta_mul_eq x

/-- The model is complete, hence a Banach space. -/
instance : CompleteSpace he.Model := by
  -- An absolutely summable series has a sum in `L¹`, which is represented by the pointwise sum;
  -- that function satisfies the reproducing identity, term by term.
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  have h_ae : ⇑(∑' n : ℕ, IsVacuum.toL1 H (u n)) =ᵐ[μ] fun x : W ↦ ∑' n : ℕ, u n x :=
    (Lp.coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hu)).trans
      ((ae_all_iff.mpr fun n ↦ (u n).integrable.coeFn_toL1).mono fun _ ↦ tsum_congr)
  have h_int : Integrable (fun x : W ↦ ∑' n : ℕ, u n x) μ := .congr (by fun_prop) h_ae
  let v : he.Model := ⟨fun x : W ↦ ∑' n : ℕ, u n x, h_int,
    tsum_reproducing_of_summable_norm H hu⟩
  have h_tsum_eq : ∑' n : ℕ, IsVacuum.toL1 H (u n) = IsVacuum.toL1 H v :=
    Lp.ext (h_ae.trans h_int.coeFn_toL1.symm)
  have h_sum : HasSum (fun n : ℕ ↦ IsVacuum.toL1 H (u n)) (IsVacuum.toL1 H v) := by
    rw [← h_tsum_eq]
    exact (Summable.of_norm (f := fun n ↦ IsVacuum.toL1 H (u n)) hu).hasSum
  -- The topology of the model is induced from `L¹`.
  exact ⟨v, ((Topology.IsInducing.hasSum_iff ⟨rfl⟩ u v).mp h_sum).tendsto_sum_nat⟩

variable {H} [CompleteSpace X]
  (R : H.Rep X) (T : X →L[ℂ] Y) (x : W) (v w : IsVacuum.Model H) (f : X) [CompleteSpace Y]

/-! ### The integrated action -/

/-- The integrated action of the model on a representation R in a complex Banach space X: the
bounded bilinear map (v, f) ↦ ∫ v(y) • R.ρ y f dμ(y), see `New.Heisenberg.Rep.integrated_apply`. -/
def Rep.integrated : he.Model →L[ℂ] X →L[ℂ] X := R.toRepresentation.integrated μ e

omit [μ.IsAddHaarMeasure] [CompleteSpace X] in
lemma Rep.integrated_apply : R.integrated v f = ∫ y : W, v y • R.ρ y f ∂μ :=
  R.toRepresentation.integrated_apply v f

omit [μ.IsAddHaarMeasure] in
/-- A bounded operator T passes under the integral that defines the integrated action. -/
lemma Rep.map_integrated_eq_integral : T (R.integrated v f) = ∫ y : W, v y • T (R.ρ y f) ∂μ :=
  R.toRepresentation.map_integrated T v f

/-- The integrated action turns the operator ρ(x) of the model into the operator R.ρ x. -/
@[simp]
lemma Rep.integrated_heisenbergOp :
    R.integrated (he.heisenbergOp x v) f = R.ρ x (R.integrated v f) :=
  R.toRepresentation.integrated_heisenbergRep v f x

omit [μ.IsAddHaarMeasure] in
/-- A bounded operator T from X to Y that intertwines the representations R and R' commutes with
their integrated actions. -/
lemma Rep.map_integrated {R' : H.Rep Y} (hT : ∀ (y : W) (f : X), T (R.ρ y f) = R'.ρ y (T f)) :
    T (R.integrated v f) = R'.integrated v (T f) :=
  R.toRepresentation.map_integrated_of_intertwines T v f (ϱ' := R'.toRepresentation) hT

namespace IsVacuum

/-! ### Bounded maps and invariant forms on the model -/

omit [μ.IsAddHaarMeasure] in
/-- For a representation R on the model itself, the value at x of the integrated action of v on w
is ∫ v(y) (R.ρ y w)(x) dμ(y). -/
lemma integrated_apply_eq_integral (R : H.Rep (Model H)) :
    R.integrated v w x = ∫ y : W, v y * R.ρ y w x ∂μ :=
  integrated_apply_apply v w x R.toRepresentation

/-- Integrating the translates ρ(y) vac of the vacuum against v gives back v: the reproducing
identity in operator form. -/
lemma integrated_vacElem : he.heisenbergRep.integrated v vacElem = v := by
  rw [vacElem_eq_vacuum]
  exact integrated_vacuum v

/-- Superposition: for a bounded linear map T from the reproducing space to a complex Banach space
and any v in the reproducing space, Tv = ∫ v(y) T(ρ(y)vac) dμ(y). -/
lemma map_eq_integral (T : Model H →L[ℂ] Y) :
    T v = ∫ y : W, v y • T (heisenbergOp y vacElem) ∂μ := by
  rw [vacElem_eq_vacuum]
  exact TauCeti.ReproducingModel.map_eq_integral v T

/-- Two bounded operators from the model to a Banach space that agree on the translates ρ(y) vac
of the vacuum are equal. -/
lemma hom_ext {L L' : Model H →L[ℂ] Y}
    (h : ∀ y : W, L (heisenbergOp y vacElem) = L' (heisenbergOp y vacElem)) : L = L' := by
  rw [vacElem_eq_vacuum] at h
  exact TauCeti.ReproducingModel.hom_ext h

/-- For v, w in the reproducing space of a vacuum e, with its Heisenberg representation ρ, one
has ∫ v(y) ρ(y)w dμ(y) = w(0)·v.

A special case of the Moyal identity (orthogonality relations for the Heisenberg representation), in
operator form with one vector the vacuum. -/
@[simp]
lemma integrated_eq_smul : he.heisenbergRep.integrated v w = w 0 • v :=
  TauCeti.ReproducingModel.integrated_eq_smul v w

/-- Schur's lemma for the model: a bounded operator that commutes with the Heisenberg operators is a
scalar, namely the value at `0` of the image of the vacuum. -/
lemma eq_smul_one_of_commute (T : Model H →L[ℂ] Model H)
    (hT : ∀ y : W, Commute T (heisenbergOp y)) :
    T = T vacElem 0 • 1 := by
  rw [vacElem_eq_vacuum]
  exact TauCeti.ReproducingModel.eq_smul_one_of_commute T hT

/-- A bounded continuous K from W to a Banach space X yields a bounded linear map L from the model
to X (in the proof, L v = ∫ v y • K y) that behaves as if it sent the translate
`heisenbergOp y vacElem` of the vacuum to K y: if bounded maps M, N into the Banach space Y satisfy
M (K y) = N (heisenbergOp y vacElem) for all y, then M ∘ L = N. -/
lemma exists_lift {K : W → X} (hK : Continuous K) {C : ℝ} (hC : ∀ y : W, ‖K y‖ ≤ C) :
    ∃ L : Model H →L[ℂ] X, ∀ (M : X →L[ℂ] Y) (N : Model H →L[ℂ] Y),
      (∀ y : W, M (K y) = N (heisenbergOp y vacElem)) → ∀ v : Model H, M (L v) = N v := by
  rw [vacElem_eq_vacuum]
  exact TauCeti.ReproducingModel.exists_lift hK hC

/-- Uniqueness of the invariant form, a form of Schur's lemma for the Heisenberg representation. Let
W be a locally compact, second countable abelian group with Haar measure μ, and let e be a vacuum
for the bicharacter β of `H` and μ. Let `Model H` be the space of integrable v with v(x) = ∫ v(y)
β(y,x) e(x−y) dμ(y), and let ρ(x) = `heisenbergOp x` send v to z ↦ β(x,z) v(z−x). If B_z (z ∈ Z) are
bounded sesquilinear forms on `Model H`, each z ↦ B_z(v,w) is ν-integrable, and ∫B_z dν is invariant
under all ρ(x), then ∫B_z(v,w) dν = (∫B_z(e,e) dν)·⟨v,w⟩, where ⟨v,w⟩ = ∫ conj(v) w dμ. -/
lemma integral_form_eq_mul_modelInner [LocallyCompactSpace W] {Z : Type*} {m : MeasurableSpace Z}
    {ν : Measure Z} (B : Z → Model H →L⋆[ℂ] Model H →L[ℂ] ℂ)
    (hB_int : ∀ v w : Model H, Integrable (fun z : Z ↦ B z v w) ν)
    (hB_inv : ∀ (x : W) (f g : Model H),
      ∫ z : Z, B z (heisenbergOp x f) (heisenbergOp x g) ∂ν = ∫ z : Z, B z f g ∂ν)
    (v w : Model H) :
    ∫ z : Z, B z v w ∂ν = (∫ z : Z, B z vacElem vacElem ∂ν) * modelInner v w := by
  rw [vacElem_eq_vacuum]
  exact integral_form_eq_mul_innerSL B hB_int hB_inv v w

end IsVacuum

end New.Heisenberg

end Model

end
