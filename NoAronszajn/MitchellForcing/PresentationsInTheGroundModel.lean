module

public import NoAronszajn.MitchellForcing.TheForcing

/-!
# Presenting a name in the ground model

Let Ṡ be an L-name for a partial ordering. Whether one condition of Ṡ extends another one depends on
the generic filter for L. This is a nuisance if we want to lift an embedding to the extension by L ∗
Ṡ, or if we want to verify a chain condition. It would be easier if we had a partial ordering Λ of
the ground model beside L. The classical way to achieve this is to pass to the term forcing for Ṡ,
in which x extends y if this is forced by all conditions of L. The product of L with the term
forcing projects to L ∗ Ṡ, and this is often sufficient.

The term forcing is not always the best choice. Consider the Cohen part of a Mitchell-type forcing.
Its conditions are partial functions, whose values are names for 0 or 1. Here we would like to
forget that the values are names. So let X be the set of these names, and let Λ be the partial
ordering Fn(I,X,<γ) of all partial functions from I to X of size less than γ, where a larger
function is an extension. This partial ordering is easy to understand: it has a good chain condition
if X is small, and we know how embeddings lift to it. The conditions of the second coordinate are
partial functions with names as values, too, and we may argue in the same way.

**The idea.** What do these examples have in common? There is a map `val` from Λ to the conditions
of Ṡ. If a ≤ b in Λ, then every condition of L forces that `val a` extends `val b`. And if a
condition p of L forces that some y extends `val a`, then there is b ≤ a such that p forces that
`val b` extends y. The possible values are dense at each p. Thus L × Λ projects to L ∗ Ṡ.

For the branch lemmas we need the same assertion for two compatible literal conditions a and b.
Suppose that p forces y to extend both their values. In the quotient over the generic containing
(p, y) we must still be able to extend both of them. In our examples this is easy. Take their
union, then fill every missing entry from y. Its value is equivalent to y at p. This observation
allows us to test compatibility in the quotient by looking only at the literal conditions.

A partial ordering Λ with these properties is called a *presentation* of Ṡ in the ground model. The
notion is preserved by products and by two-step iterations. A Mitchell-type forcing M(β,τ,ξ) is the
iteration of its Cohen part and its second coordinate. So it is presented by a product of two
partial orderings of functions. This product has the same conditions as M(β,τ,ξ), and we may regard
it as the forcing M(β,τ,ξ) itself, where the conditions are compared *uniformly*. It is ξ-Knaster
and <β-closed.

## Main definitions

* `Iterations.GroundPresentation`: a partial ordering of the ground model which presents a name.
* `Iterations.GroundPresentation.map`: the projection from L × Λ to L ∗ Ṡ.
* `Iterations.GroundPresentation.pull`, `Iterations.GroundPresentation.beside`: the name may be read
  over a larger partial ordering, and Λ may be replaced by its product with another partial
  ordering.
* `Iterations.GroundPresentation.both`, `Iterations.GroundPresentation.all`,
  `Iterations.GroundPresentation.twoStep`: products and two-step iterations.
* `Iterations.supportPresentation`: a product of names for equivalence relations, with small
  supports, is presented by the partial functions, where a larger function is an extension.
* `CohenByNames.cohenPresentation`: in particular Fn(I,X,<γ) presents the Cohen part.
* `MitchellParameters.UniformCondition`, `MitchellParameters.presentation`: the partial ordering
  which presents M(β,τ,ξ).

## Main results

* `MitchellParameters.uniform_isKnasterAt`, `MitchellParameters.uniform_isLtClosed`: this partial
  ordering is ξ-Knaster and <β-closed.
-/

@[expose] public section

open Cardinal Set TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty

/-! ### Presentations

The two-condition lifting property gives the projection by taking both conditions equal.
It passes to products coordinate by coordinate. For a two-step iteration use it at the
first coordinate before turning to the second.
-/

namespace Iterations
open Posets
variable {L P Y Z Λ M : Type u} [Preorder L] [Preorder P] [Preorder Λ] [Preorder M]

/-- A presentation of an L-name S by a ground order Λ. Compatible elements of Λ which are
present in the quotient have a common extension there. -/
structure GroundPresentation (S : PosetName L Y) (Λ : Type u) [Preorder Λ] where
  val : Λ → Y
  /-- If a ≤ b in Λ, then every condition of L forces `val a ≤ val b`. -/
  mono : ∀ {a b}, a ≤ b → ∀ p, S.le p (val a) (val b)
  /-- For every condition p of L and every y there is some a such that p forces `val a ≤ y`. -/
  on : ∀ p y, ∃ a, S.le p (val a) y
  /-- Lift y simultaneously below two compatible literal conditions. -/
  merge : ∀ {p y a b}, S.le p y (val a) → S.le p y (val b) → (∃ u, u ≤ a ∧ u ≤ b) →
    ∃ z, z ≤ a ∧ z ≤ b ∧ S.ForcesEquiv p (val z) y

namespace GroundPresentation
variable {S : PosetName L Y} (C : GroundPresentation S Λ)

/-- If p forces `y ≤ val a`, then there is b ≤ a such that p forces `val b ≤ y`. -/
theorem lift {p y a} (h : S.le p y (C.val a)) : ∃ b ≤ a, S.le p (C.val b) y := by
  obtain ⟨x, hx, _, l, _⟩ := C.merge h h ⟨a, le_rfl, le_rfl⟩
  exact ⟨x, hx, l⟩

/-- The projection from L × Λ to L ∗ S which sends (p,a) to (p, `val a`). -/
def map : Projection (L × Λ) S.TwoStep where
  toFun s := (s.1, C.val s.2)
  mono _ _ h := ⟨h.1, C.mono h.2 _⟩
  lift := by
    rintro ⟨p, a⟩ ⟨q, y⟩ h
    obtain ⟨b, l, s⟩ := C.lift h.2
    exact ⟨(q, b), ⟨h.1, l⟩, le_rfl, s⟩

/-- Its image is dense. -/
theorem map_onto : C.map.HasDenseImage := by
  rintro ⟨p, y⟩
  obtain ⟨a, h⟩ := C.on p y
  exact ⟨(p, a), le_rfl, h⟩

/-- If P projects to L, then Λ also presents the name S, read as a P-name. -/
def pull (π : Projection P L) : GroundPresentation (S.pull π) Λ where
  val := C.val
  mono h p := C.mono h (π p)
  on p := C.on (π p)
  merge h k := C.merge h k

/-- If Λ presents S, then so does the product of Λ with any nonempty partial ordering. -/
def beside (N : Type u) [Preorder N] [Nonempty N] : GroundPresentation S (Λ × N) where
  val a := C.val a.1
  mono h := C.mono h.1
  on p y := (C.on p y).imp' (fun a ↦ (a, Classical.arbitrary N)) fun _ h ↦ h
  merge := by
    rintro p y a b h k ⟨w, u, v⟩
    obtain ⟨x, hx, kx, same⟩ := C.merge h k ⟨w.1, u.1, v.1⟩
    exact ⟨(x, w.2), ⟨hx, u.2⟩, ⟨kx, v.2⟩, same⟩

/-- If Λ presents S and M presents T, then Λ × M presents S × T. -/
def both {T : PosetName L Z} (D : GroundPresentation T M) :
    GroundPresentation (S.prodName T) (Λ × M) where
  val a := (C.val a.1, D.val a.2)
  mono h p := ⟨C.mono h.1 p, D.mono h.2 p⟩
  on p y := by
    obtain ⟨a, h⟩ := C.on p y.1
    obtain ⟨b, k⟩ := D.on p y.2
    exact ⟨(a, b), h, k⟩
  merge := by
    rintro p y a b h k ⟨w, u, v⟩
    obtain ⟨x, hx, kx, s, t⟩ := C.merge h.1 k.1 ⟨w.1, u.1, v.1⟩
    obtain ⟨z, hz, kz, s', t'⟩ := D.merge h.2 k.2 ⟨w.2, u.2, v.2⟩
    exact ⟨(x, z), ⟨hx, hz⟩, ⟨kx, kz⟩, ⟨s, s'⟩, t, t'⟩

/-- A full product of names is presented by the full product of their presentations. -/
def all {J : Type u} {Y M : J → Type u} [∀ j, Preorder (M j)] {S : ∀ j, PosetName L (Y j)}
    (C : ∀ j, GroundPresentation (S j) (M j)) :
    GroundPresentation (PosetName.all S) (∀ j, M j) where
  val a j := (C j).val (a j)
  mono h p j := (C j).mono (h j) p
  on p y := by
    choose a h using fun j ↦ (C j).on p (y j)
    exact ⟨a, h⟩
  merge := by
    rintro p y a b h k ⟨w, u, v⟩
    choose x hx kx s t using fun j ↦ (C j).merge (h j) (k j) ⟨w j, u j, v j⟩
    exact ⟨x, hx, kx, s, t⟩

/-- If Λ presents S, and if M presents the name T over L ∗ S, then Λ × M presents the iteration S ∗
T. -/
def twoStep {T : PosetName S.TwoStep Z} (D : GroundPresentation T M) :
    GroundPresentation (Iterations.twoStep S T) (Λ × M) where
  val a := (C.val a.1, D.val a.2)
  mono h p := ⟨C.mono h.1 p, D.mono h.2 _⟩
  on p y := by
    obtain ⟨a, h⟩ := C.on p y.1
    obtain ⟨b, k⟩ := D.on (p, C.val a) y.2
    exact ⟨(a, b), h, k⟩
  merge := by
    rintro p y a b h k ⟨w, u, v⟩
    obtain ⟨x, hx, kx, s, t⟩ := C.merge h.1 k.1 ⟨w.1, u.1, v.1⟩
    obtain ⟨z, hz, kz, s', t'⟩ := D.merge h.2 k.2 ⟨w.2, u.2, v.2⟩
    have hxy : S.condition p (C.val x) ≤ S.condition p y.1 := ⟨le_rfl, s⟩
    exact ⟨(x, z), ⟨hx, hz⟩, ⟨kx, kz⟩, ⟨s, T.mono hxy s'⟩, t, t'⟩

end GroundPresentation

/-! ### Functions which are compared by equivalence relations

For every i ∈ I let T i be a C-name for an equivalence relation on A i. We consider the product of
the T i with supports of size less than κ. Its elements are partial functions, and in the ground
model a larger function is an extension. We show that the product is presented by this partial
ordering. If p forces y to extend both a and b and these are compatible as functions, first
take their union. Each entry comes from a or b, so p forces y to extend their union. Fill it
out to the domain of y. Symmetry gives equivalence to y at p (`PosetName.fill_equiv`).

Both parts of a Mitchell-type forcing are of this kind.
-/

section
variable {κ : Cardinal.{u}} {C I : Type u} [Preorder C] {A : I → Type u}
  {T : ∀ i, PosetName C (A i)}

/-- For an infinite κ, a product of names for equivalence relations, with supports of size less than
κ, is presented by the partial functions with fewer than κ entries. -/
def supportPresentation (inf : ℵ₀ ≤ κ) (sym : ∀ i, (T i).IsSymmetric) :
    GroundPresentation (PosetName.supportProd κ T) (SmallSupport κ A) where
  val := id
  mono h := PosetName.supportProd_ext h
  on _ y := ⟨y, PosetName.refl _ _ _⟩
  merge {p y a b} h k c := by
    have extendsUnion : (PosetName.supportProd κ T).le p y (fill inf a b) := by
      intro i v e
      rcases fill_cases e with e | ⟨_, e⟩
      exacts [h i v e, k i v e]
    exact ⟨fill inf (fill inf a b) y, fill_le_left.trans fill_le_left,
      fill_le_left.trans (fill_le_right c), PosetName.fill_equiv sym extendsUnion⟩

end

end Iterations

/-! ### The Cohen part

Let P project to L, and let X be the set of all L-names for 0 or 1. The conditions of the Cohen part
are partial functions with values in X, and p compares two values by asking whether they are forced
to be equal. So the Cohen part is presented by the partial ordering of these functions in which a
larger function is an extension.
-/

namespace CohenByNames
open Posets Iterations PartialFunctions TauCeti.Forcing.LtPartialFunction
variable {γ : Cardinal.{u}} {L P I : Type u} [Preorder L] [Preorder P]

/-- Let γ be infinite. If X is the set of all L-names for 0 or 1, then Fn(I,X,<γ) presents the Cohen
part. -/
def cohenPresentation (inf : ℵ₀ ≤ γ) (π : Projection P L) (I : Type u) :
    GroundPresentation (cohenPoset γ π I) (Fn γ I (BitName L)) :=
  supportPresentation inf fun _ ↦ bitPoset_isSymmetric.pull π

end CohenByNames

/-! ### The Mitchell-type forcings

We put the two parts together. A condition of M(β,τ,ξ) consists of a Cohen condition and of a
condition of the second coordinate, and both of them are partial functions. In the partial ordering
which presents M(β,τ,ξ) an extension of a condition is a pair of larger functions.
-/

namespace MitchellParameters
open Posets Iterations CohenByNames PartialFunctions
variable {β τ ξ : Cardinal.{u}} {P V : Type u} [Preorder P] [Preorder V] {π : Projection P V}
    (r : MitchellParameters π β τ ξ)

/-- The conditions of M(β,τ,ξ), compared uniformly: a pair of functions is extended by a pair of
larger functions. This is a partial ordering of the ground model. -/
abbrev UniformCondition := r.Condition

/-- It presents the forcing M(β,τ,ξ). -/
def presentation : GroundPresentation r.forcing r.UniformCondition :=
  (cohenPresentation r.fits.reg.aleph0_le π (Idx ξ)).twoStep
    (supportPresentation r.low.aleph0_le fun j ↦ r.sameValue_isSymmetric j.1)

/-- This partial ordering is ξ-Knaster. -/
theorem uniform_isKnasterAt : IsKnasterAt ξ r.UniformCondition :=
  (fn_knaster r.fits.reg.aleph0_le r.fits.lt r.fits.letters _).prod r.second_isKnasterAt
    r.fits.high.aleph0_lt.le

/-- It is <β-closed. -/
theorem uniform_isLtClosed : IsLtClosed.{u, u} β r.UniformCondition :=
  closed_prod (LtPartialFunction.isLtClosed r.fits.reg) (r.second_isLtClosed.mono r.lt.le)

end MitchellParameters

end TreeProperty
