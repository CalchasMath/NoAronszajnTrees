module

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import NoAronszajn.Forcing.ChainConditions

/-!
# Measures

An elementary embedding j with critical point ξ is given by an ultrafilter U, and we never work with
j itself but with U. This chapter contains the few facts about ultrafilters which will be needed.

A *measure* on a set Z, for a cardinal ξ, is a ξ-complete ultrafilter on Z. An element of j(X) is
represented by a function on Z with values in X, and two functions represent the same element if
they agree at almost every z, that is, on a set in the measure. In the applications every point z
gives us small sets: for instance an ordinal a(z) < ξ, or a subset s(z) of a given set X which has
fewer than ξ elements. We say that the measure is *fine* for the sets s(z) if every x in X belongs
to s(z) for almost every z, and that it is *normal* for them if we may press down: if almost every
s(z) contains an element with a certain property, then one and the same x has the property for
almost every z. In terms of j this means that the function s represents the set j''X of all j(x).

If the measure is fine and normal for the sets s(z), then it is also fine and normal for other sets
which are determined by them, for example for the set of all partial functions with fewer than κ
entries whose domains are contained in s(z), where κ < ξ. This is how normality will be used: a
condition of a forcing is a small partial function, and if it belongs to z, then it can be pressed
down as one object.

## Main definitions

* `Measure ξ Z`: a ξ-complete ultrafilter on Z.
* `IsNormalFineFor U s`: the measure U is fine and normal for the sets s(z).
* `SizeFunction ξ`: a function which assigns to every a < ξ a cardinal below ξ.
* `Anticipates U f X a b`: the measure is fine and normal for the ordinals a(z) and for the sets
  b(z) ⊆ X, and b(z) has at most f(a(z)) elements.
* `SizeFunction.AnticipatesBelow`: every set of size less than θ is anticipated by some measure, for
  one and the same function f.

## Main results

* `Measure.select`: if almost every z satisfies one of fewer than ξ properties, then one of them
  holds for almost every z.
* `IsNormalFineFor.diag`: diagonal intersections.
* `IsNormalFineFor.prod`, `IsNormalFineFor.partials`: products and small partial functions.
-/

@[expose] public section

open Cardinal Set TauCeti.Forcing
universe u
noncomputable section

namespace TreeProperty
variable {ξ κ : Cardinal.{u}} {I X Y Z : Type u}

/-- The set P_d(X) of all subsets of the type X of size less than d. -/
abbrev SmallSubset (d : Cardinal.{u}) (X : Type u) := {s : Set X // #s < d}

/-! ### Complete ultrafilters

We write `∀ᶠ z in U, A z` if the set of all z with the property A belongs to U, and we say that
almost every z has this property.
-/

/-- A measure on Z for the cardinal ξ: an ultrafilter which is closed under intersections of fewer
than ξ sets. -/
structure Measure (ξ : Cardinal.{u}) (Z : Type u) where
  filter : Ultrafilter Z
  complete : ∀ {I : Type u}, #I < ξ → ∀ {A : I → Z → Prop}, (∀ i, ∀ᶠ z in filter, A i z) →
    ∀ᶠ z in filter, ∀ i, A i z

namespace Measure

/-- We regard a measure as a filter. -/
instance : CoeOut (Measure ξ Z) (Filter Z) := ⟨fun U ↦ U.filter⟩

variable {U : Measure ξ Z}

/-- If almost every z has one of fewer than ξ properties, then one of these properties holds for
almost every z. -/
theorem select (few : #I < ξ) {A : I → Z → Prop} (h : ∀ᶠ z in U, ∃ i, A i z) :
    ∃ i, ∀ᶠ z in U, A i z := by
  by_contra! no
  obtain ⟨z, ⟨i, a⟩, n⟩ := (h.and (U.complete few no)).exists
  exact n i a

/-- A function with fewer than ξ values is constant almost everywhere. -/
theorem const (few : #X < ξ) (f : Z → X) : ∃ x, ∀ᶠ z in U, f z = x :=
  U.select few (A := fun x z ↦ f z = x) (.of_forall fun z ↦ ⟨f z, rfl⟩)

end Measure

/-! ### Fine and normal measures

We define when a measure is fine and normal for a family of sets s(z), and we derive the usual
consequences.
-/

/-- Say that the measure U is fine and normal for the sets s(z) ⊆ X if and only if it has the
following two properties. -/
structure IsNormalFineFor (U : Measure ξ Z) (s : Z → Set X) : Prop where
  /-- Every x in X belongs to s(z) for almost every z. -/
  fine : ∀ x, ∀ᶠ z in U, x ∈ s z
  /-- Pressing down: if for almost every z some x in s(z) has the property R at z, then one x has
  this property at almost every z. -/
  press : ∀ R : X → Z → Prop, (∀ᶠ z in U, ∃ x ∈ s z, R x z) → ∃ x, ∀ᶠ z in U, R x z

namespace IsNormalFineFor
variable {U : Measure ξ Z} {s : Z → Set X} {t : Z → Set Y}

/-- This depends only on the elements of the sets s(z), for almost every z. -/
theorem congr {t : Z → Set X} (N : IsNormalFineFor U s) (e : ∀ᶠ z in U, s z = t z) :
    IsNormalFineFor U t where
  fine x := by filter_upwards [N.fine x, e] with z h e using e ▸ h
  press R h := N.press R (by filter_upwards [h, e] with z h e using e.symm ▸ h)

/-- The measure is fine and normal for the constant family whose only member is a set with fewer
than ξ elements. -/
theorem univ (U : Measure ξ Z) (few : #X < ξ) : IsNormalFineFor U fun _ ↦ (univ : Set X) where
  fine _ := .of_forall fun _ ↦ mem_univ _
  press _ h := U.select few (h.mono fun _ ⟨x, _, r⟩ ↦ ⟨x, r⟩)

/-- Fineness and normality pass to the preimages of the sets s(z) under an injection. -/
theorem narrow (N : IsNormalFineFor U s) (f : Y → X) (inj : Function.Injective f) :
    IsNormalFineFor U fun z ↦ f ⁻¹' s z where
  fine y := N.fine (f y)
  press R h := by
    obtain ⟨x, h⟩ := N.press (fun x z ↦ ∃ y, f y = x ∧ R y z)
      (h.mono fun z ⟨y, m, r⟩ ↦ ⟨f y, m, y, rfl, r⟩)
    obtain ⟨_, y, rfl, _⟩ := h.exists
    exact ⟨y, h.mono fun z ⟨_, e, r⟩ ↦ inj e ▸ r⟩

/-- Fineness and normality pass to products. -/
theorem prod (N : IsNormalFineFor U s) (M : IsNormalFineFor U t) :
    IsNormalFineFor U fun z ↦ s z ×ˢ t z where
  fine p := (N.fine p.1).and (M.fine p.2)
  press R h := by
    obtain ⟨x, h⟩ := N.press (fun x z ↦ ∃ y ∈ t z, R (x, y) z)
      (h.mono fun z ⟨p, m, r⟩ ↦ ⟨p.1, m.1, p.2, m.2, r⟩)
    obtain ⟨y, h⟩ := M.press (fun y ↦ R (x, y)) h
    exact ⟨(x, y), h⟩

/-- The diagonal intersection: if for each single x almost every z has the property R x, then
almost every z has it for all x in s(z). -/
theorem diag (N : IsNormalFineFor U s) {R : X → Z → Prop} (h : ∀ x, ∀ᶠ z in U, R x z) :
    ∀ᶠ z in U, ∀ x ∈ s z, R x z := by
  by_contra no
  obtain ⟨x, k⟩ := N.press (fun x z ↦ ¬R x z)
    ((Ultrafilter.eventually_not.mpr no).mono fun z n ↦ by push Not at n; exact n)
  obtain ⟨z, a, b⟩ := (k.and (h x)).exists
  exact a b

/-- For almost every z a given function g maps s(z) into t(z). -/
theorem operation (N : IsNormalFineFor U s) (M : IsNormalFineFor U t) (g : X → Y) :
    ∀ᶠ z in U, ∀ x ∈ s z, g x ∈ t z :=
  N.diag fun x ↦ M.fine (g x)

/-! ### Small sets and small partial functions

Let κ < ξ. A subset of s(z) with fewer than κ elements is the range of a sequence of length κ, and
we can press down all entries of the sequence at the same time. For a partial function we first
press down the domain, and then the values, of which there are few at each place.
-/

/-- The measure is fine and normal for the sets of all subsets of s(z) with fewer than κ elements,
where κ < ξ. -/
theorem sets (N : IsNormalFineFor U s) (lt : κ < ξ) :
    IsNormalFineFor U fun z ↦ {y : SmallSubset κ X | y.val ⊆ s z} := by
  refine ⟨fun y ↦ ?_, fun R h ↦ ?_⟩
  · exact (U.complete (y.property.trans lt) fun x : y.val ↦ N.fine x).mono fun z h x m ↦ h ⟨x, m⟩
  -- Let y(z) be the set which is given at z. We enumerate it by a function e(z) on κ.
  obtain ⟨y, hy⟩ := h.choice
  have number (z : Z) : ∃ e : Idx κ → Option X, ∀ x, x ∈ (y z).val ↔ ∃ i, e i = some x := by
    obtain ⟨g⟩ := (Cardinal.le_def _ _).mp ((y z).property.le.trans (mk_ord_toType κ).ge)
    refine ⟨Function.extend g (fun x ↦ some x.val) fun _ ↦ none, fun x ↦
      ⟨fun m ↦ ⟨g ⟨x, m⟩, g.injective.extend_apply _ _ _⟩, fun ⟨i, e⟩ ↦ ?_⟩⟩
    by_cases k : ∃ a, g a = i
    · obtain ⟨a, rfl⟩ := k
      rw [g.injective.extend_apply] at e
      exact Option.some.inj e ▸ a.property
    rw [Function.extend_apply' _ _ _ k] at e
    exact nomatch e
  choose e he using number
  -- Every entry of e(z) is the same for almost every z.
  have entry (i : Idx κ) : ∃ o, ∀ᶠ z in U, e z i = o := by
    by_cases g : ∀ᶠ z in U, e z i = none
    · exact ⟨none, g⟩
    obtain ⟨x, k⟩ := N.press (fun x z ↦ e z i = some x) (by
      filter_upwards [hy, Ultrafilter.eventually_not.mpr g] with z h g
      obtain ⟨x, k⟩ := Option.ne_none_iff_exists'.mp g
      exact ⟨x, h.1 ((he z x).mpr ⟨i, k⟩), k⟩)
    exact ⟨some x, k⟩
  choose o ho using entry
  have all := U.complete ((mk_ord_toType κ).trans_lt lt) ho
  obtain ⟨w, hw⟩ := all.exists
  refine ⟨y w, ?_⟩
  filter_upwards [all, hy] with z a g
  have : y z = y w := Subtype.ext (Set.ext fun x ↦ by simp only [he, a, hw])
  exact this ▸ g.2

open LtPartialFunction in
/-- Let κ < ξ, where ξ is infinite, and let there be fewer than ξ possible values at every place.
Then the measure is fine and normal for the sets of all partial functions with fewer than κ entries
whose domain is contained in s(z). -/
theorem partials (N : IsNormalFineFor U s) (lt : κ < ξ) {B : X → Type u} (inf : ℵ₀ ≤ ξ)
    (few : ∀ x, #(B x) < ξ) :
    IsNormalFineFor U fun z ↦ {p : LtPartialFunction κ B | p.dom ⊆ s z} := by
  refine ⟨fun p ↦ (N.sets lt).fine ⟨p.dom, p.mk_dom_lt⟩, fun R h ↦ ?_⟩
  obtain ⟨p, hp⟩ := h.choice
  obtain ⟨d, hd⟩ := (N.sets lt).press (fun d z ↦ (p z).dom = d.val)
    (hp.mono fun z g ↦ ⟨⟨(p z).dom, (p z).mk_dom_lt⟩, g.1, rfl⟩)
  choose v hv using fun x : d.val ↦ U.const (option_small inf (few _)) fun z ↦ (p z).lookup x.val
  have all := hd.and (U.complete (d.property.trans lt) hv)
  obtain ⟨w, dw, hw⟩ := all.exists
  refine ⟨p w, ?_⟩
  filter_upwards [all, hp] with z ⟨dz, a⟩ g
  have : p z = p w := LtPartialFunction.ext fun x ↦ by
    by_cases m : x ∈ d.val
    · exact (a ⟨x, m⟩).trans (hw ⟨x, m⟩).symm
    exact (lookup_eq_none_iff.mpr (dz ▸ m)).trans (lookup_eq_none_iff.mpr (dw ▸ m)).symm
  exact this ▸ g.2

end IsNormalFineFor

/-! ### Measures which anticipate a set

Let f be a function which assigns to every ordinal a < ξ a cardinal below ξ. In the applications we
have a set X and want to know that f(ξ), in the sense of the ultrapower, is at least as large as X.
-/

/-- A function which assigns to every a < ξ a cardinal below ξ. -/
structure SizeFunction (ξ : Cardinal.{u}) where
  bound : Idx ξ → Cardinal.{u}
  lt : ∀ a, bound a < ξ

/-- Say that the measure anticipates the set X if and only if it is fine and normal for the ordinals
below a(z) and for the sets b(z) ⊆ X, and the size of b(z) is at most the value of f at a(z). -/
def Anticipates (U : Measure ξ Z) (f : SizeFunction ξ) (X : Type u) (a : Z → Idx ξ)
    (b : Z → Set X) :=
  IsNormalFineFor U (fun z ↦ Iio (a z)) ∧ IsNormalFineFor U b ∧ ∀ z, #(b z) ≤ f.bound (a z)

/-- Say that f anticipates all sets of size less than θ if and only if every such set is anticipated
by a measure. -/
def SizeFunction.AnticipatesBelow (f : SizeFunction ξ) (θ : Cardinal.{u}) : Prop :=
  ∀ X : Type u, #X < θ → ∃ (Z : Type u) (U : Measure ξ Z) (a : Z → Idx ξ) (b : Z → Set X),
    Anticipates U f X a b

end TreeProperty
