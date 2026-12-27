module

public import NoAronszajn.Forcing.TwoStepIterations

/-!
# Knaster partial orderings, and factoring at a cardinal

In Easton's lemma one factor of a partial ordering is closed, and the other one has the d-c.c. For
us this is not enough. We form products all the time: the forcings for different cardinals stand
side by side, a branch lemma needs the square of a partial ordering, and in an iteration along
infinitely many cardinals we meet products of infinitely many factors. In general the d-c.c. is not
preserved by products. What should we ask for instead?

**The idea.** A chain condition usually has a reason, and the reason is preserved although the chain
condition is not. In this proof there are only two reasons. The first one is a Δ-system argument:
the conditions are partial functions with fewer than d values at each coordinate, and there is one κ
< d such that all supports have size at most κ. The Cohen part of a Mitchell-type forcing is of this
kind. For the second reason we have to look at the cardinal and not at the partial ordering. If d is
weakly compact, then we may colour the pairs of conditions of a product by the coordinates at which
they are incompatible, and a homogeneous set of size d leads to an antichain of size d in one of the
factors. So for such a d the d-c.c. itself is preserved by products. We need the second reason
because of Easton supports, whose sizes have no common bound below d.

We say that a partial ordering is d-Knaster if the d-c.c. holds for one of these two reasons; this
is `Posets.IsKnasterAt d P`.

**A warning on terminology.** In the literature a partial ordering is called d-Knaster if among any
d conditions there are d many which are pairwise compatible. For an inaccessible d this follows in
both cases, by the arguments which we have just indicated. However, we never use it in this form.
What we prove and use is the d-c.c. (`Posets.IsKnasterAt.cc`), and that our notion passes to
products of fewer than d factors with full support (`Posets.IsKnasterAt.family`).

A partial ordering *splits* at d if it is isomorphic to the product of a <d-closed partial ordering
and a d-Knaster one; this is `Posets.SplitsAt`. If d is inaccessible, then by Easton's lemma it
preserves the regularity of d, and this is still true if other partial orderings which split at d
stand beside it. An iteration is usually only a projection of such a product, and then we have to be
content with the weaker notion `Posets.FactorsUpToProjection` of Forcing/NamesAndQuotients.

What we gain is a notion of smallness which survives all the products of the proof. A reader who is
willing to believe this may take from this chapter only the definitions.

## Main definitions

* `Posets.HasSmallSupports`, `Posets.IsWeaklyCompact` and `Posets.IsKnasterAt`: the first reason for
  the d-c.c., weakly compact cardinals, and d-Knaster partial orderings.
* `Posets.SplitsAt`: a partial ordering is the product of a <d-closed one and a d-Knaster one.

## Main results

* `Pigeonhole.exists_equal_values`: the pigeonhole principle in an extension.
* `Posets.IsKnasterAt.cc`, `Posets.IsKnasterAt.prod` and `Posets.IsKnasterAt.family`: for an
  inaccessible d, a d-Knaster partial ordering has the d-c.c., and products of fewer than d such
  partial orderings are d-Knaster.
* `Posets.IsWeaklyCompact.prod` and `Posets.IsWeaklyCompact.family`: if d is weakly compact, then
  the d-c.c. is preserved by products of fewer than d factors.
* `Posets.SplitsAt.prod` and `Posets.SplitsAt.pi`: products of few partial orderings which split at
  d split at d.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open Posets

/-! ### The pigeonhole principle in an extension

If θ is regular in V^F, then a function from θ to a set with fewer than θ elements is not injective.
We formulate this for a function which is given by dense sets of conditions, and we ask for one
condition which decides the same value for two arguments.
-/

namespace Pigeonhole
variable {F V : Type u} [Preorder F] {B : Type u} [CompleteBooleanAlgebra B] {θ : Cardinal.{u}}

/-- The set {0,1}, as a type in the universe u. -/
abbrev Bit := ULift.{u} Bool

/-- The pigeonhole principle in V^F. Let the algebra preserve the regularity of θ, and let V have
fewer than θ elements. Suppose that for each i < θ densely many conditions below p assign some
element of V to i, and that assignments are kept by extensions. Then there is q ≤ p which assigns
the same element of V to two different indices. We do not require that the assigned element is
unique. -/
theorem exists_equal_values (b : CompletionMap F B) (reg : PreservesRegular B θ) (few : #V < θ)
    (p : F) (marks : F → Idx θ → V → Prop) (mono : ∀ {q v i x}, v ≤ q → marks q i x → marks v i x)
    (dense : ∀ i q, q ≤ p → ∃ v ≤ q, ∃ x, marks v i x) :
    ∃ q ≤ p, ∃ i j, i ≠ j ∧ ∃ x, marks q i x ∧ marks q j x := by
  by_contra! bad
  let f (x : V) (i : Idx θ) := event b (fun v ↦ v ≤ p ∧ marks v i x)
  have one : IsSingleValued f := by
    intro x i j ne
    exact event_disjoint b (fun h k ↦ ⟨h.trans k.1, mono h k.2⟩)
      (fun h k ↦ ⟨h.trans k.1, mono h k.2⟩) (fun q l r ↦ bad q l.1 i j ne x l.2 r.2)
  have h := reg V few f one
  obtain ⟨q, hq, i, k⟩ := exists_le_component b (belowValue f) (le_top.trans h.ge : b p ≤ _)
  obtain ⟨v, hv, x, m⟩ := dense i q hq
  have le : b v ≤ f x i := event_of b ⟨hv.trans hq, m⟩
  have off := (b.monotone hv).trans (k.trans (bound_at f x (le_rfl : i ≤ i)))
  exact b.ne_bot _ (le_bot_iff.mp ((le_inf off le).trans_eq (compl_inf_self _)))

end Pigeonhole

/-! ### Knaster partial orderings

`HasSmallSupports d P` is the first reason for the d-c.c., where the supports have size at most κ
for one κ < d. `IsWeaklyCompact d` says that d is weakly compact, in the form of a partition
property. `IsKnasterAt d P` combines the two reasons. The main point is that each of them is kept by
products. We also note that a partial ordering which is a-Knaster satisfies `HasSmallSupports d` for
every d > a, so that weak compactness matters only at the cardinal a itself.
-/

namespace Posets
open TauCeti.Forcing.LtPartialFunction
variable {a e t d : Cardinal.{u}} {P Q I : Type u} [Preorder P] [Preorder Q]
variable {κ : Cardinal.{u}}

/-- The data for a Δ-system argument. To each condition p we assign a partial function `cell p`,
whose value at a coordinate i ∈ I is an element of A i. There are fewer than d possible values at
each coordinate, all supports have size at most κ for one κ < d, and two conditions are compatible
if their functions agree on the common part of their supports. -/
structure SupportProfile (d : Cardinal.{u}) (P : Type u) [Preorder P] where
  I : Type u
  A : I → Type u
  size : ∀ i, #(A i) < d
  κ : Cardinal.{u}
  lt : κ < d
  cell : P → ∀ i, Option (A i)
  short : ∀ p, #{i | (cell p i).isSome} ≤ κ
  meet : ∀ p q, (∀ i x y, cell p i = some x → cell q i = some y → x = y) → ∃ r, r ≤ p ∧ r ≤ q

/-- Say that a Δ-system argument applies to P at d if and only if the conditions of P can be
described by partial functions, as in `SupportProfile`, whose supports have size at most κ for one κ
< d. This is the first reason for the d-c.c. -/
def HasSmallSupports (d : Cardinal.{u}) (P : Type u) [Preorder P] := Nonempty (SupportProfile d P)

namespace HasSmallSupports

/-- For an inaccessible d this implies the d-c.c. -/
theorem cc (h : HasSmallSupports d P) (k : d.IsInaccessible) : ChainCondition d P := by
  obtain ⟨p⟩ := h
  let b := max ℵ₀ (succ p.κ)
  have lo : ℵ₀ ≤ b := le_max_left _ _
  have lt : b < d := max_lt k.aleph0_lt (k.isSuccLimit.succ_lt p.lt)
  let f (t : P) : LtPartialFunction b p.A :=
    ⟨p.cell t, ((p.short t).trans_lt (lt_succ _)).trans_le (le_max_right _ _)⟩
  intro I t ac
  apply partial_functions_cc k lt lo p.size I (fun i ↦ f (t i))
  rintro i j ne ⟨r, a, g⟩
  exact ac _ _ ne (p.meet _ _ (agree_iff.mp (agree_of_le_of_le a g)))

/-- If a Δ-system argument applies to P at a, then it applies at every d ≥ a. -/
theorem grows (h : HasSmallSupports a P) (l : a ≤ d) : HasSmallSupports d P := by
  obtain ⟨c⟩ := h
  exact ⟨c.I, c.A, fun i ↦ (c.size i).trans_le l, c.κ, c.lt.trans_le l, c.cell, c.short, c.meet⟩

/-- A partial ordering with fewer than d conditions has this property, for every d > 1. -/
theorem small (one : 1 < d) (h : #P < d) : HasSmallSupports d P := by
  refine ⟨PUnit, fun _ ↦ P, fun _ ↦ h, 1, one, fun p _ ↦ some p,
    fun _ ↦ (mk_set_le _).trans mk_punit.le, ?_⟩
  intro p q he
  exact ⟨p, le_rfl, (he PUnit.unit p q rfl rfl).le⟩

/-- For an infinite d the property passes to the product of two partial orderings. -/
theorem prod (h : HasSmallSupports d P) (g : HasSmallSupports d Q) (inf : ℵ₀ ≤ d) :
    HasSmallSupports d (P × Q) := by
  obtain ⟨p⟩ := h
  obtain ⟨q⟩ := g
  let cell (v : P × Q) : ∀ i, Option (Sum.elim p.A q.A i)
    | .inl i => p.cell v.1 i
    | .inr i => q.cell v.2 i
  refine ⟨p.I ⊕ q.I, Sum.elim p.A q.A, ?_, p.κ + q.κ, add_lt_of_lt inf p.lt q.lt, cell, ?_, ?_⟩
  · exact fun i ↦ by cases i with | inl i => exact p.size i | inr i => exact q.size i
  · intro v
    let A := {i | (p.cell v.1 i).isSome}
    let B := {i | (q.cell v.2 i).isSome}
    have sub : {i | (cell v i).isSome} ⊆ (Sum.inl '' A) ∪ (Sum.inr '' B) := by
      rintro (i|j) h
      · exact .inl ⟨i, h, rfl⟩
      exact .inr ⟨j, h, rfl⟩
    exact (mk_le_mk_of_subset sub).trans ((mk_union_le _ _).trans
      (add_le_add (mk_image_le.trans (p.short _)) (mk_image_le.trans (q.short _))))
  intro x y e
  obtain ⟨z, a, b⟩ := p.meet x.1 y.1 (fun i ↦ e (.inl i))
  obtain ⟨w, f, k⟩ := q.meet x.2 y.2 (fun i ↦ e (.inr i))
  exact ⟨(z, w), ⟨a, f⟩, b, k⟩

variable {A : I → Type u} [∀ i, Preorder (A i)]

/-- For a regular d the property passes to products of fewer than d factors, with full support. -/
theorem family (reg : d.IsRegular) (few : #I < d) (h : ∀ i, HasSmallSupports d (A i)) :
    HasSmallSupports d ((i : I) → A i) := by
  let p (i) := (h i).some
  -- A coordinate of the product is a pair of an index i and a coordinate of the factor A i. The
  -- supports have size at most the sum of fewer than d cardinals below d.
  let L := Σ i, (p i).I
  let cell (t : ∀ i, A i) (z : L) := (p z.1).cell (t z.1) z.2
  refine ⟨L, fun z ↦ (p z.1).A z.2, fun _ ↦ (p _).size _, sum (fun i ↦ (p i).κ),
    sum_lt_of_isRegular reg few (fun i ↦ (p i).lt), cell, ?_, ?_⟩
  · intro t
    let B (i : I) := {j | ((p i).cell (t i) j).isSome}
    let g (y : {z : L | (cell t z).isSome}) : Σ i, ↥(B i) := ⟨y.val.1, y.val.2, y.property⟩
    have inj : Function.Injective g := by
      let f (y : Σ i, ↥(B i)) : L := ⟨y.1, y.2.val⟩
      exact fun _ _ e ↦ Subtype.ext (congrArg f e)
    refine (mk_le_of_injective inj).trans ?_
    rw [mk_sigma]
    exact sum_le_sum _ _ fun i ↦ (p i).short (t i)
  intro x y e
  choose f a b using fun i ↦ (p i).meet (x i) (y i) (fun j ↦ e ⟨i, j⟩)
  exact ⟨f, a, b⟩

end HasSmallSupports

/-- Say that d is weakly compact if and only if it is inaccessible and has the following partition
property. If the ordered pairs from a set I of size d are coloured with fewer than d colours, then
there is an injective sequence h of length d in I such that all pairs (h α, h β) with α < β have the
same colour. -/
def IsWeaklyCompact (d : Cardinal.{u}) : Prop :=
  d.IsInaccessible ∧ ∀ (I X : Type u), #I = d → #X < d → ∀ c : I → I → X,
    ∃ h : d.ord.ToType → I, Function.Injective h ∧ ∃ x, ∀ α β, α < β → c (h α) (h β) = x

/-- Say that the partial ordering P is d-Knaster if and only if one of the following is true. Either
a Δ-system argument applies to it, as in `HasSmallSupports`; or d is weakly compact, P has the
d-c.c., and a Δ-system argument applies to P at d⁺, so that its conditions have supports of size at
most d. The second case covers Easton supports. -/
def IsKnasterAt (d : Cardinal.{u}) (P : Type u) [Preorder P] : Prop :=
  HasSmallSupports d P ∨ (IsWeaklyCompact d ∧ ChainCondition d P ∧ HasSmallSupports (succ d) P)

namespace IsKnasterAt

/-- This is the first case of the definition. -/
theorem of (h : SupportProfile d P) : IsKnasterAt d P := .inl ⟨h⟩

/-- For an inaccessible d, a d-Knaster partial ordering has the d-c.c. -/
theorem cc (h : IsKnasterAt d P) (k : d.IsInaccessible) : ChainCondition d P :=
  h.elim (fun h ↦ h.cc k) fun h ↦ h.2.1

/-- If P is a-Knaster, then a Δ-system argument applies to it at every cardinal d > a. -/
theorem above (h : IsKnasterAt a P) (l : a < d) : HasSmallSupports d P :=
  h.elim (fun h ↦ h.grows l.le) fun h ↦ h.2.2.grows (succ_le_of_lt l)

/-- If P is a-Knaster, then it is d-Knaster for every d ≥ a. -/
theorem grows (h : IsKnasterAt a P) (l : a ≤ d) : IsKnasterAt d P := by
  rcases l.eq_or_lt with rfl | l
  · exact h
  exact .inl (h.above l)

/-- A partial ordering with fewer than d conditions is d-Knaster, for every d > 1. -/
theorem small (one : 1 < d) (h : #P < d) : IsKnasterAt d P := .inl (.small one h)

/-- Let g : Q → P reflect compatibility: if g x and g y are compatible, then so are x and y. If P is
d-Knaster, then so is Q. -/
theorem pull (h : IsKnasterAt d P) (g : Q → P)
    (m : ∀ x y, (∃ r, r ≤ g x ∧ r ≤ g y) → ∃ r, r ≤ x ∧ r ≤ y) : IsKnasterAt d Q := by
  have key {e : Cardinal.{u}} (h : HasSmallSupports e P) : HasSmallSupports e Q := by
    obtain ⟨c⟩ := h
    exact ⟨c.I, c.A, c.size, c.κ, c.lt, c.cell ∘ g, fun _ ↦ c.short _, fun x y e ↦
      m x y (c.meet _ _ e)⟩
  exact h.elim (fun h ↦ .inl (key h)) fun h ↦
    .inr ⟨h.1, fun K f ac ↦ h.2.1 K (g ∘ f) fun i j n c ↦ ac i j n (m _ _ c), key h.2.2⟩

/-- If P projects to Q with dense image, and if P is d-Knaster, then so is Q. -/
theorem map {π : Projection P Q} (onto : π.HasDenseImage) (h : IsKnasterAt d P) :
    IsKnasterAt d Q := by
  choose g hg using onto
  exact h.pull g fun x y ⟨p, hp, k⟩ ↦ ⟨π p, (π.mono hp).trans (hg x), (π.mono k).trans (hg y)⟩

variable {A : I → Type u} [∀ i, Preorder (A i)]

/-- If d is weakly compact, then the d-c.c. passes to products of fewer than d factors, with full
support. We colour a pair of conditions of the product by the set of all coordinates at which the
two conditions are incompatible. -/
theorem _root_.TreeProperty.Posets.IsWeaklyCompact.family (t : IsWeaklyCompact d) (few : #I < d)
    (h : ∀ i, ChainCondition d (A i)) : ChainCondition d ((i : I) → A i) := by
  intro K f ac
  by_contra! big
  -- Towards a contradiction, suppose that there are d pairwise incompatible conditions. We colour
  -- a pair of them by the set of coordinates at which the two conditions are incompatible. As d
  -- is a strong limit, there are fewer than d colours. We take a homogeneous sequence of length
  -- d, with the colour x.
  obtain ⟨L, e⟩ := (Cardinal.le_mk_iff_exists_set.mp big)
  obtain ⟨g, inj, x, hx⟩ := t.2 L (Set I) e (by
      rw [mk_set]; exact t.1.isStrongLimit.isStrongPrelimit few)
    fun i j ↦ {k | ¬∃ p, p ≤ f i.val k ∧ p ≤ f j.val k}
  have two : ∃ α β : d.ord.ToType, α < β := by
    have o : 1 < #d.ord.ToType := by rw [mk_ord_toType]; exact one_lt_aleph0.trans t.1.aleph0_lt
    obtain ⟨α, β, n⟩ := (one_lt_iff_nontrivial.mp o).exists_pair_ne
    rcases lt_or_gt_of_ne n with l | l
    · exact ⟨α, β, l⟩
    exact ⟨β, α, l⟩
  -- Suppose that x contains a coordinate k. Then the members of the sequence are pairwise
  -- incompatible at k, and the factor A k does not have the d-c.c.
  by_cases q : ∃ k, k ∈ x
  · obtain ⟨k, hk⟩ := q
    have c := h k d.ord.ToType (fun α ↦ f (g α).val k) (by
      intro α β n
      rcases lt_or_gt_of_ne n with l | l
      · exact (Set.ext_iff.mp (hx α β l) k).mpr hk
      have r : ¬∃ p, p ≤ f (g β).val k ∧ p ≤ f (g α).val k := (Set.ext_iff.mp (hx β α l) k).mpr hk
      exact fun ⟨p, u, v⟩ ↦ r ⟨p, v, u⟩)
    rw [mk_ord_toType] at c
    exact lt_irrefl _ c
  -- So x is empty. But then two members of the sequence are compatible at each coordinate, and so
  -- in the product, a contradiction.
  obtain ⟨α, β, l⟩ := two
  have c (k : I) : ∃ p, p ≤ f (g α).val k ∧ p ≤ f (g β).val k := by
    by_contra r
    exact q ⟨k, hx α β l ▸ r⟩
  choose p u v using c
  exact ac _ _ (fun e ↦ l.ne (inj (Subtype.ext e))) ⟨p, u, v⟩

/-- For a regular d, the product of fewer than d partial orderings which are d-Knaster, with full
support, is d-Knaster. -/
theorem family (reg : d.IsRegular) (few : #I < d) (h : ∀ i, IsKnasterAt d (A i)) :
    IsKnasterAt d ((i : I) → A i) := by
  by_cases all : ∀ i, HasSmallSupports d (A i)
  · exact .inl (.family reg few all)
  obtain ⟨i, n⟩ := not_forall.mp all
  have t := ((h i).resolve_left n).1
  exact .inr ⟨t, t.family few fun i ↦ (h i).cc t.1,
    .family (isRegular_succ reg.aleph0_le) (few.trans (lt_succ _)) fun i ↦ (h i).above (lt_succ _)⟩

/-- If d is weakly compact, then the d-c.c. passes to the product of two partial orderings. This is
the case of the index set {0,1}. -/
theorem _root_.TreeProperty.Posets.IsWeaklyCompact.prod (t : IsWeaklyCompact d)
    (h : ChainCondition d P) (g : ChainCondition d Q) : ChainCondition d (P × Q) := by
  let A (i : ULift.{u} Bool) : Type u := cond i.down P Q
  let _ : ∀ i, Preorder (A i) := fun | ⟨true⟩ => ‹Preorder P› | ⟨false⟩ => ‹Preorder Q›
  have c := t.family (A := A) ((mk_lt_aleph0 _).trans t.1.aleph0_lt) fun
    | ⟨true⟩ => h
    | ⟨false⟩ => g
  exact fun K f ac ↦ c K (fun k ↦ fun
    | ⟨true⟩ => (f k).1
    | ⟨false⟩ => (f k).2) fun i j n ⟨r, u, v⟩ ↦
      ac i j n ⟨(r ⟨true⟩, r ⟨false⟩), ⟨u ⟨true⟩, u ⟨false⟩⟩, v ⟨true⟩, v ⟨false⟩⟩

/-- For an infinite d, the product of two d-Knaster partial orderings is d-Knaster. -/
theorem prod (h : IsKnasterAt d P) (g : IsKnasterAt d Q) (inf : ℵ₀ ≤ d) :
    IsKnasterAt d (P × Q) := by
  have key (t : IsWeaklyCompact d) : IsKnasterAt d (P × Q) := .inr ⟨t, t.prod (h.cc t.1) (g.cc t.1),
    (h.above (lt_succ _)).prod (g.above (lt_succ _)) (inf.trans (le_succ _))⟩
  rcases h with h' | h'
  · rcases g with g' | g'
    · exact .inl (h'.prod g' inf)
    exact key g'.1
  exact key h'.1

/-- Let κ be infinite and κ < d. The partial ordering of all partial functions with fewer than κ
entries is d-Knaster if there are fewer than d possible values at each argument. -/
theorem sparse {A : I → Type u} (inf : ℵ₀ ≤ κ) (lt : κ < d) (size : ∀ i, #(A i) < d) :
    IsKnasterAt d (SmallSupport κ A) :=
  .of ⟨I, A, size, κ, lt, lookup, fun x ↦ x.mk_lt.le, fun _ _ e ↦
    (exists_le_le_iff_agree inf).mpr (agree_iff.mpr e)⟩

end IsKnasterAt

end Posets

/-! ### Factoring at a cardinal

Now we combine the two properties which occur in Easton's lemma. Both of them pass to products of
few factors, and so the same is true of the partial orderings which are isomorphic to the product of
a closed one and a Knaster one.
-/

namespace Posets
variable {b : Cardinal.{u}} {S S' : Type u} [Preorder S] [Preorder S']

/-- The isomorphism which exchanges the two inner factors of a product of four partial orderings. -/
def regroup (P Q X F : Type u) [Preorder P] [Preorder Q] [Preorder X] [Preorder F] :
    ((P × Q) × X × F) ≃o ((P × X) × Q × F) where
  toEquiv := .prodProdProdComm P Q X F
  map_rel_iff' := ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h ↦ ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

/-- Say that S *splits* at b if and only if it is isomorphic to a product H × L, where H is
<b-closed and L is b-Knaster. -/
def SplitsAt (b : Cardinal.{u}) (S : Type u) [Preorder S] : Prop :=
  ∃ (H L : Type u) (_ : Preorder H) (_ : Preorder L), IsLtClosed b H ∧ IsKnasterAt b L ∧
    Nonempty (H × L ≃o S)

namespace SplitsAt

/-- A b-Knaster partial ordering splits at b. -/
theorem of_knaster (h : IsKnasterAt b S) : SplitsAt b S :=
  ⟨PUnit.{u+1}, S, _, _, OnePointPoset.unit_closed b, h, ⟨.uniqueProd _ _⟩⟩

/-- A <b-closed partial ordering splits at b, for every infinite b. -/
theorem closed (inf : ℵ₀ ≤ b) (h : IsLtClosed b S) : SplitsAt b S :=
  have one := one_lt_aleph0.trans_le inf
  ⟨S, PUnit.{u+1}, _, _, h, .small one (mk_punit.trans_lt one), ⟨.prodUnique _ _⟩⟩

/-- For an infinite b the property passes to the product of two partial orderings. -/
theorem prod (h : SplitsAt b S) (h' : SplitsAt b S') (inf : ℵ₀ ≤ b) : SplitsAt b (S × S') := by
  obtain ⟨H, L, _, _, cl, k, ⟨i⟩⟩ := h
  obtain ⟨H', L', _, _, cl', k', ⟨i'⟩⟩ := h'
  exact ⟨H × H', L × L', _, _, closed_prod cl cl', k.prod k' inf,
    ⟨(regroup _ _ _ _).trans (i.prodCongr i')⟩⟩

/-- For a regular b the property passes to products of fewer than b factors, with full support. -/
theorem pi {K : Type u} {S : K → Type u} [∀ k, Preorder (S k)] (reg : b.IsRegular) (few : #K < b)
    (h : ∀ k, SplitsAt b (S k)) : SplitsAt b (∀ k, S k) := by
  choose H L _ _ cl k i using h
  exact ⟨∀ k, H k, ∀ k, L k, _, _, closed_pi cl, .family reg few k, ⟨{
    toEquiv := (Equiv.arrowProdEquivProdArrow K H L).symm.trans
      (.piCongrRight fun k ↦ (i k).some.toEquiv)
    map_rel_iff' := ⟨fun l ↦ ⟨fun k ↦ ((i k).some.le_iff_le.mp (l k)).1,
      fun k ↦ ((i k).some.le_iff_le.mp (l k)).2⟩, fun l k ↦ (i k).some.monotone ⟨l.1 k, l.2 k⟩⟩ }⟩⟩

end SplitsAt

end Posets

end TreeProperty
