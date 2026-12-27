module

public import NoAronszajn.MitchellForcing.TheForcing

/-!
# Harmless forcings

Let j be an elementary embedding with critical point ξ, given by a measure in V. In the next
chapter, GoodCardinals/UltrafiltersAtAPreparedCardinal, we lift j to the extension by
the preparation of ξ and by the forcings which its lottery absorbs. At an index of the global
iteration several other forcings stand beside them: partial orderings with fewer than ξ elements,
Cohen forcings of width less than ξ, and the second coordinate of a Mitchell-type forcing M(β,τ,ξ).
In this chapter we show that they do no harm.

What does this mean? It is not enough that j lifts to the extension by such a forcing Ṡ. The partial
ordering which adds the lifting has to be a product Q × Y, where Q is <t-closed in V and where Y is
a-Knaster, for certain cardinals a < t ≤ ξ. Moreover everything is defined over a partial ordering P
which is not closed at all, and in V^P we need lower bounds for certain descending sequences of
elements of Q. For this we use a second ordering of Q, which is a P-name and has the property
`HasLowerBounds` of Forcing/FullSupportIterations. We say that this name is *tame* if moreover it is
presented by the ordering of Q in V and Q is <t-closed. And we say that Ṡ is *harmless at ξ* if for
every measure which is normal and fine for the ordinals below ξ the embedding lifts to the extension
by Ṡ, where the lifting exists after forcing with a product Q × Y of this kind.

**The idea.** If Ṡ has fewer than ξ elements, then j does not move Ṡ, and there is nothing to do. A
condition of a Cohen forcing of width γ < ξ consists of fewer than γ pieces of information, each of
which gives one of fewer than ξ values to one coordinate. So the image of the forcing is the same
Cohen forcing with more coordinates, and the lifting exists after adding new Cohen subsets of γ. If
γ ≥ t, then the new Cohen conditions are <t-closed. If γ < a, then they are not sufficiently closed,
but they are a-Knaster, and this is good enough.

For the second coordinate of M(β,τ,ξ) one might expect more trouble, since it is defined over the
Cohen part. But we do not want to lift j to the extension by M(β,τ,ξ) itself. We compare the
conditions of the second coordinate *uniformly* with respect to the Cohen part: x extends y if this
is forced by all Cohen conditions. What remains is a forcing of the same kind as before. A condition
is a partial function with fewer than τ entries whose values are names. To every ordinal below ξ
there belong fewer than ξ arguments, and there are fewer than ξ possible values at each of them. So
j does not move what belongs to ordinals below ξ, and the image of the forcing is the product of the
original one with a new part, whose arguments belong to the ordinals from ξ on, below j(ξ). The new
part is <τ-closed, and no master condition is needed.

Finally, the full product of fewer than a harmless forcings is harmless.

## Main definitions

* `IsPresentedByGround`: a name for a partial ordering which is presented by a partial ordering in V
  with the same elements.
* `IsTame`: a name for a partial ordering which is presented by a closed partial ordering in V and
  which has lower bounds.
* `IsHarmless`: a forcing to which the embeddings with critical point ξ lift, where the lifting
  exists after forcing with the product of a tame forcing and a Knaster one.

## Main results

* `IsHarmless.family`: the full product of fewer than a harmless forcings is harmless.
* `IsHarmless.small`: a forcing with fewer than ξ elements is harmless.
* `IsHarmless.cohen`: Cohen forcings of width less than ξ are harmless.
* `IsHarmless.supportProd`: a product with small supports is harmless, if it is tame and if few
  factors belong to every ordinal below ξ.
* `IsHarmless.secondCoordinate`: the second coordinate of a Mitchell-type forcing is harmless, if it
  is compared uniformly.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open Posets Iterations CohenByNames PartialFunctions
open BV (closed_of_directed)

/-! ### Names which are presented by the ground model

Let S be a C-name for a partial ordering of a set Λ, and suppose that Λ also carries a partial
ordering in the ground model. The basic example is the term forcing. We need two things in order to
pass from one ordering to the other: the ordering of the ground model is the stronger one, and
whatever c forces to be an extension of y can be replaced, at c, by an extension of y in the ground
model. A second example are the partial functions whose values are names, that is, the conditions of
the Cohen part and of the second coordinate. In the ground model they are ordered by extension.
-/

section
variable {C C' Λ : Type u} [Preorder C] [Preorder C'] [Preorder Λ]

/-- Say that the partial ordering Λ presents the name S if and only if the following holds. If x
extends y in Λ, then every condition forces that x extends y. And if c forces that x extends y, then
there is an extension w of y in Λ which c forces to extend x. -/
structure IsPresentedByGround (S : PosetName C Λ) : Prop where
  ext : ∀ {x y}, x ≤ y → S.ForcedByAll x y
  lift : ∀ {c x y}, S.le c x y → ∃ w ≤ y, S.le c w x

/-- This remains true if S is regarded as a name over a partial ordering which projects to C. -/
theorem IsPresentedByGround.pull {S : PosetName C Λ} (h : IsPresentedByGround S)
    (e : Posets.Projection C' C) : IsPresentedByGround (S.pull e) where
  ext l _ := h.ext l _
  lift l := h.lift l

end

/-! ### Tame names

Let R be a C-name for an ordering of the set Q, where Q is a partial ordering of the ground model.
We collect the properties which we need if Q takes part in adding a lifting. The basic examples are
the term forcing for a sufficiently directed closed partial ordering, and partial functions whose
values are names. The property passes to products.
-/

section
variable {t a : Cardinal.{u}} {C C' Q Q' P₁ : Type u} [Preorder C] [Preorder C'] [Preorder Q]
    [Preorder Q'] [Preorder P₁]

/-- Say that the C-name R is *tame* if and only if it is presented by the partial ordering Q of the
ground model, Q is <t-closed, and R has lower bounds, for fewer than a requests over the factor P₁
of C. -/
structure IsTame (t a : Cardinal.{u}) (ζ : Posets.Projection C P₁) (R : PosetName C Q) : Prop
    extends IsPresentedByGround R where
  closed : IsLtClosed.{u, u} t Q
  bounds : HasLowerBounds a ζ R

namespace IsTame
variable {ζ : Posets.Projection C P₁} {R : PosetName C Q} {R' : PosetName C Q'}

/-- A tame name remains tame if it is regarded as a name over a partial ordering which projects to
C. -/
theorem pull (h : IsTame t a ζ R) (e : Posets.Projection C' C) : IsTame t a (e.comp ζ) (R.pull e) :=
  { h.toIsPresentedByGround.pull e with
    closed := h.closed
    bounds := h.bounds.pull e fun _ ↦ rfl }

/-- The product of two tame names is tame. -/
theorem both (h : IsTame t a ζ R) (h' : IsTame t a ζ R') : IsTame t a ζ (R.prodName R') where
  ext l _ := ⟨h.ext l.1 _, h'.ext l.2 _⟩
  lift l := by
    obtain ⟨w, k, e⟩ := h.lift l.1
    obtain ⟨w', k', e'⟩ := h'.lift l.2
    exact ⟨(w, w'), ⟨k, k'⟩, e, e'⟩
  closed := closed_prod h.closed h'.closed
  bounds := h.bounds.two h'.bounds

/-- A full product of tame names is tame. -/
theorem all {J : Type u} {Q : J → Type u} [∀ j, Preorder (Q j)] {R : ∀ j, PosetName C (Q j)}
    (h : ∀ j, IsTame t a ζ (R j)) : IsTame t a ζ (PosetName.all R) where
  ext l c j := (h j).ext (l j) c
  lift l := by
    choose w k e using fun j ↦ (h j).lift (l j)
    exact ⟨w, k, e⟩
  closed := closed_pi fun j ↦ (h j).closed
  bounds := .family fun j ↦ (h j).bounds

/-- The trivial name is tame. -/
theorem trivial (ζ : Posets.Projection C P₁) :
    IsTame t a ζ (PosetName.allEquivalent C PUnit.{u+1}) where
  ext _ _ := True.intro
  lift _ := ⟨_, le_rfl, True.intro⟩
  closed := closed_of_directed fun _ _ _ _ _ ↦ ⟨⟨⟩, fun _ ↦ le_rfl⟩
  bounds _ _ _ _ _ _ _ _ _ _ z _ := ⟨z, fun _ _ _ _ ↦ True.intro, fun _ ↦ True.intro⟩

/-- If R is forced to be <κ-directed closed for an infinite κ ≥ t, a, then R is tame, where the set
of its conditions carries the term ordering. -/
theorem of_directedClosed {κ : Cardinal.{u}} {D : Type u} {R : PosetName C D}
    (h : R.IsDirectedClosed κ) (inf : ℵ₀ ≤ κ) (tκ : t ≤ κ) (aκ : a ≤ κ)
    (ζ : Posets.Projection C P₁) : IsTame t a ζ R.wrapped where
  ext l := l
  lift l := by
    obtain ⟨w, e, k⟩ := h.refines inf _ _ _ l
    exact ⟨⟨w⟩, k, e⟩
  closed := (closed_of_directed h.fixed).mono tκ
  bounds := (h.wrapped.hasLowerBounds inf ζ).mono aκ

/-- For a regular κ ≥ t consider the product of names for equivalence relations with supports of
size less than κ. It is tame if it has lower bounds. In the ground model its elements are ordered as
functions. -/
theorem supportProd {κ : Cardinal.{u}} {I : Type u} {A : I → Type u} {S : ∀ i, PosetName C (A i)}
    (reg : κ.IsRegular) (tκ : t ≤ κ) (sym : ∀ i, (S i).IsSymmetric)
    (h : HasLowerBounds a ζ (PosetName.supportProd κ S)) :
    IsTame t a ζ (PosetName.supportProd κ S) where
  ext l := PosetName.supportProd_ext l
  lift := PosetName.supportProd_lift reg.aleph0_le sym
  closed := (LtPartialFunction.isLtClosed reg).mono tκ
  bounds := h

end IsTame

end

/-! ### Harmless forcings

Let U be a measure for ξ on a set Z. We suppose that every z in Z determines an ordinal pt z < ξ,
and that U is normal and fine for these ordinals. A lifting of the embedding to the extension by Λ,
after forcing with Q × Y, is described by `LiftsWithFactor`: the relation `mark (x, (q, e)) z m`
says that m, as the value at z of an element of j(Λ), lies below the image of x and of (q,e).

The definition contains one more condition. Both Λ and Q have two orderings, the one in V and the
one which is given by a C-name. The generic filters in which we are interested respect the second
orderings, and the lifting has to be compatible with this.
-/

section
variable {t a ξ : Cardinal.{u}} {C C' P₁ Λ : Type u} [Preorder C] [Preorder C'] [Preorder P₁]

/-- Say that the C-name S is *harmless at ξ* if and only if it is presented by a partial ordering Λ
of the ground model such that the following holds for every measure which is normal and fine for the
ordinals below ξ. The embedding lifts to the extension by Λ, after forcing with a product Q × Y,
where Y is a-Knaster and Q presents a tame name R. Moreover, the lifting respects the orderings S
and R: suppose that c forces x to extend y and q' to extend q; if m lies below the image of x and
q', then c forces that m extends some s which lies below the image of y and q (provided that there
is anything below this image at all). -/
def IsHarmless (t a ξ : Cardinal.{u}) (ζ : Posets.Projection C P₁) (S : PosetName C Λ) : Prop :=
  ∃ _ : Preorder Λ, IsPresentedByGround S ∧
    ∀ {Z : Type u} (U : Measure ξ Z) (pt : Z → Idx ξ), IsNormalFineFor U (fun z ↦ Iio (pt z)) →
    ∃ (Q Y : Type u) (_ : Preorder Q) (_ : Preorder Y) (_ : Nonempty Q) (_ : Nonempty Y)
    (R : PosetName C Q) (T : LiftsWithFactor U Λ (Q × Y)), IsTame t a ζ R ∧ IsKnasterAt a Y ∧
    ∀ {c x y q q' e z m}, S.le c x y → R.le c q' q → (∃ r, T.mark (y, (q, e)) z r) →
      T.mark (x, (q', e)) z m → ∃ s, T.mark (y, (q, e)) z s ∧ S.le c m s

namespace IsHarmless
variable {ζ : Posets.Projection C P₁} {S : PosetName C Λ}

/-- A harmless name remains harmless if it is regarded as a name over a partial ordering which
projects to C. -/
theorem pull (h : IsHarmless t a ξ ζ S) (e : Posets.Projection C' C) :
    IsHarmless t a ξ (e.comp ζ) (S.pull e) := by
  obtain ⟨o, p, h⟩ := h
  refine ⟨o, p.pull e, fun U pt hp ↦ ?_⟩
  obtain ⟨Q, Y, _, _, _, _, R, T, tame, ky, fit⟩ := h U pt hp
  exact ⟨Q, Y, _, _, ‹_›, ‹_›, R.pull e, T, tame.pull e, ky, fit⟩

/-- The full product of fewer than a harmless names is harmless, if a ≤ ξ is regular. -/
theorem family {J : Type u} {Λ : J → Type u} {S : ∀ j, PosetName C (Λ j)} (reg : a.IsRegular)
    (ax : a ≤ ξ) (few : #J < a) (h : ∀ j, IsHarmless t a ξ ζ (S j)) :
    IsHarmless t a ξ ζ (PosetName.all S) := by
  choose _ p h using h
  refine ⟨inferInstance, ⟨fun l c j ↦ (p j).ext (l j) c, fun l ↦ ?_⟩, fun U pt hp ↦ ?_⟩
  · choose w k e using fun j ↦ (p j).lift (l j)
    exact ⟨w, k, e⟩
  choose Q Y _ _ _ _ R T tame ky fit using fun j ↦ h j U pt hp
  let e : ((∀ j, Q j) × (∀ j, Y j)) ≃o (∀ j, Q j × Y j) := {
    toFun x j := (x.1 j, x.2 j)
    invFun x := (fun j ↦ (x j).1, fun j ↦ (x j).2)
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := ⟨fun l ↦ ⟨fun j ↦ (l j).1, fun j ↦ (l j).2⟩, fun l j ↦ ⟨l.1 j, l.2 j⟩⟩ }
  refine ⟨∀ j, Q j, ∀ j, Y j, inferInstance, inferInstance, inferInstance, inferInstance,
    PosetName.all R, (LiftsWithFactor.pi (few.trans_le ax) T).reorder e, .all tame,
    IsKnasterAt.family reg few ky, fun lx lq ⟨r, hr⟩ hm ↦ ?_⟩
  choose s i g using fun j ↦ fit j (lx j) (lq j) ⟨_, hr j⟩ (hm j)
  exact ⟨s, i, g⟩

/-- A name with fewer than ξ conditions is harmless for every a > 1, if names for its conditions can
be corrected. For the embedding does not move such a partial ordering. -/
theorem small (h : S.CanCorrectNames) (few : #Λ < ξ) (one : 1 < a) : IsHarmless t a ξ ζ S := by
  let _ : Preorder Λ := { le := S.ForcedByAll, le_refl := fun _ _ ↦ S.refl _ _,
                          le_trans := fun _ _ _ k l c ↦ S.trans (k c) (l c) }
  refine ⟨inferInstance, ⟨id, fun l ↦ ?_⟩, fun U pt _ ↦ ⟨PUnit, PUnit, inferInstance, inferInstance,
    inferInstance, inferInstance, _,
    (LiftsWithFactor.small U few).reorder (OrderIso.prodUnique _ _), .trivial ζ,
    .small one (mk_punit.trans_lt one), fun {c x y _ _ _ _ m} lx _ _ hm ↦
    ⟨y, le_refl y, S.trans ((show S.ForcedByAll m x from hm) c) lx⟩⟩⟩
  obtain ⟨w, e, k⟩ := h _ _ _ l
  exact ⟨w, k, e⟩

end IsHarmless

end

/-! ### Cohen forcings

Let L be a factor of C, and let γ < ξ be a regular cardinal. We consider the forcing which adds many
Cohen subsets of γ, where the values of the conditions are L-names (`cohenPoset`). We suppose that
there are fewer than ξ such names, and so the embedding only adds new coordinates. The lifting is
`NewCohenConditions.jointFn`, and we only have to compare the orderings.
-/

section
variable {t a γ ξ : Cardinal.{u}} {C L P₁ : Type u} [Preorder C] [Preorder L] [Preorder P₁]

/-- Let γ ≥ t, a be regular. The name for the Cohen conditions of width γ, whose values are L-names,
is tame over every factor of L. -/
theorem IsTame.cohen (reg : γ.IsRegular) (tγ : t ≤ γ) (aγ : a ≤ γ) (π : Posets.Projection C L)
    (η : Posets.Projection L P₁) (J : Type u) : IsTame t a (π.comp η) (cohenPoset γ π J) :=
  .supportProd reg tγ (fun _ ↦ bitPoset_isSymmetric.pull π)
    ((hasLowerBounds_cohenPoset reg π (π.comp η) η (fun _ ↦ rfl) J).mono aγ)

/-- Let a be infinite, and let γ < ξ be regular. The name for the Cohen conditions of width γ, whose
values are L-names, is harmless in two cases: if γ is at least as large as t and a, and if γ is less
than a. In the first case there have to be fewer than ξ values, and in the second one fewer than a.
-/
theorem IsHarmless.cohen (reg : γ.IsRegular) (inf : ℵ₀ ≤ a) (gx : γ < ξ) (few : #(BitName L) < ξ)
    (h : t ≤ γ ∧ a ≤ γ ∨ γ < a ∧ #(BitName L) < a) (π : Posets.Projection C L)
    (η : Posets.Projection L P₁) (J : Type u) :
    IsHarmless t a ξ (π.comp η) (cohenPoset γ π J) := by
  refine ⟨inferInstance, ⟨fun l ↦ PosetName.supportProd_ext l, PosetName.supportProd_lift
    reg.aleph0_le fun _ ↦ bitPoset_isSymmetric.pull π⟩, fun {Z} U pt _ ↦ ?_⟩
  let T := NewCohenConditions.jointFn U few reg.aleph0_le gx J
  have fit {c x y} {q q' : NewCohenConditions.NewCondition γ U J (BitName L)} {z m}
      (lx : (cohenPoset γ π J).le c x y)
      (lq : (cohenPoset γ π (NewCohenConditions.NewCoordinate U J)).le c q' q)
      (hr : ∃ r, T.mark (y, q) z r) (hm : T.mark (x, q') z m) :
      ∃ s, T.mark (y, q) z s ∧ (cohenPoset γ π J).le c m s := by
    obtain ⟨r, hr⟩ := hr
    obtain ⟨ry, rq⟩ := NewCohenConditions.jointFn_mark.mp hr
    obtain ⟨mx, mq⟩ := NewCohenConditions.jointFn_mark.mp hm
    -- We restrict r to the coordinates at which y or q requires a value. Then c forces that m
    -- extends this restriction.
    let E : Set J := {i | (∃ n, y.lookup i = some n) ∨
      ∃ g n, q.lookup g = some n ∧ NewCohenConditions.rep g.val z = i}
    refine ⟨restrictSupport E r, NewCohenConditions.jointFn_mark.mpr ⟨LtPartialFunction.le_def.mpr
      fun i n h ↦ lookup_restrict.mpr ⟨.inl ⟨n, h⟩, LtPartialFunction.le_def.mp ry h⟩,
      fun g n h ↦ lookup_restrict.mpr ⟨.inr ⟨g, n, h, rfl⟩, rq g n h⟩⟩, fun i n h ↦ ?_⟩
    obtain ⟨hi, h⟩ := lookup_restrict.mp h
    rcases hi with ⟨n₁, hy⟩ | ⟨g, n₁, hg, rfl⟩
    · obtain rfl := Option.some.inj ((LtPartialFunction.le_def.mp ry hy).symm.trans h)
      obtain ⟨n', a, b⟩ := lx i _ hy
      exact ⟨n', LtPartialFunction.le_def.mp mx a, b⟩
    obtain rfl := Option.some.inj ((rq g n₁ hg).symm.trans h)
    obtain ⟨n', a, b⟩ := lq g _ hg
    exact ⟨n', mq g n' a, b⟩
  have one : 1 < a := one_lt_aleph0.trans_le inf
  rcases h with ⟨tγ, aγ⟩ | ⟨γa, few⟩
  · exact ⟨_, PUnit, inferInstance, inferInstance, ⟨.empty γ reg.pos _⟩,
      inferInstance, _, T.reorder (OrderIso.prodUnique _ _), .cohen reg tγ aγ π η _,
      .small one (mk_punit.trans_lt one), fit⟩
  exact ⟨PUnit, _, inferInstance, inferInstance, inferInstance,
    ⟨.empty γ reg.pos _⟩, _, T.reorder (OrderIso.uniqueProd _ _), .trivial _,
    fn_knaster reg.aleph0_le γa few _, fun lx _ ↦ fit lx ((cohenPoset γ π _).refl _ _)⟩

end

/-! ### Products with small supports

We consider a product with supports of size less than τ, whose factors belong to the ordinals below
ξ. At a point z of the measure space the ordinals below pt z are the old ones. A condition of the
product is not changed by the embedding, as far as the old ordinals are concerned. For the new
ordinals we choose a condition q z of the same product at every point z, and we only use what it
says about the ordinals from pt z on. As always, such a function q is a condition of the image under
the embedding. The proof is the one for new Cohen conditions, and what makes it work is the
normality of the measure.
-/

section
open TauCeti.Forcing.LtPartialFunction
variable {t a τ ξ : Cardinal.{u}} {C P₁ J : Type u} [Preorder C] [Preorder P₁]
    {ζ : Posets.Projection C P₁} {A : Idx ξ × J → Type u} {S : ∀ i, PosetName C (A i)}

/-- Consider a product with supports of size less than τ < ξ, where τ is infinite. The factors have
fewer than ξ elements, they belong to ordinals less than ξ, and to each of these ordinals there
belong fewer than ξ factors. If the product is tame, then it is harmless. For the embedding does not
move what belongs to ordinals less than ξ, and it only adds new factors. -/
theorem IsHarmless.supportProd (inf : ℵ₀ ≤ τ) (lt : τ < ξ) (one : 1 < a) (fewJ : #J < ξ)
    (fewA : ∀ i, #(A i) < ξ) (tame : IsTame t a ζ (PosetName.supportProd τ S)) :
    IsHarmless t a ξ ζ (PosetName.supportProd τ S) := by
  let R := PosetName.supportProd τ S
  refine ⟨inferInstance, tame.toIsPresentedByGround, fun {Z} U pt points ↦ ?_⟩
  -- At the point z the early factors are those which belong to ordinals below pt z. A condition of
  -- the product is one of fewer than ξ conditions if all its factors are early.
  let early (z : Z) : Set (Idx ξ × J) := {i | i.1 < pt z}
  have N : IsNormalFineFor U fun z ↦ {x : SmallSupport τ A | x.dom ⊆ early z} :=
    ((points.prod (.univ U fewJ)).partials lt (inf.trans lt.le) fewA).congr (.of_forall fun z ↦
      Set.ext fun x ↦ ⟨fun h _ m ↦ (h m).1, fun h _ m ↦ ⟨h m, mem_univ _⟩⟩)
  have glue {E} {x : SmallSupport τ A} (y) (h : x.dom ⊆ E) :
      combine inf E x y ≤ x ∧ combine inf E x y ≤ restrictSupport Eᶜ y :=
    ⟨le_def.mpr fun i b e ↦ (ite_eq_left (h (mem_dom_iff_exists.mpr ⟨b, e⟩))).trans e,
      le_def.mpr fun i b e ↦ (ite_eq_right (lookup_restrict.mp e).1).trans (lookup_restrict.mp e).2⟩
  -- A condition of Q assigns a condition of the product to each z. Only the part of this condition
  -- outside of `early z` matters.
  let T : LiftsWithFactor U (SmallSupport τ A) (Z → SmallSupport τ A) := {
    mark k z m := k.1.dom ⊆ early z ∧ m ≤ k.1 ∧ m ≤ restrictSupport (early z)ᶜ (k.2 z)
    old h := h.2.1
    lower l h := ⟨h.1, l.trans h.2.1, l.trans h.2.2⟩
    possible k := (N.fine k.1).mono fun z e ↦ ⟨_, e, glue (k.2 z) e⟩
    mono {k _} l := (N.fine k.1).mono fun z e _ j ↦
      ⟨e, j.2.1.trans l.1, j.2.2.trans (restrictSupport_mono _ (l.2 z))⟩
    split k f ok := by
      -- By normality the early part of f(z) is the same for almost every z.
      obtain ⟨u, g⟩ := N.press (fun u z ↦ (k.1.dom ⊆ early z ∧ f z ≤ k.1 ∧
        f z ≤ restrictSupport (early z)ᶜ (k.2 z)) ∧ restrictSupport (early z) (f z) = u)
        (ok.mono fun z j ↦ ⟨_, restrictSupport_dom (early z) (f z), j, rfl⟩)
      -- The rest of f(z) is used to extend the second coordinate of k at z.
      have each (z : Z) : ∃ p ≤ k.2 z, f z ≤ restrictSupport (early z)ᶜ (k.2 z) →
          ∀ m, m ≤ restrictSupport (early z) (f z) → m ≤ restrictSupport (early z)ᶜ p →
            m ≤ f z := by
        by_cases e : f z ≤ restrictSupport (early z)ᶜ (k.2 z)
        · refine ⟨combine inf (early z)ᶜ (f z) (k.2 z), le_def.mpr fun i b hb ↦ ?_,
            fun _ m hm hm' ↦ le_def.mpr fun i b hb ↦ ?_⟩
          · by_cases n : i ∈ (early z)ᶜ
            · exact (ite_eq_left n).trans (le_def.mp e (lookup_restrict.mpr ⟨n, hb⟩))
            exact (ite_eq_right n).trans hb
          by_cases n : i ∈ early z
          · exact le_def.mp hm (lookup_restrict.mpr ⟨n, hb⟩)
          exact le_def.mp hm' (lookup_restrict.mpr ⟨n, (ite_eq_left n).trans hb⟩)
        exact ⟨k.2 z, le_rfl, fun a ↦ (e a).elim⟩
      choose p hp hq using each
      refine ⟨(u, p), ⟨?_, hp⟩, g.mono fun z ⟨j, e⟩ m hm ↦ hq z j.2.2 m (e ▸ hm.2.1) hm.2.2⟩
      obtain ⟨z, ⟨e, h, _⟩, rfl⟩ := g.exists
      exact le_def.mpr fun i b hb ↦
        lookup_restrict.mpr ⟨e (mem_dom_iff_exists.mpr ⟨b, hb⟩), le_def.mp h hb⟩ }
  refine ⟨_, PUnit, inferInstance, inferInstance, ⟨fun _ ↦ .empty τ (aleph0_pos.trans_le inf) A⟩,
    inferInstance, _, T.reorder (OrderIso.prodUnique _ _), .all fun _ ↦ tame,
    .small one (mk_punit.trans_lt one), fun {c x y q q' _ z m} lx lq ⟨r, hr⟩ hm ↦
    ⟨_, ⟨hr.1, glue (q z) hr.1⟩, fun i b hb ↦ ?_⟩⟩
  by_cases n : i ∈ early z
  · exact R.trans (tame.ext hm.2.1 c) lx i b ((ite_eq_left n).symm.trans hb)
  exact R.trans (tame.ext hm.2.2 c) (PosetName.restrict_mono (early z)ᶜ (lq z)) i b
    (lookup_restrict.mpr ⟨n, (ite_eq_right n).symm.trans hb⟩)

end

/-! ### The second coordinate of a Mitchell-type forcing

The second coordinate of M(β,τ,ξ) is a product with supports of size less than τ. To every ordinal
less than ξ there belong τ factors, which collapse it to τ, and each of them has fewer than ξ
elements. The factors are names over the base and the Cohen part. If the conditions are compared
uniformly, that is, at the largest condition of the Cohen part, then the factors become names over
the base, and we are in the situation of the preceding section.
-/

section
variable {t a β τ ξ : Cardinal.{u}} {P L P₁ : Type u} [Preorder P] [Preorder L]
    [Preorder P₁] {π : Posets.Projection P L}

/-- Let S be the second coordinate of a Mitchell-type forcing M(β,τ,ξ) over P, where τ ≥ t, a, and
suppose that its conditions are compared uniformly with respect to the Cohen part, that is, at the
largest condition of the Cohen part. Then S is harmless at ξ, over every factor P₁ of P. -/
theorem IsHarmless.secondCoordinate (r : MitchellParameters π β τ ξ) (tτ : t ≤ τ) (aτ : a ≤ τ)
    (one : 1 < a) (ζ : Posets.Projection P P₁) {nil : CohenCondition β L (Idx ξ)}
    (top : ∀ p x, r.cohen.le p x nil) :
    IsHarmless t a ξ ζ (r.second.initial (r.cohen.embed nil top)) := by
  let e := r.cohen.embed nil top
  have tame : IsTame t a ζ (r.second.initial e) :=
    .supportProd (S := fun j : Idx ξ × Idx τ ↦ (r.sameValue j.1).initial e) r.low tτ
      (fun j _ _ _ l ↦ r.sameValue_isSymmetric j.1 l)
      ((HasLowerBounds.initial e (r.second_hasLowerBounds ζ)).mono aτ)
  exact .supportProd (S := fun j : Idx ξ × Idx τ ↦ (r.sameValue j.1).initial e) r.low.aleph0_le
    r.below one ((mk_ord_toType τ).trans_lt r.below) (fun j ↦ r.card_value_lt j.1) tame

end

end TreeProperty
