module

public import NoAronszajn.Forcing.OperationsOnNames

/-!
# Lower bounds, and iterations with full support

Later we shall take care of infinitely many cardinals at once, and for each of them there will be
several steps: a preparation, and the two parts of a Mitchell-type forcing. Every step is defined
over a base W and over some of the earlier steps, and a condition assigns a value to every step,
without any restriction on the support. In this chapter we look at iterations of this kind in
general. We want to know that such an iteration is as closed as its steps are. For this we first
have to find the right notion of closure.

**The idea.** Let R be a name over F for a partial ordering, and recall what it means that R is
forced to be <κ-directed closed. We are given fewer than κ conditions, and a name which requests
some of them. If the requested ones are forced to be directed, then a single condition is forced to
be below all of them. This property is fragile. If we regard R as a name over a larger partial
ordering, then there are more names for requests, and there is no reason why R should still be
directed closed. Therefore we fix a factor P of F, and we consider only those requests which are
made by the conditions of P. Moreover we only care about what happens below a given condition f₀.
The resulting property is `HasLowerBounds`. It remains true if F is replaced by a larger partial
ordering, and it passes to two-step iterations and to products with full support.

This is all that we need for descending sequences, even if they are given by names over a large
partial ordering C which is not closed at all. For suppose that all sequences of this length in V^C
belong to V^P, where P has few elements. Then we may consider all pairs (i,p) such that p ∈ P
decides the i-th member of the sequence, and let p request the member which it decides. There are
few such pairs, and so the sequence has a lower bound (`Posets.exists_bound_of_names`).

Now for the iterations. A condition of the iteration over W is a function q which assigns to every k
an element q(k) of a set V_k, and these elements are compared by a name over a partial ordering F_k.
A condition of W together with the values q(i), for i < k, gives us a condition of F_k. So we can
construct q by recursion on k. As soon as the values q(i) are known for all i < k, we also know over
which condition of F_k we have to work, and we use the property of the k-th step. This is
`FullSupportIteration.exists_choice`.

There is one point which needs care. The hypotheses for the k-th step have to be verified at
arbitrary conditions of F_k, and not only at those which come from W and from the values q(i). For
this reason our definition of an iteration contains the following clause: if a condition e of F_k
extends one which comes from w and from the values q(i), then there are extensions of w and of these
values which give a condition below e. With this clause the verifications are straightforward.

In SingularSuccessors/UniformComparison we shall need a little more. There the lower bound has to
belong to a given generic filter for R. Suppose that z belongs to this filter and forces everything
requested into it. Then there should be a lower bound which extends z. We say in this case that R
has lower bounds *in the generic filter* (`HasLowerBoundsInFilter`). This stronger version of the
property is preserved in the first two situations, and it passes to products with small supports. If
F is small compared with the closure of R, then it follows from the directed closure of R.

At the end of the chapter we introduce a second way to compare the conditions of an iteration.
Suppose that an initial part F'_k of every F_k is given. The values at k are compared *uniformly* if
they are compared at all conditions of F_k with the same coordinate in F'_k. In this way we obtain
an iteration in which the k-th step is defined over F'_k, so that it sees less, and the original
iteration is a projection of it.

The results of this chapter are used wherever several Mitchell-type forcings are treated at once:
for the theorem on good singular cardinals, for the forcing at one index of the global iteration,
and for the bridges.

## Main definitions

* `HasLowerBounds`: lower bounds for requests which are made by a factor P.
* `HasLowerBoundsInFilter`: the stronger version, where the lower bounds belong to the generic
  filter.
* `FullSupportIteration`: a full support iteration along a linear order K, over a base W.
* `FullSupportIteration.toName`: this iteration as a single W-name for a partial ordering.
* `FullSupportIteration.uniform`: the iteration in which the values are compared uniformly, with its
  projection `FullSupportIteration.fromUniform` to the original one.

## Main results

* `Iterations.PosetName.IsDirectedClosed.hasLowerBounds`: a name which is forced to be <κ-directed
  closed has lower bounds.
* `Iterations.PosetName.IsDirectedClosed.hasLowerBoundsInFilter`: if it is a name over fewer than κ
  conditions, then it has lower bounds in the generic filter.
* `HasLowerBounds.pull`, `HasLowerBounds.after`, `HasLowerBounds.family`: the property is preserved
  if the name is read over a larger partial ordering, by two-step iterations, and by products with
  full support.
* `hasLowerBoundsInFilter_supportProd`: products with small supports have lower bounds in the
  generic filter if this is true of all factors.
* `coveredByTerms`: if names can be corrected, then a two-step iteration is a projection of the
  product with the term forcing.
* `addsNoSequences_of_small_base`: (Easton) a <b-directed closed name over fewer than b conditions
  adds no new sequences of length less than b.
* `Posets.exists_bound_of_names`: names for descending sequences have lower bounds, if a small
  factor has these sequences.
* `FullSupportIteration.exists_choice`: the recursion along K.
* `FullSupportIteration.hasLowerBounds`: if every step has lower bounds, then so does the iteration.
* `FullSupportIteration.exists_correction`: what is true at one condition can be made true at all
  conditions, by a change of the values at given steps.
-/

@[expose] public section

open Cardinal Set Order
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open Posets Iterations
open TauCeti.Forcing.LtPartialFunction

/-! ### Lower bounds for requests

We come to the definition. The requests are made by the conditions of a factor P, and we only care
about what happens below a given condition f₀. One more point is needed for the iterations. There
may be a condition z which is already below everything requested, as far as a certain f₁ ≤ f₀ is
concerned. Then f₁ should force that the lower bound extends z.

There is a stronger version of this last point. Suppose only that (f₁,z) forces everything requested
into the generic filter for R. In a separative partial ordering z would then be below everything
requested, but we do not assume that R is separative. Nevertheless the lower bound should extend z.
We say in this case that R has lower bounds *in the generic filter*. This is true if R is forced to
be <κ-directed closed and if F has fewer than κ elements. For then we can meet fewer than κ dense
subsets of the term forcing for R, and in this way we find an extension of z which is below
everything requested at f₁.

Both versions pass to larger partial orderings and to two-step iterations, and the second one also
passes to products with small supports.
-/

section
variable {κ τ : Cardinal.{u}} {F F' P P' Z Z' I : Type u} [Preorder F] [Preorder F'] [Preorder P]
    [Preorder P'] {S : Prop}

/-- Say that z inserts y at g if and only if every condition which is forced by g to extend z is
compatible with y. If this is true at all conditions below g, then the pair of g and z forces that y
belongs to the generic filter for R. -/
def _root_.TreeProperty.Iterations.PosetName.Inserts (R : PosetName F Z) (g : F) (z y : Z) : Prop :=
  ∀ x, R.le g x z → ∃ q ≤ g, ∃ x', R.le q x' x ∧ R.le q x' y

/-- Say that R has lower bounds, for fewer than κ requests over P, if and only if for any fewer than
κ conditions of R, and for every P-name for a directed set of them, there is one condition of R
which is forced to be below all members of this set.

In detail, the set is given by those conditions of P which request a member f i of it, and all this
is considered below a condition f₀. If T is true, then we are also given a condition z which is
forced by some f₁ ≤ f₀ to be below everything requested, and then f₁ has to force that the lower
bound w extends z. If S is true, then we require this for every z which inserts everything
requested, at the conditions below f₁. -/
def HasLowerBounds (κ : Cardinal.{u}) (π : Posets.Projection F P) (R : PosetName F Z)
    (S : Prop := False) : Prop :=
  ∀ (T : Prop) (f₀ f₁ : F), f₁ ≤ f₀ → ∀ (I : Type u), #I < κ →
    ∀ (f : I → Z) (A : I → P → Prop), KeptByExtensions A →
    (∀ g ≤ f₀, ∀ i j, A i (π g) → A j (π g) → ∃ q ≤ g, ∃ k, A k (π q) ∧ R.le q (f k) (f i) ∧
    R.le q (f k) (f j)) →
    ∀ z, (T → ∀ g ≤ f₁, ∀ i, A i (π g) → (¬S → R.le g z (f i)) ∧ (S → R.Inserts g z (f i))) →
    ∃ w, (∀ g ≤ f₀, ∀ i, A i (π g) → R.le g w (f i)) ∧ (T → R.le f₁ w z)

/-- Say that R has lower bounds in the generic filter, for fewer than κ requests over P, if and only
if it has lower bounds in the stronger sense, where S is true. This means that every generic filter
for R which contains all members of the given set also contains a lower bound. -/
abbrev HasLowerBoundsInFilter (κ : Cardinal.{u}) (π : Posets.Projection F P) (R : PosetName F Z) :
    Prop := HasLowerBounds κ π R True

/-- The property for κ implies the property for every smaller cardinal. -/
theorem HasLowerBounds.mono {π : Posets.Projection F P} {R : PosetName F Z}
    (h : HasLowerBounds κ π R S) (l : τ ≤ κ) : HasLowerBounds τ π R S :=
  fun T f₀ f₁ a I few ↦ h T f₀ f₁ a I (few.trans_le l)

/-- The second property implies the first one. -/
theorem HasLowerBoundsInFilter.weak {π : Posets.Projection F P} {R : PosetName F Z}
    (h : HasLowerBoundsInFilter κ π R) : HasLowerBounds κ π R :=
  fun T f₀ f₁ a I few f A m act z low ↦ h T f₀ f₁ a I few f A m act z fun t g hg i x ↦
    ⟨fun n ↦ (n trivial).elim, fun _ y l ↦
      ⟨g, le_rfl, y, R.refl _ _, R.trans l ((low t g hg i x).1 not_false)⟩⟩

/-- Let κ be infinite. If R is forced to be <κ-directed closed, then it has lower bounds, for fewer
than κ requests over every factor P. -/
theorem _root_.TreeProperty.Iterations.PosetName.IsDirectedClosed.hasLowerBounds
    {R : PosetName F Z} (b : R.IsDirectedClosed κ) (inf : ℵ₀ ≤ κ)
    (π : Posets.Projection F P) : HasLowerBounds κ π R := by
  intro T f₀ f₁ l I few f A m act z low
  -- We add z to the family. It is requested by the conditions below f₁, if T is true.
  let F' (i : Option I) := i.elim z f
  let B : Option I → F → Prop
    | none => fun p ↦ T ∧ p ≤ f₁
    | some i => fun p ↦ A i (π p) ∧ p ≤ f₀
  have size := option_small inf few
  -- The requests are directed: below f₁ the condition z extends all other requested ones.
  obtain ⟨w, hw⟩ := b _ size F' B (by
      rintro (_|i) p q l x
      · exact ⟨x.1, l.trans x.2⟩
      exact ⟨m i (π.mono l) x.1, l.trans x.2⟩) (by
      rintro p (_|i) (_|j) x y
      · exact ⟨p, le_rfl, none, x, R.refl _ _, R.refl _ _⟩
      · exact ⟨p, le_rfl, none, x, R.refl _ _, (low x.1 p x.2 j y.1).1 not_false⟩
      · exact ⟨p, le_rfl, none, y, (low y.1 p y.2 i x.1).1 not_false, R.refl _ _⟩
      obtain ⟨q, hq, k, e, u, v⟩ := act p x.2 i j x.1 y.1
      exact ⟨q, hq, some k, ⟨e, hq.trans x.2⟩, u, v⟩)
  exact ⟨w, fun g hg i a ↦ hw (some i) g ⟨a, hg⟩, fun t ↦ hw none f₁ ⟨t, le_rfl⟩⟩

/-- Let κ be infinite, and let F have fewer than κ elements. If R is forced to be <κ-directed
closed, then it has lower bounds in the generic filter, for fewer than κ requests over every factor
P. -/
theorem _root_.TreeProperty.Iterations.PosetName.IsDirectedClosed.hasLowerBoundsInFilter
    {R : PosetName F Z} (b : R.IsDirectedClosed κ) (inf : ℵ₀ ≤ κ)
    (few : #F < κ) (π : Posets.Projection F P) : HasLowerBoundsInFilter κ π R := by
  intro T f₀ f₁ l I small f A m act z low
  -- Claim. Some extension of z, in the sense of the term forcing, is below everything requested at
  -- the conditions below f₁. For every p ≤ f₁ which requests f i, the extensions x of z such that
  -- some q ≤ p forces x to be below f i are dense below z. There are fewer than κ pairs (p,i), and
  -- since the term forcing is <κ-closed, we can meet all these dense sets.
  let Q := R.TermForcing
  obtain ⟨y, yz, hy⟩ := exists_meeting_all (Q := Q)
    (BV.closed_of_directed b.fixed).isLtDistributive (prod_small inf few small)
    (fun a x ↦ (∃ y ≤ x, y ≤ (⟨z⟩ : Q)) → T → a.1 ≤ f₁ → A a.2 (π a.1) →
      ∃ q ≤ a.1, R.le q x.val (f a.2))
    (fun a x x' k h ⟨y, u, v⟩ t p r ↦ by
      obtain ⟨q, hq, e⟩ := h ⟨y, u.trans k, v⟩ t p r
      exact ⟨q, hq, R.trans (k q) e⟩)
    (fun a x ↦ by
      by_cases c : (∃ y ≤ x, y ≤ (⟨z⟩ : Q)) ∧ T ∧ a.1 ≤ f₁ ∧ A a.2 (π a.1)
      swap
      · exact ⟨x, le_rfl, fun u t p r ↦ (c ⟨u, t, p, r⟩).elim⟩
      obtain ⟨⟨y, u, v⟩, t, p, r⟩ := c
      obtain ⟨q, hq, x', k, k'⟩ := (low t _ p _ r).2 trivial y.val (v _)
      obtain ⟨w, e, e'⟩ := b.refines inf q x' y.val k
      exact ⟨⟨w⟩, fun c ↦ R.trans (e' c) (u c), fun _ _ _ _ ↦ ⟨q, hq, R.trans e k'⟩⟩) ⟨z⟩
  obtain ⟨w, hw, hz⟩ := b.hasLowerBounds inf π T f₀ f₁ l I small f A m act y.val fun t g hg i a ↦
    ⟨fun _ ↦ R.dense fun p hp ↦ hy (p, i) ⟨y, le_rfl, yz⟩ t (hp.trans hg) (m i (π.mono hp) a),
      False.elim⟩
  exact ⟨w, hw, fun t ↦ R.trans (hz t) (yz f₁)⟩

/-- In particular this is true for all κ if R is forced to be <κ-directed closed for every κ. -/
theorem hasLowerBoundsInFilter_of_all {R : PosetName F Z} (b : ∀ κ, R.IsDirectedClosed κ)
    (κ : Cardinal.{u}) (π : Posets.Projection F P) : HasLowerBoundsInFilter κ π R :=
  ((b (succ (max (max ℵ₀ κ) #F))).hasLowerBoundsInFilter
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_succ _)))
    (lt_succ_of_le (le_max_right _ _)) π).mono
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_succ _)))

/-- The property is preserved if R is regarded as a name over a partial ordering F' which projects
to F. The requests are still made by P. -/
theorem HasLowerBounds.pull {π : Posets.Projection F P} {R : PosetName F Z}
    (h : HasLowerBounds κ π R S) (e : Posets.Projection F' F)
    {π' : Posets.Projection F' P} (fac : ∀ x, π' x = π (e x)) :
    HasLowerBounds κ π' (R.pull e) S := by
  intro T f₀ f₁ l I few f A m act z low
  obtain ⟨w, a, b⟩ := h T (e f₀) (e f₁) (e.mono l) I few f A m (by
    intro g hg i j x y
    obtain ⟨g', hg', k⟩ := e.lift f₀ g hg
    obtain ⟨q, hq, n, c, u, v⟩ :=
      act g' hg' i j (by rw [fac]; exact m i (π.mono k) x) (by rw [fac]; exact m j (π.mono k) y)
    exact ⟨e q, (e.mono hq).trans k, n, by rwa [← fac], u, v⟩) z (by
    intro t g hg i x
    have over (r) (hr : r ≤ g) : ∃ g' ≤ f₁, e g' ≤ r ∧ A i (π' g') := by
      obtain ⟨g', hg', k⟩ := e.lift f₁ r (hr.trans hg)
      exact ⟨g', hg', k, by rw [fac]; exact m i (π.mono (k.trans hr)) x⟩
    refine ⟨fun n ↦ R.dense fun r hr ↦ ?_, fun s y hy ↦ ?_⟩
    · obtain ⟨g', hg', k, a⟩ := over r hr
      exact ⟨e g', k, (low t g' hg' i a).1 n⟩
    obtain ⟨g', hg', k, a⟩ := over g le_rfl
    obtain ⟨q, hq, y', u, v⟩ := (low t g' hg' i a).2 s y (R.mono k hy)
    exact ⟨e q, (e.mono hq).trans k, y', u, v⟩)
  exact ⟨w, fun g hg i x ↦ a (e g) (e.mono hg) i (by rwa [← fac]), b⟩

/-- The property passes to two-step iterations. -/
theorem HasLowerBounds.after {π : Posets.Projection F P} {R : PosetName F Z}
    {R' : PosetName R.TwoStep Z'} (h : HasLowerBounds κ π R S)
    (g : HasLowerBounds κ (R.fst.comp π) R' S) :
    HasLowerBounds κ π (twoStep R R') S := by
  intro T f₀ f₁ l I few f A m act z low
  -- We begin with a lower bound w for the first coordinates.
  obtain ⟨w, a, b⟩ := h T f₀ f₁ l I few (fun i ↦ (f i).1) A m (by
    intro p hp i j x y
    obtain ⟨q, hq, k, e, u, v⟩ := act p hp i j x y
    exact ⟨q, hq, k, e, u.1, v.1⟩) z.1 (fun t p hp i e ↦
      ⟨fun n ↦ ((low t p hp i e).1 n).1, fun s x hx ↦ by
        obtain ⟨q, hq, x', u, v⟩ := (low t p hp i e).2 s (x, z.2) ⟨hx, R'.refl _ _⟩
        exact ⟨q, hq, x'.1, u.1, v.1⟩⟩)
  -- Then we take a lower bound for the second coordinates, below the condition (f₀,w).
  obtain ⟨w', a', b'⟩ := g T (f₀, w) (f₁, w) ⟨l, R.refl _ _⟩ I few (fun i ↦ (f i).2) A m (by
    rintro ⟨p, x₀⟩ ⟨hp, hx⟩ i j x y
    obtain ⟨q, hq, k, e, u, v⟩ := act p hp i j x y
    have hx : R.le p x₀ w := hx
    have s : (show R.TwoStep from (q, x₀)) ≤ (q, (f k).1) :=
      ⟨le_rfl, R.trans (R.mono hq hx) (a q (hq.trans hp) k e)⟩
    exact ⟨(q, x₀), ⟨hq, R.refl _ _⟩, k, e, R'.mono s u.2, R'.mono s v.2⟩) z.2 (by
    rintro t ⟨p, x₀⟩ ⟨hp, hx⟩ i x
    have hx : R.le p x₀ z.1 := R.trans hx (R.mono hp (b t))
    refine ⟨fun n ↦ R'.mono (show (show R.TwoStep from (p, x₀)) ≤ (p, z.1) from ⟨le_rfl, hx⟩)
      ((low t p hp i x).1 n).2, fun s y hy ↦ ?_⟩
    obtain ⟨q, hq, y', u, v⟩ := (low t p hp i x).2 s (x₀, y) ⟨hx, hy⟩
    exact ⟨(q, y'.1), ⟨hq, u.1⟩, y'.2, u.2, v.2⟩)
  exact ⟨(w, w'), fun p hp i e ↦ ⟨a p hp i e, a' (p, w) ⟨hp, R.refl _ _⟩ i e⟩, fun t ↦ ⟨b t, b' t⟩⟩

/-- The property passes to the product of two partial orderings. -/
theorem HasLowerBounds.two {Y₁ Y₂ : Type u} {π : Posets.Projection F P}
    {R₁ : PosetName F Y₁} {R₂ : PosetName F Y₂} (h₁ : HasLowerBounds κ π R₁ S)
    (h₂ : HasLowerBounds κ π R₂ S) : HasLowerBounds κ π (R₁.prodName R₂) S :=
  h₁.after (R' := R₂.pull R₁.fst) (h₂.pull R₁.fst fun _ ↦ rfl)

/-- Lower bounds in the generic filter, for fewer than τ requests, exist for products with supports
of size less than κ if they exist for every factor. Here κ ≥ τ is regular. -/
theorem hasLowerBoundsInFilter_supportProd (reg : κ.IsRegular) (l : τ ≤ κ) {A' : I → Type u}
    {S : ∀ i, PosetName F (A' i)} {π : Posets.Projection F P}
    (h : ∀ i, HasLowerBoundsInFilter τ π (S i)) :
    HasLowerBoundsInFilter τ π (PosetName.supportProd κ S) := by
  intro T f₀ f₁ ll J few f A m act z low
  -- The support of the lower bound is the union of all supports which occur. It has size less than
  -- κ, since κ is regular.
  let D := (⋃ j, (f j).dom) ∪ z.dom
  have small : #D < κ := (mk_union_le _ _).trans_lt (add_lt_of_lt reg.aleph0_le
    ((card_iUnion_lt_iff_forall_of_isRegular reg (few.trans_le l)).mpr fun j ↦
    (f j).mk_dom_lt) z.mk_dom_lt)
  -- Claim. At each coordinate i in this set there is a lower bound y for the values which are
  -- requested, and f₁ forces it to extend the value of z, if this is defined. We apply the
  -- hypothesis for the i-th factor to those members of the family which have a value at i.
  have point (i : D) : ∃ y : A' i.val,
    (∀ g ≤ f₀, ∀ j, A j (π g) → ∀ b, (f j).lookup i.val = some b → (S i.val).le g y b) ∧
      (T → ∀ b, z.lookup i.val = some b → (S i.val).le f₁ y b) := by
    let K := {j : J // i.val ∈ (f j).dom}
    let v (k : K) := (f k.val).atPoint i.val k.property
    have get (k : K) : (f k.val).lookup i.val = some (v k) := (f k.val).get _ k.property
    have inh : Nonempty (A' i.val) := by
      rcases i.property with h | h
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h
        exact ⟨(f j).atPoint _ hj⟩
      exact ⟨z.atPoint _ h⟩
    let z₀ : A' i.val := if hz : i.val ∈ z.dom then z.atPoint _ hz else Classical.arbitrary _
    have e (hz : i.val ∈ z.dom) : z.lookup i.val = some z₀ := by
      rw [show z₀ = z.atPoint _ hz from dite_eq_left hz]
      exact z.get _ hz
    obtain ⟨y, a, b⟩ := h i.val (T ∧ i.val ∈ z.dom) f₀ f₁ ll K ((mk_subtype_le _).trans_lt few) v
        (fun k ↦ A k.val) (fun k ↦ m k.val) (by
        intro g hg j k x y
        obtain ⟨q, hq, n, e, u, w⟩ := act g hg j.val k.val x y
        have hn : i.val ∈ (f n).dom := PosetName.supportProd_dom u j.property
        exact ⟨q, hq, ⟨n, hn⟩, e, PosetName.supportProd_le_at u (get j) (get ⟨n, hn⟩),
            PosetName.supportProd_le_at w (get k) (get ⟨n, hn⟩)⟩) z₀ (by
        -- Let x extend the value of z at i. Then z with the new value x at i has a common extension
        -- with f k, and its value at i is as required.
        refine fun ⟨t, hz⟩ g hg k r ↦ ⟨fun n ↦ (n trivial).elim, fun _ x hx ↦ ?_⟩
        obtain ⟨q, hq, x', u, u'⟩ := (low t g hg k.val r).2 trivial
            (PosetName.changeAt reg.aleph0_le z i x) (by
          intro j c hc
          by_cases ne : j = i
          · subst ne
            obtain rfl := Option.some.inj ((e hz).symm.trans hc)
            exact ⟨x, PosetName.here _ z _ _, hx⟩
          exact ⟨c, (PosetName.away _ z x ne).trans hc, (S j).refl _ _⟩)
        obtain ⟨y, hy, l⟩ := u i x (PosetName.here _ z _ _)
        exact ⟨q, hq, y, l, PosetName.supportProd_le_at u' (get k) hy⟩)
    refine ⟨y, fun g hg j x c hc ↦ ?_, fun t c hc ↦ ?_⟩
    · let k : K := ⟨j, mem_dom_iff_exists.mpr ⟨c, hc⟩⟩
      rw [Option.some.inj (hc.symm.trans (get k))]
      exact a g hg k x
    have hz : i.val ∈ z.dom := mem_dom_iff_exists.mpr ⟨c, hc⟩
    rw [Option.some.inj (hc.symm.trans (e hz))]
    exact b ⟨t, hz⟩
  -- This proves the claim, and the values y give the lower bound for the product.
  choose y ha hb using point
  refine ⟨SmallSupport.pack D small y, fun g hg j x i b e ↦ ?_, fun t i b e ↦ ?_⟩
  · have hi : i ∈ D := .inl (mem_iUnion.mpr ⟨j, mem_dom_iff_exists.mpr ⟨b, e⟩⟩)
    exact ⟨y ⟨i, hi⟩, SmallSupport.packed (size := small) hi, ha ⟨i, hi⟩ g hg j x b e⟩
  have hi : i ∈ D := .inr (mem_dom_iff_exists.mpr ⟨b, e⟩)
  exact ⟨y ⟨i, hi⟩, SmallSupport.packed (size := small) hi, hb ⟨i, hi⟩ t b e⟩

/-- The property `HasLowerBounds` passes to full products. -/
theorem HasLowerBounds.family {J : Type u} {Y : J → Type u} {π : Posets.Projection F P}
    {R : ∀ j, PosetName F (Y j)} (h : ∀ j, HasLowerBounds κ π (R j)) :
    HasLowerBounds κ π (PosetName.all R) := by
  intro T f₀ f₁ l I few f A m act z low
  choose w a b using fun j ↦ h j T f₀ f₁ l I few (fun i ↦ f i j) A m (fun g hg i i' x y ↦ by
    obtain ⟨q, hq, k, c, u, v⟩ := act g hg i i' x y
    exact ⟨q, hq, k, c, u j, v j⟩) (z j) fun t g hg i x ↦
      ⟨fun n ↦ (low t g hg i x).1 n j, False.elim⟩
  exact ⟨w, fun g hg i x j ↦ a j g hg i x, fun t j ↦ b j t⟩

/-- Lower bounds for requests over P are also lower bounds for requests over a factor of P. -/
theorem HasLowerBounds.over {π : Posets.Projection F P} {R : PosetName F Z}
    (h : HasLowerBounds κ π R S) (ρ : Posets.Projection P P') :
    HasLowerBounds κ (π.comp ρ) R S :=
  fun T f₀ f₁ l I few f A m ↦
    h T f₀ f₁ l I few f (fun i p ↦ A i (ρ p)) fun i _ _ l ↦ m i (ρ.mono l)

/-- The property `HasLowerBounds` passes to an initial part of the partial ordering. -/
theorem HasLowerBounds.initial {R : PosetName F Z} (e : InitialPart P F)
    {ζ : Posets.Projection P P'} (h : HasLowerBounds κ (e.take.comp ζ) R) :
    HasLowerBounds κ ζ (R.initial e) := by
  intro T f₀ f₁ l I few f A m act z low
  obtain ⟨w, a, b⟩ := h T (e.put f₀) (e.put f₁) (e.mono l) I few f A m (fun g hg i j x y ↦ by
    obtain ⟨q, hq, k, r, u, v⟩ := act (e.take g) (e.iff.mp hg) i j x y
    obtain ⟨g', lg, lq⟩ := e.take.lift g q hq
    exact ⟨g', lg, k, m k (ζ.mono lq) r, R.mono (e.iff.mpr lq) u, R.mono (e.iff.mpr lq) v⟩) z
    fun t g hg i x ↦
      ⟨fun n ↦ R.mono (e.above g) ((low t _ (e.iff.mp hg) i x).1 n), False.elim⟩
  refine ⟨w, fun g hg i x ↦ a (e.put g) (e.mono hg) i ?_, b⟩
  exact (congrArg (fun p ↦ A i (ζ p)) (e.read g)).mpr x

/-- If W has a largest condition, and if R has lower bounds for requests which are made by W itself,
then R is forced to be <κ-directed closed. -/
theorem HasLowerBounds.bounds {W Z : Type u} [Preorder W] [OrderTop W] {R : PosetName W Z}
    (h : HasLowerBounds κ (Posets.Projection.refl W) R) (nil : Z) :
    R.IsDirectedClosed κ := by
  intro I few f A m act
  obtain ⟨w, a, _⟩ :=
    h False ⊤ ⊤ le_rfl I few f A m (fun g _ i j x y ↦ act g i j x y) nil False.elim
  exact ⟨w, fun i p x ↦ a p le_top i x⟩

end

/-! ### Term forcing as a factor

Let T be a name over F for a partial ordering. If names for conditions of T can be corrected, then
the two-step iteration F ∗ T is a projection of the product of F with the term forcing for T, and
the coordinate in F is kept. If T has lower bounds as above, then its term forcing is closed in V.
Suppose for example that T is forced to be <b-directed closed, and that F has fewer than b elements.
Then by Easton's lemma T adds no new sequences of length less than b to V^F.
-/

section
open BV (DirectedClosed closed_of_directed)
variable {κ b : Cardinal.{u}} {F P X : Type u} [Preorder F] [Preorder P]

/-- If R has lower bounds, for fewer than κ requests, and if F has a largest condition, then the
term forcing for R is <κ-directed closed. -/
theorem HasLowerBounds.termForcing_directedClosed [OrderTop F] {π : Posets.Projection F P}
    {R : PosetName F X} (h : HasLowerBounds κ π R) : DirectedClosed κ R.TermForcing := by
  intro I n few f dir
  obtain ⟨w, hw, _⟩ := h False ⊤ ⊤ le_rfl I few (fun i ↦ (f i).val) (fun _ _ ↦ True)
      (fun _ _ _ _ _ ↦ trivial) (fun g _ i j _ _ ↦ by
      obtain ⟨k, l, l'⟩ := dir i j
      exact ⟨g, le_rfl, k, trivial, l g, l' g⟩) (f n.some).val False.elim
  exact ⟨⟨w⟩, fun i p ↦ hw p le_top i trivial⟩

/-- If names can be corrected for T, and if E projects to F, then the two-step iteration E ∗ T is a
projection of the product of the term forcing for T with E, and the coordinate in E is kept. -/
def coveredByTerms (T : PosetName F X) (h : T.CanCorrectNames) {E : Type u} [Preorder E]
    (π : Posets.Projection E F) : CoveredIteration T.TermForcing E (T.pull π).TwoStep where
  onto := {
    toFun x := (x.2, x.1.val)
    mono _ _ l := ⟨l.2, l.1 _⟩
    lift := by
      rintro ⟨x, c⟩ ⟨d, y⟩ ⟨l, k⟩
      obtain ⟨w, a, b⟩ := h (π d) y x.val k
      exact ⟨(⟨w⟩, d), ⟨b, l⟩, le_rfl, a⟩ }
  dense x := ⟨(⟨x.2⟩, x.1), le_rfl⟩
  restrict := (T.pull π).fst
  exactLow _ _ := rfl

/-- (Easton) Let b be regular, let F have fewer than b elements, and let T be forced to be
<b-directed closed. Then T adds no new sequences of length less than b to V^F. -/
theorem addsNoSequences_of_small_base (T : PosetName F X) (reg : b.IsRegular) (few : #F < b)
    (bd : T.IsDirectedClosed b) : AddsNoSequences T.fst b :=
  (coveredByTerms T (bd.refines reg.aleph0_le) (.refl _)).addsNoSequences
    (closed_of_directed bd.fixed) (.of_cc reg (cc_of_size few))

/-- Let S be a projection of T × W, and let W be a projection of Q × A, both in the sense of
`Posets.CoveredIteration`. Then S is a projection of (T × Q) × A in the same sense. -/
def CoveredIteration.trans {T W S Q A : Type u} [Preorder T] [Preorder W] [Preorder S] [Preorder Q]
    [Preorder A] (Z : CoveredIteration T W S) (E : CoveredIteration Q A W) :
    CoveredIteration (T × Q) A S where
  onto := ((projectionOfIso (OrderIso.prodAssoc T Q A)).comp ((Projection.refl T).prod E.onto)).comp
    Z.onto
  dense := ((iso_onto _).comp
    (dense_image_prod (π := Projection.refl T) (fun x ↦ ⟨x, le_rfl⟩) E.dense)).comp Z.dense
  restrict := Z.restrict.comp E.restrict
  exactLow x p := by
    change E.restrict (Z.restrict (Z.onto (x.1, E.onto (x.2, p)))) = p
    rw [Z.exactLow, E.exactLow]

end

/-! ### Lower bounds for names of sequences

Let T be a name over L for a partial ordering which is forced to be directed closed, and let C be a
partial ordering which projects to L. Does a C-name for a descending sequence of conditions have a
lower bound? The difficulty is that directed closure refers to families of conditions in the ground
model. Suppose that L projects to a small partial ordering P₁, and that every sequence of the given
length in V^C belongs to V^{P₁}. Then we may consider all pairs (i,p) where p ∈ P₁ decides the i-th
member of the sequence. There are few such pairs, and the values which they give form a family in
the ground model. The conditions of P₁ request those members which they decide. These form a
descending sequence, so they are directed, and we obtain a lower bound.
-/

namespace Posets
variable {κ : Cardinal.{u}} {C L V P₁ : Type u} [Preorder C] [Preorder L] [Preorder P₁]

/-- Names for descending sequences have lower bounds. Let κ be infinite, and let T be an L-name for
a partial ordering of V which has lower bounds, for fewer than κ requests over P₁; here C projects
to L, and L projects to P₁, which has fewer than κ elements. Let fewer than κ names f i over C be
given, along a linear ordering I, and suppose that c forces their values to be descending. If I has
fewer than d elements, and if V^{P₁} has all sequences in V^C of this size with values in V
(`reads`), then some r ≤ c forces a single element q of V to be below all of them. -/
theorem exists_bound_of_names (T : Iterations.PosetName L V) (ρ : Posets.Projection C L)
    (η : Posets.Projection C P₁) (ζ : Posets.Projection L P₁) (fac : ∀ c, η c = ζ (ρ c))
    {d : Cardinal.{u}} (reads : AddsNoSequences η d) (inf : ℵ₀ ≤ κ)
    (bound : HasLowerBounds κ ζ T) (few : #P₁ < κ) [Nonempty V] {I : Type u}
    [LinearOrder I] (sd : #I < d) (sk : #I < κ) (f : I → ElementName C V) (c : C)
    (dec : ∀ i j, i ≤ j → ∀ r ≤ c, ∀ x y, (f i).read r x → (f j).read r y → T.le (ρ r) y x) :
    ∃ r ≤ c, ∃ q, ∀ t ≤ r, ∀ i y, (f i).read t y → T.le (ρ t) q y := by
  -- Let g i be a P₁-name for the i-th member of the sequence, below r.
  obtain ⟨r, hr, g, hg⟩ := reads I V sd f c
  -- We consider all pairs a = (i,p) with p ∈ P₁. Let v a be the value of g i which is decided by p,
  -- if there is one. This member of the family is requested by all extensions of p in P₁.
  let v (a : I × P₁) : V := if h : ∃ x, (g a.1).read a.2 x then h.choose else Classical.arbitrary V
  have hv (a : I × P₁) {x} (h : (g a.1).read a.2 x) : v a = x := by
    have e : ∃ x, (g a.1).read a.2 x := ⟨x, h⟩
    rw [show v a = e.choose from dite_eq_left e]
    exact (g a.1).unique e.choose_spec h
  let A (a : I × P₁) (l : P₁) := l ≤ a.2 ∧ (g a.1).read a.2 (v a)
  -- The requests are directed: of two requested members, one belongs to a later member of the
  -- sequence, and it extends the other one.
  obtain ⟨w, hw, _⟩ := bound False (ρ r) (ρ r) le_rfl (I × P₁) (prod_small inf sk few) v A
      (fun a _ _ l h ↦ ⟨l.trans h.1, h.2⟩) (by
      rintro l lr ⟨i, p⟩ ⟨j, p'⟩ ⟨lp, a⟩ ⟨lp', b⟩
      obtain ⟨s, hs, e⟩ := ρ.lift r l lr
      obtain ⟨s₁, h₁, x, hx⟩ := (f i).dense s
      obtain ⟨s₂, h₂, y, hy⟩ := (f j).dense s₁
      have hx := (f i).mono h₂ hx
      have sr := h₂.trans (h₁.trans hs)
      have under : ρ s₂ ≤ l := (ρ.mono (h₂.trans h₁)).trans e
      have low : η s₂ ≤ ζ l := (fac s₂).le.trans (ζ.mono under)
      obtain rfl := hg i s₂ sr _ _ hx ((g i).mono (low.trans lp) a)
      obtain rfl := hg j s₂ sr _ _ hy ((g j).mono (low.trans lp') b)
      rcases le_total i j with h|h
      · exact ⟨ρ s₂, under, (j, p'), ⟨(ζ.mono under).trans lp', b⟩,
          dec i j h s₂ (sr.trans hr) _ _ hx hy, T.refl _ _⟩
      exact ⟨ρ s₂, under, (i, p), ⟨(ζ.mono under).trans lp, a⟩, T.refl _ _,
        dec j i h s₂ (sr.trans hr) _ _ hy hx⟩) (Classical.arbitrary V) False.elim
  -- The lower bound w is as required, since every value of f i is decided by some p ∈ P₁, densely
  -- often.
  refine ⟨r, hr, w, fun t ht i y hy ↦ T.dense fun l hl ↦ ?_⟩
  obtain ⟨s, hs, e⟩ := ρ.lift t l hl
  obtain ⟨p, hp, x, hx⟩ := (g i).dense (η s)
  obtain ⟨s', hs', e'⟩ := η.lift s p hp
  have st := hs'.trans hs
  have ex := hg i s' (st.trans ht) _ _ ((f i).mono st hy) ((g i).mono e' hx)
  subst ex
  refine ⟨ρ s', (ρ.mono hs').trans e, ?_⟩
  have := hw (ρ s') (ρ.mono (st.trans ht)) (i, p) ⟨(fac s').ge.trans e', by rwa [hv (i, p) hx]⟩
  rwa [hv (i, p) hx] at this

end Posets

/-! ### Iterations with full support

Let K be a linear order. For every k in K we have a partial ordering F_k and an F_k-name for a
partial ordering of a set V_k. A condition w of W and a function q on K give a condition of F_k,
which depends only on w and on the values q(i) for i < k. Then the functions q are partially ordered
by a W-name: w forces that q extends q' if, for every k, the condition of F_k given by w and q
forces that q(k) extends q'(k). If K is well-ordered, then such functions can be constructed by
recursion, and in this way properties of the steps pass to the iteration.
-/

section
variable {κ : Cardinal.{u}} {W P : Type u} [Preorder W] [Preorder P]

/-- A full support iteration over W along the linear order K. The k-th step is given by a name R k
over a partial ordering F k, for a partial ordering of the set V k. -/
structure FullSupportIteration (W : Type u) [Preorder W] (K : Type u) [LinearOrder K]
    (V : K → Type u) where
  F : K → Type u
  [ord : ∀ k, Preorder (F k)]
  R : ∀ k, PosetName (F k) (V k)
  /-- The condition of F k which is given by a condition of W and by conditions of all steps. -/
  see : ∀ k, W → (∀ i, V i) → F k
  /-- It depends only on the conditions of the steps before k. -/
  loc : ∀ k w q q', (∀ i < k, q i = q' i) → see k w q = see k w q'
  /-- It becomes stronger if the condition of W and the conditions of the steps before k are
  extended. -/
  mono : ∀ {k w w' q q'}, w ≤ w' → (∀ i < k, (R i).le (see i w q) (q i) (q' i)) →
    see k w q ≤ see k w' q'
  /-- Every extension e of such a condition lies above another one, which is given by an extension
  of w and by extensions of the conditions of all steps. -/
  lift : ∀ {k w q e}, e ≤ see k w q → ∃ w' ≤ w, ∃ q' : ∀ i, V i,
    (∀ i, (R i).le (see i w' q') (q' i) (q i)) ∧ see k w' q' ≤ e

attribute [instance] FullSupportIteration.ord

namespace FullSupportIteration
variable {K : Type u} [LinearOrder K] [WellFoundedLT K] {V : K → Type u}
    (T : FullSupportIteration W K V)

/-- The iteration as a W-name for a partial ordering. The condition w forces that q extends q' if,
for every k, the condition of F k given by w and q forces that q k extends q' k. -/
def toName : PosetName W (∀ k, V k) where
  le w q q' := ∀ k, (T.R k).le (T.see k w q) (q k) (q' k)
  refl w q k := (T.R k).refl _ _
  trans h g k := (T.R k).trans (h k) ((T.R k).mono (T.mono le_rfl fun i _ ↦ h i) (g k))
  mono l h k := (T.R k).mono (T.mono l fun i _ ↦ (T.R i).refl _ _) (h k)
  dense := by
    intro w q q' h k
    refine (T.R k).dense fun e he ↦ ?_
    obtain ⟨w', hw, p, hp, l⟩ := T.lift he
    obtain ⟨t, ht, g⟩ := h w' hw
    refine ⟨T.see k t p, (T.mono ht fun i _ ↦ (T.R i).refl _ _).trans l,
      (T.R k).mono (T.mono le_rfl fun i _ ↦ ?_) (g k)⟩
    exact (T.R i).mono (T.mono ht fun i _ ↦ (T.R i).refl _ _) (hp i)

variable {T}

omit [LinearOrder K] [WellFoundedLT K] in
/-- Let r be a well-founded relation on K, and let all V k be nonempty. Then conditions for the
steps can be chosen by recursion along r. Suppose that `ok k q u` depends only on the values q i for
i before k, and that whenever these values are correct there is a correct u for the step k. Then
there is a function q all of whose values are correct. -/
theorem exists_choice {r : K → K → Prop} (wf : WellFounded r) (ok : ∀ k, (∀ i, V i) → V k → Prop)
    (nil : ∀ k, V k) (loc : ∀ k q q' u, (∀ i, r i k → q i = q' i) → ok k q u → ok k q' u)
    (step : ∀ k q, (∀ i, r i k → ok i q (q i)) → ∃ u, ok k q u) :
    ∃ q : ∀ k, V k, ∀ k, ok k q (q k) := by
  -- We define q by recursion. At the step k we extend the values which are already defined by
  -- arbitrary ones, and we take a correct value, if there is one.
  let ext (k : K) (p : ∀ i, r i k → V i) : ∀ i, V i := fun i ↦ if h : r i k then p i h else nil i
  let q : ∀ k, V k := wf.fix fun k p ↦ if h : ∃ u, ok k (ext k p) u then h.choose else nil k
  have eq (k : K) : q k = if h : ∃ u, ok k (ext k fun i _ ↦ q i) u then h.choose else nil k :=
    wf.fix_eq _ _
  have same (k : K) : ∀ i, r i k → ext k (fun i _ ↦ q i) i = q i := fun i h ↦ dite_eq_left h
  -- By induction on k, all values are correct.
  refine ⟨q, fun k ↦ wf.induction (C := fun k ↦ ok k q (q k)) k fun k ih ↦ ?_⟩
  obtain ⟨u, hu⟩ := step k q ih
  have e : ∃ u, ok k (ext k fun i _ ↦ q i) u := ⟨u, loc k _ _ _ (fun i h ↦ (same k i h).symm) hu⟩
  rw [eq, dite_eq_left e]
  exact loc k _ _ _ (same k) e.choose_spec

variable {π : Posets.Projection W P} {π' : ∀ k, Posets.Projection (T.F k) P}
    (fac : ∀ k w q, π' k (T.see k w q) = π w)
include fac

/-- Let K be well-ordered, and let all V k be nonempty. If every step has lower bounds, for fewer
than κ requests over P, then so does the iteration. We suppose that the projections of the F k to P
agree with the one of W. -/
theorem hasLowerBounds (nil : ∀ k, V k)
    (h : ∀ k, HasLowerBounds κ (π' k) (T.R k)) : HasLowerBounds κ π T.toName := by
  intro S f₀ f₁ l I few f A m act z low
  -- We construct the lower bound by recursion. At the step k we need a value which is below all
  -- requested values f i k, and which extends z k at f₁, if S is true.
  let ok (k : K) (q : ∀ i, V i) (u : V k) :=
    (∀ g ≤ f₀, ∀ i, A i (π g) → (T.R k).le (T.see k g q) u (f i k)) ∧
    (S → (T.R k).le (T.see k f₁ q) u (z k))
  obtain ⟨y, hy⟩ := exists_choice wellFounded_lt ok nil (fun k q q' u e a ↦ by
      refine ⟨fun g hg i x ↦ ?_, fun s ↦ ?_⟩
      · rw [← T.loc k g q q' e]
        exact a.1 g hg i x
      rw [← T.loc k f₁ q q' e]
      exact a.2 s) (by
      -- We apply the hypothesis for the k-th step at the conditions which are given by f₀ and f₁,
      -- together with the earlier values y.
      intro k y ih
      obtain ⟨u, a, b⟩ := h k S (T.see k f₀ y) (T.see k f₁ y)
          (T.mono l fun i _ ↦ (T.R i).refl _ _) I few (fun i ↦ f i k) A m (by
          intro e he i j x x'
          obtain ⟨g, hg, q, hq, le⟩ := T.lift he
          have tr (i) (x : A i (π' k e)) : A i (π g) :=
            by rw [← fac k g q]; exact m i ((π' k).mono le) x
          -- The requests are directed at a condition e of the k-th partial ordering, since they are
          -- directed for the iteration. The values before k of the common lower bound f n are above
          -- y, by the induction hypothesis.
          obtain ⟨g₁, h₁, n, c, s, t⟩ := act g hg i j (tr i x) (tr j x')
          have under : T.see k g₁ q ≤ T.see k g₁ (f n) := T.mono le_rfl fun i hi ↦
            (T.R i).trans ((T.R i).mono (T.mono h₁ fun j _ ↦ (T.R j).refl _ _) (hq i)) ((T.R i).mono
            (T.mono le_rfl fun j _ ↦ (T.R j).mono (T.mono h₁ fun j _ ↦ (T.R j).refl _ _) (hq j))
            ((ih i hi).1 g₁ (h₁.trans hg) n c))
          exact ⟨T.see k g₁ q, (T.mono h₁ fun i _ ↦ (T.R i).refl _ _).trans le, n, by rwa [fac],
            (T.R k).mono under (s k), (T.R k).mono under (t k)⟩) (z k) (by
          refine fun s e he i x ↦ ⟨fun _ ↦ (T.R k).dense fun e' he' ↦ ?_, False.elim⟩
          obtain ⟨g, hg, q, hq, le⟩ := T.lift (he'.trans he)
          have x' : A i (π g) := by rw [← fac k g q]; exact m i ((π' k).mono (le.trans he')) x
          have under : T.see k g q ≤ T.see k g z := T.mono le_rfl fun i hi ↦
            (T.R i).trans (hq i) ((T.R i).mono (T.mono hg fun j _ ↦ hq j) ((ih i hi).2 s))
          exact ⟨_, le, (T.R k).mono under ((low s g hg i x').1 not_false k)⟩)
      exact ⟨u, fun g hg i x ↦ a _ (T.mono hg fun i _ ↦ (T.R i).refl _ _) i (by rwa [fac]), b⟩)
  exact ⟨y, fun g hg i x k ↦ (hy k).1 g hg i x, fun s k ↦ (hy k).2 s⟩

end FullSupportIteration

end

/-! ### Uniform comparison

Let T be an iteration with full support over P along a well-ordered set X. The k-th step is defined
over a partial ordering F_k, and we are given an initial part F'_k of F_k. A condition is a pair z =
(w,q), where w belongs to P and q assigns to every k in X an element of a set V_k. In the *actual*
ordering a condition z extends z' if its values extend those of z' at the conditions of F_k which
are given by z. In the *uniform* ordering the values are compared at all conditions of F_k with the
same coordinate in F'_k. So we have an iteration in which the k-th step is defined over F'_k.

We assume throughout that names can be corrected: if x' extends x at a condition of F_k, then some
x'' extends x' at this condition, and it extends x at all conditions. It follows that the identity
is a projection from the iteration with uniform comparison to the original one.
-/

namespace FullSupportIteration
variable {P X : Type u} [Preorder P] [LinearOrder X] [WellFoundedLT X] {V F' : X → Type u}
    [∀ k, Preorder (F' k)] {T : FullSupportIteration P X V}

/-- In order to see that z extends z' it suffices to compare the values at z' instead of z. -/
theorem le_of_forall_le {z z' : T.toName.TwoStep} (l : z.1 ≤ z'.1)
    (h : ∀ k, (T.R k).le (T.see k z'.1 z'.2) (z.2 k) (z'.2 k)) : z ≤ z' := by
  have see (k) : T.see k z.1 z.2 ≤ T.see k z'.1 z'.2 := by
    induction k using WellFoundedLT.induction with
    | ind k ih => exact T.mono l fun i hi ↦ (T.R i).mono (ih i hi) (h i)
  exact ⟨l, fun k ↦ (T.R k).mono (see k) (h k)⟩

/-- Let z' extend z, let O be a set of steps, and suppose that names can be corrected at every step
outside of O. Then z' has an extension v with the same coordinate in P and the same values in O,
such that at every step outside of O the value of v is forced by all conditions to extend the value
of z. -/
theorem exists_correction {O : Set X} (rf : ∀ k ∉ O, (T.R k).CanCorrectNames)
    {z' z : T.toName.TwoStep} (l : z' ≤ z) : ∃ v ≤ z', v.1 = z'.1 ∧ (∀ k ∈ O, v.2 k = z'.2 k) ∧
      ∀ k ∉ O, ∀ c, (T.R k).le c (v.2 k) (z.2 k) := by
  choose v a b using fun k h ↦ rf k h _ (z'.2 k) (z.2 k) (l.2 k)
  let q : T.toName.TwoStep := (z'.1, fun k ↦ if h : k ∈ O then z'.2 k else v k h)
  have q₁ {k} (h : k ∈ O) : q.2 k = z'.2 k := dite_eq_left h
  have q₂ {k} (h : k ∉ O) : q.2 k = v k h := dite_eq_right h
  refine ⟨q, le_of_forall_le le_rfl fun k ↦ ?_, rfl, fun k h ↦ q₁ h, fun k h c ↦ ?_⟩
  · by_cases h : k ∈ O
    · rw [q₁ h]
      exact (T.R k).refl _ _
    rw [q₂ h]
    exact a k h
  rw [q₂ h]
  exact b k h c

variable (T) (e : ∀ k, InitialPart (F' k) (T.F k)) (rf : ∀ k, (T.R k).CanCorrectNames)

/-- For every step k let an initial part of the partial ordering over which it is defined be given.
We compare the values at k uniformly, for all conditions with the same coordinate in this initial
part. -/
def uniform : FullSupportIteration P X V where
  F := F'
  R k := (T.R k).initial (e k)
  see k w q := (e k).take (T.see k w q)
  loc k w q q' h := congrArg _ (T.loc k w q q' h)
  mono l h := (e _).take.mono (T.mono l fun i hi ↦ (T.R i).mono ((e i).above _) (h i hi))
  lift := by
    intro k w q d l
    obtain ⟨z, hz, le⟩ := (e k).take.lift _ _ l
    obtain ⟨w', hw, y, h, k'⟩ := T.lift hz
    obtain ⟨⟨u, v⟩, a, eq, _, b⟩ :=
      exists_correction (fun k _ ↦ rf k) (z' := (w', y)) (z := (w', q)) ⟨le_rfl, h⟩
    obtain rfl : u = w' := eq
    exact ⟨u, hw, v, fun i ↦ b i (notMem_empty i) _,
      ((e k).take.mono ((T.mono le_rfl fun i _ ↦ a.2 i).trans k')).trans le⟩

/-- The iteration is a projection of the one in which values are compared uniformly. -/
def fromUniform : Projection (T.uniform e rf).toName.TwoStep T.toName.TwoStep where
  toFun z := z
  mono _ _ h := ⟨h.1, fun k ↦ (T.R k).mono ((e k).above _) (h.2 k)⟩
  lift _ _ l := by
    obtain ⟨v, a, eq, _, b⟩ := exists_correction (O := ∅) (fun k _ ↦ rf k) l
    exact ⟨v, ⟨eq ▸ l.1, fun k ↦ b k (notMem_empty k) _⟩, a⟩

variable {T} in
/-- Its image is dense, since both iterations have the same conditions. -/
theorem fromUniform_onto : (T.fromUniform e rf).HasDenseImage := fun z ↦ ⟨z, le_rfl⟩

end FullSupportIteration

end TreeProperty
