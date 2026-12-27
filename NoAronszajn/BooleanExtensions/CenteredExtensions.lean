module

public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import NoAronszajn.BooleanModels.NoNewSubsets

/-!
# Centered extensions

Suppose that a first forcing has done its work, and that in V^B some regular cardinal d has the tree
property. We want to force further. How do we know that the second forcing does not destroy what the
first one has achieved? If the second forcing is small compared with d, this is no problem. But the
extensions which occur in this proof are not small. We are given a complete homomorphism from B to a
further algebra C, both algebras are large, and we have to compare V^C with V^B. What helps us is
that the quotient C/B can be small in another sense: it is the union of a few filters.

Recall that a partial ordering is called μ-centered if it is the union of μ many sets, each of which
generates a filter. We need a relative version of this notion, and we need it for names.

**The idea.** Let K be a complete homomorphism from B to C. We say that C is *centered over B* by
the filters F_t, where t ranges over a set T, if it is forced by B that the quotient C/B is the
union of the filters F_t. A name for such a filter is given by the Boolean values of the statements
"x belongs to F_t", for x in C. These values are elements of B, and so the t-th filter is a function
from C to B, which we write h t. That F_t is forced to be a filter means that h t respects meets of
two elements and sends 0 to 0. That it is a filter on the quotient means that the value at K b ⊓ x
is the meet of b with the value at x. And that the filters cover the quotient means that for every
nonzero x some value h t x is not zero. We take these properties as the definition. We allow that
some of the filters are empty, and we do not ask that they are ultrafilters; so h t need not respect
joins, not even finite ones. The homomorphism K may have a kernel.

The gain is that the number of filters takes over the role of the size of the forcing. Let C be
centered over B by fewer than d filters, and let f be a C-name for a function from a set X of size
less than d to d. In V^B we cannot say what f is. But we can ask, for every x in X and every t,
whether there is an ordinal α for which the statement f(x) = α belongs to F_t. There is at most one,
since F_t is a filter. So in V^B we have a partial function from X × T to d. It contains all
possible values of f, and it is bounded if d is regular in V^B. This simple argument is the pattern
for much of what follows. A statement about V^C is replaced by a family of statements about V^B, one
for each filter, and we say that they hold *in the opinion of* the filter.

The most important example is this one. Let elements r_t of C be dense in the quotient C/B. Then C
is centered over B by the filters which they generate, and these filters are complete for sequences
of any length. It is in this way that centered extensions arise from the conditions of the terminal
forcing.

In the second half of the chapter we look at C as a partial ordering over V^B. Usually B is given as
the completion of a partial ordering W. A condition for C over W is an element x of C, together with
the index t of a filter and with a condition w of W which forces that x belongs to F_t. Two
conditions with the same filter are compatible if their projections to W are compatible, and C is
the completion of this partial ordering. This is the form in which centered extensions will be used
for the tree property, in the next two chapters. There we also have to consider a partial ordering E
which projects to W, and we say when a condition of E forces that x belongs to F_t.

## Main definitions

* `Centering`: C is centered over B by a family of filters.
* `Centering.IsComplete`: these filters are κ-complete.
* `Centering.ofValues`: the join of all elements of C whose values at the filters are bounded by
  given ones.
* `Centering.InFilter`: a condition of E forces that x belongs to the filter with the index t.
* `Posets.CenteredByIndex`: a partial ordering which is centered over another one, where every
  condition has an index.
* `Centering.Condition`, `Centering.conditionMap`: the conditions for C over W, and the map which
  shows that C is their completion.

## Main results

* `Centering.preservesRegular`: an extension which is centered over B by fewer than d filters
  preserves the regularity of d, if B does so.
* `Centering.ofDenseSubset`: if a family of elements is dense in the quotient C/B, then C is
  centered over B by the filters which they generate.
* `Centering.card`, `Centering.card_lt`: the size of C in terms of the size of B and the number of
  filters.
-/

@[expose] public section

open Cardinal Set TauCeti.Forcing
universe u v
noncomputable section

namespace TreeProperty

/-! ### The definition

We write down the definition from the introduction. The index of a filter is called t, and h t x is
the Boolean value of the statement that x belongs to the t-th filter; in the Lean text it is called
`filterValue t x`.
-/

/-- Say that the algebra C is centered over B by the filters F_t, where t ranges over T, if and only
if there is a complete homomorphism K from B to C such that B forces the quotient C/B to be the
union of the filters F_t. The filters are given by their Boolean values: `filterValue t x` is the
value in B of the statement "x belongs to F_t". Note that some of the filters may be empty, and that
they need not be ultrafilters. So `filterValue t` need not respect joins, not even finite ones. -/
structure Centering (B C T : Type u) [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] where
  /-- The homomorphism from B to C. It need not be injective. -/
  hom : CompleteLatticeHom B C
  /-- The Boolean value of the statement that x belongs to the t-th filter. -/
  filterValue : T → C → B
  zero : ∀ t, filterValue t ⊥ = ⊥
  inf : ∀ t x y, filterValue t (x ⊓ y) = filterValue t x ⊓ filterValue t y
  /-- Each filter is a filter on the quotient C/B: if x is cut down to b, then so is the value. -/
  cut : ∀ t b x, filterValue t (hom b ⊓ x) = b ⊓ filterValue t x
  /-- Every nonzero element of C belongs to one of the filters, with a nonzero value. -/
  cover : ∀ x, x ≠ ⊥ → ∃ t, filterValue t x ≠ ⊥

/-! ### Complete filters

We say that the filters are κ-complete if they respect meets of fewer than κ elements; more exactly,
this is required for sequences in the ground model. Every filter is ℵ₀-complete. The empty meet has
to be excluded, since a filter may be empty.
-/

namespace Centering
variable {B C T : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] {κ d : Cardinal.{u}}
    (F : Centering B C T)

/-- Say that the filters are κ-complete if and only if each of them respects non-empty meets of
fewer than κ elements. Only sequences in the ground model are considered. -/
def IsComplete (κ : Cardinal.{u}) :=
  ∀ (X : Type u) [Nonempty X], #X < κ → ∀ (t : T) (f : X → C), F.filterValue t (⨅ i, f i) = ⨅ i,
    F.filterValue t (f i)

/-- All filters are closed under finite non-empty meets. -/
theorem short_aleph0 : F.IsComplete ℵ₀ := by
  intro X _ n t f
  have _ := mk_lt_aleph0_iff.mp n
  let _ := Fintype.ofFinite X
  let h : InfHom C B := ⟨F.filterValue t, F.inf t⟩
  rw [← Finset.inf'_univ_eq_ciInf, ← Finset.inf'_univ_eq_ciInf]
  exact map_finset_inf' h Finset.univ_nonempty f

variable {F}

/-- If the filters are κ-complete, then they are d-complete for every d ≤ κ. -/
theorem IsComplete.mono (s : F.IsComplete κ) (l : d ≤ κ) : F.IsComplete d :=
  fun _ _ n ↦ s _ (n.trans_le l)

end Centering

/-! ### The ordering of C and the projection to B

To show that x ≤ y it suffices to show this in the opinion of each filter: if every filter which
contains x contains y as well, then the part of x outside of y belongs to no filter, and hence it is
zero. Recall from BooleanModels/NoNewSubsets that the projection of x to B is the least element b
of B with x ≤ K b, and that it is the value of the statement that x is not zero in the quotient C/B.
Since the quotient is the union of the filters, the projection of x is the join of the values of "x
belongs to F_t". It respects arbitrary joins, although a single filter may contain a join without
containing any of its members.
-/

namespace Centering
open StageMaps
variable {B C T : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (F : Centering B C T) {x y : C}

/-- If a filter contains x, then it contains every y ≥ x. -/
theorem mono (t : T) : Monotone (F.filterValue t) := by
  intro x y l
  apply inf_eq_left.mp
  rw [← F.inf, inf_eq_left.mpr l]

/-- If every filter which contains x also contains y, then x ≤ y. -/
theorem le_of_filterValue_le (a : ∀ t, F.filterValue t x ≤ F.filterValue t y) : x ≤ y := by
  suffices x ⊓ yᶜ = ⊥ from
    (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr this)).trans_eq (compl_compl y)
  by_contra n
  obtain ⟨t, h⟩ := F.cover _ n
  apply h
  rw [F.inf]
  apply le_bot_iff.mp
  refine (inf_le_inf_right _ (a t)).trans ?_
  rw [← F.inf, inf_compl_eq_bot, F.zero]

/-- If a filter contains x, then x is not zero in the quotient C/B: the value is below the
projection of x. -/
theorem filterValue_le_projection (t : T) (x : C) : F.filterValue t x ≤ projection F.hom x := by
  have a := F.cut t (projection F.hom x) x
  rw [inf_eq_right.mpr ((projection_le_iff F.hom).le_u_l x)] at a
  exact a.le.trans inf_le_left

/-- The projection of x is the join over all filters of the values of "x belongs to F_t". -/
theorem projection_eq (x : C) : projection F.hom x = ⨆ t, F.filterValue t x := by
  refine le_antisymm ((projection_le_iff F.hom _ _).mpr ((F.le_of_filterValue_le fun t ↦ ?_).trans
    (inf_le_left (b := x)))) (iSup_le fun t ↦ F.filterValue_le_projection t x)
  rw [F.cut, inf_eq_right.mpr (le_iSup (fun s ↦ F.filterValue s x) t)]

/-- The value of "some x i is not zero in the quotient" is the join, over all i and all filters, of
the values of "x i belongs to F_t". -/
theorem projection_iSup {I : Sort*} (x : I → C) :
    projection F.hom (⨆ i, x i) = ⨆ i, ⨆ t, F.filterValue t (x i) :=
  (projection_le_iff F.hom).l_iSup.trans (iSup_congr fun i ↦ F.projection_eq (x i))

end Centering

/-! ### An element is determined by the filters which contain it

Suppose that we know, for each filter, whether it contains a certain element x of C; that is, we are
given Boolean values v t. In order to recover x we take the join of all elements of C whose value at
each filter is at most v t. The filters need not respect this join, so its values may be larger than
v t. Nevertheless every x is recovered in this way from its own values. This is also true locally:
if the values of x agree with v on some b in B, then x agrees with the join below K b.
-/

namespace Centering
variable {B C T : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (F : Centering B C T) {x : C} {b : B} {v : T → B}

/-- The join of all elements of C whose value at each filter t is at most v t. The filters need not
respect this join. But by `Centering.ofValues_eq` every x is recovered in this way from its own
values. -/
def ofValues (v : T → B) := ⨆ y : {y : C // ∀ t, F.filterValue t y ≤ v t}, y.val

/-- If all values of x are below v, then x is below the join `ofValues` formed for v. -/
theorem le_ofValues (bound : ∀ t, F.filterValue t x ≤ v t) : x ≤ F.ofValues v :=
  le_iSup_of_le (⟨x, bound⟩ : {y : C // ∀ t, F.filterValue t y ≤ v t}) le_rfl

/-- If the values of x agree with v on b, then x agrees with the element formed for v below K b. -/
theorem ofValues_local (eq : ∀ t, b ⊓ F.filterValue t x = b ⊓ v t) :
    F.hom b ⊓ x = F.hom b ⊓ F.ofValues v := by
  refine le_antisymm (le_inf inf_le_left (F.le_ofValues ?_)) (le_inf inf_le_left ?_)
  · intro t
    rw [F.cut, eq t]
    exact inf_le_right
  unfold ofValues
  rw [inf_iSup_eq]
  refine iSup_le fun y ↦ F.le_of_filterValue_le fun t ↦ ?_
  rw [F.cut]
  exact (inf_le_inf_left b (y.property t)).trans ((eq t).ge.trans inf_le_right)

/-- Every element of C is recovered from its own values. -/
theorem ofValues_eq (x : C) : F.ofValues (fun t ↦ F.filterValue t x) = x :=
  le_antisymm (iSup_le fun y ↦ F.le_of_filterValue_le y.property) (F.le_ofValues fun _ ↦ le_rfl)

end Centering

/-! ### The size of a centered extension

As an element of C is determined by its values at the filters, there are at most as many elements of
C as there are functions from T to B. In particular C is small if B is small and there are few
filters.
-/

namespace Centering
variable {B C T : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (F : Centering B C T)

include F

/-- C has at most 2 ^ (|B| · |T|) elements. -/
theorem card : #C ≤ 2 ^ (#B * #T) := by
  have h : Function.Surjective F.ofValues := fun x ↦ ⟨_, F.ofValues_eq x⟩
  refine (mk_le_of_surjective h).trans ?_
  rw [mk_arrow, lift_id, lift_id, power_mul]
  exact power_le_power_right (cantor #B).le

/-- Let D be inaccessible. If B has fewer than D elements and there are fewer than D filters, then C
has fewer than D elements. -/
theorem card_lt {D : Cardinal.{u}} (d : D.IsInaccessible) (b : #B < D) (t : #T < D) : #C < D :=
  F.card.trans_lt (d.isStrongLimit.2 (mul_lt_of_lt d.aleph0_lt.le b t))

end Centering

/-! ### Preservation of regular cardinals

We come to the argument which was sketched in the introduction. A C-name for a partial function from
X to d becomes a B-name for a partial function from X × T to d, by asking each of the filters for
its opinion. If the second function is bounded, then so is the first one. Therefore an extension
which is centered over B by fewer than d filters preserves the regularity of d, if B does so.
-/

namespace Centering
variable {B C T X : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] {d : Cardinal.{u}}
    (F : Centering B C T)

/-- A matrix f over C in the opinion of the filters: a matrix over B whose rows are indexed by pairs
of an old row and a filter. -/
def filterMatrix (f : X → Idx d → C) (i : X × T) (a : Idx d) := F.filterValue i.2 (f i.1 a)

/-- If f names a partial function, then so does this matrix over B. -/
theorem single {f : X → Idx d → C} (h : IsSingleValued f) : IsSingleValued (F.filterMatrix f) := by
  intro i a b n
  unfold filterMatrix
  rw [← F.inf, h _ _ _ n, F.zero]

/-- If b forces that all values of the matrix over B are below a, then K b forces that all values of
f are below a. -/
theorem lift_bound (f : X → Idx d → C) (a : Idx d) :
    F.hom (belowValue (F.filterMatrix f) a) ≤ belowValue f a := by
  refine le_iInf fun i ↦ le_iInf fun y ↦ le_iInf fun l ↦ ?_
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  apply le_bot_iff.mp
  apply F.le_of_filterValue_le
  intro t
  rw [F.cut, F.zero]
  exact (disjoint_iff.mp (le_compl_iff_disjoint_right.mp (bound_at (F.filterMatrix f) (i, t) l))).le

include F in
/-- Let d be an infinite cardinal. If B preserves the regularity of d, and C is centered over B by
fewer than d filters, then C preserves the regularity of d. -/
theorem preservesRegular (n : ℵ₀ ≤ d) (few : #T < d) (s : PreservesRegular B d) :
    PreservesRegular C d := by
  intro I k f h
  have v := s _ (prod_small n k few) _ (F.single h)
  apply top_unique
  unfold BoundedName at v
  rw [← map_top F.hom, ← v, map_iSup]
  exact iSup_mono (F.lift_bound f)

end Centering

/-! ### What is forced about the filters

Let B be the completion of a partial ordering W. Then a condition w of W forces x to belong to the
filter F_t if the value of this statement is above w. Often we work with a larger partial ordering E
which projects to W. A condition of E forces the same statements about the filters as its projection
to W.
-/

section
open Posets
variable {B C T W E : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [Preorder W]
    [Preorder E]

/-- The condition e of E forces that x belongs to the filter with the index t. Here E projects to a
partial ordering W whose completion is B. -/
def Centering.InFilter (F : Centering B C T) (m : CompletionMap W B) (π : Projection E W) (e : E)
    (t : T) (x : C) : Prop :=
  m (π e) ≤ F.filterValue t x

namespace Centering.InFilter
variable {F : Centering B C T} {m : CompletionMap W B} {π : Projection E W} {e r : E} {t : T}
    {x y : C}

/-- What is forced by e is forced by every extension of e. -/
theorem mono (h : F.InFilter m π e t x) (l : r ≤ e) : F.InFilter m π r t x :=
  (m.monotone (π.mono l)).trans h

/-- The filter contains every element above x. -/
theorem up (h : F.InFilter m π e t x) (l : x ≤ y) : F.InFilter m π e t y := h.trans (F.mono t l)

/-- The filter contains the meet of any two of its members. -/
theorem inf (h : F.InFilter m π e t x) (k : F.InFilter m π e t y) : F.InFilter m π e t (x ⊓ y) :=
  (le_inf h k).trans_eq (F.inf t x y).symm

/-- What is forced densely below e is forced by e. -/
theorem of_dense (h : ∀ r ≤ e, ∃ s ≤ r, F.InFilter m π s t x) : F.InFilter m π e t x :=
  m.le_of_forall_le_exists_le fun w hw ↦ by
    obtain ⟨r, hr, k⟩ := π.lift e w hw
    obtain ⟨s, hs, l⟩ := h r hr
    exact ⟨π s, (π.mono hs).trans k, l⟩

end Centering.InFilter

/-- If the projection of e is below a join of elements of B, then the projection of some extension
of e is below one of them. -/
theorem Posets.Projection.exists_le_component {ι : Sort*} (m : CompletionMap W B)
    (π : Projection E W) {e : E} {f : ι → B} (h : m (π e) ≤ ⨆ i, f i) :
    ∃ r ≤ e, ∃ i, m (π r) ≤ f i := by
  obtain ⟨w, hw, i, k⟩ := TreeProperty.exists_le_component m f h
  obtain ⟨r, hr, v⟩ := π.lift e w hw
  exact ⟨r, hr, i, (m.monotone v).trans k⟩

end

/-! ### The conditions of a centered extension

When we force with C over V^B, we would like the conditions to remember a filter. So a condition
consists of w ∈ W, of x ∈ C and of a filter which contains x, as far as w is concerned. If two
conditions (w,x,t) and (w',x',t) have the same filter, and if c extends w and w', then (c,x ⊓ x',t)
is a common extension. This is the reason for the word "centered". In the ordering of the conditions
we forget the filters, so an extension may well have a different filter.
-/

namespace Posets
variable {C P : Type u} [Preorder C] [Preorder P]

/-- Say that P is centered over C by the index function `tag` if and only if two conditions with the
same index have a common extension with the same index over every condition of C which is below both
projections, and the projection of a condition can be made smaller without changing the index. -/
structure CenteredByIndex (ρ : Projection P C) (J : Type u) where
  tag : P → J
  /-- The projection of p can be extended without changing the index. -/
  shift : ∀ p c, c ≤ ρ p → ∃ q ≤ p, ρ q = c ∧ tag q = tag p
  /-- Two conditions with the same index are compatible, as far as C permits. -/
  meet : ∀ {p q}, tag p = tag q → ∀ c, c ≤ ρ p → c ≤ ρ q → ∃ r ≤ p, r ≤ q ∧ ρ r = c ∧ tag r = tag p

end Posets

namespace Centering
open Posets
variable {B C T W : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C] [Preorder W]
    (F : Centering B C T) (m : CompletionMap W B)

/-- A condition for C over W: an element x of C together with the index of a filter which contains
x, as is forced by a condition `root` of W. -/
structure Condition where
  root : W
  x : C
  tag : T
  /-- The root forces that x belongs to the filter with the index `tag`. -/
  checked : m root ≤ F.filterValue tag x

/-- Conditions are compared by their roots and by their elements of C. The filters are not compared.
-/
instance : Preorder (F.Condition m) where
  le p q := p.root ≤ q.root ∧ p.x ≤ q.x
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2.trans k.2⟩

/-- The projection of the conditions for C to W. -/
def conditionRoot : Projection (F.Condition m) W where
  toFun p := p.root
  mono _ _ l := l.1
  lift p w l := ⟨⟨w, p.x, p.tag, (m.monotone l).trans p.checked⟩, ⟨l, le_rfl⟩, le_rfl⟩

/-- The conditions for C are centered over W: the index of a condition is the index of its filter.
-/
def centeredByFilter : CenteredByIndex (F.conditionRoot m) T where
  tag p := p.tag
  shift p c l := ⟨⟨c, p.x, p.tag, (m.monotone l).trans p.checked⟩, ⟨l, le_rfl⟩, rfl, rfl⟩
  meet {p q} e c l l' := ⟨⟨c, p.x ⊓ q.x, p.tag, (le_inf ((m.monotone l).trans p.checked)
    (e ▸ (m.monotone l').trans q.checked)).trans_eq (F.inf _ _ _).symm⟩, ⟨l, inf_le_left⟩,
    ⟨l', inf_le_right⟩, rfl, rfl⟩

/-- C is the completion of the partial ordering of these conditions. The value of a condition is its
element of C, cut down to the root. -/
def conditionMap : CompletionMap (F.Condition m) C where
  toFun p := F.hom (m p.root) ⊓ p.x
  monotone' _ _ l := inf_le_inf (OrderHomClass.mono F.hom (m.monotone l.1)) l.2
  ne_bot' p h := by
    have := congrArg (F.filterValue p.tag) h
    rw [F.cut, F.zero, inf_eq_left.mpr p.checked] at this
    exact m.ne_bot _ this
  exists_le_le_of_inf_ne_bot' p q n := by
    -- Some filter contains the meet of the two values, and so the roots are compatible.
    obtain ⟨t, nt⟩ := F.cover _ n
    obtain ⟨v, hv⟩ := m.exists_le nt
    have low (r : F.Condition m) (l : F.hom (m p.root) ⊓ p.x ⊓ (F.hom (m q.root) ⊓ q.x) ≤
        F.hom (m r.root) ⊓ r.x) : m v ≤ m r.root :=
      (hv.trans (F.mono t l)).trans ((F.cut t _ _).trans_le inf_le_left)
    obtain ⟨v₁, l₁, k₁⟩ := m.inf_ne_bot_iff.mp (m.inf_ne_bot_of_le (low p inf_le_left))
    obtain ⟨v₂, l₂, k₂⟩ :=
      m.inf_ne_bot_iff.mp (m.inf_ne_bot_of_le ((m.monotone l₁).trans (low q inf_le_right)))
    exact ⟨⟨v₂, _, t, (m.monotone (l₂.trans l₁)).trans hv⟩,
      ⟨l₂.trans k₁, inf_le_left.trans inf_le_right⟩, ⟨k₂, inf_le_right.trans inf_le_right⟩⟩
  exists_le' c n := by
    obtain ⟨t, nt⟩ := F.cover c n
    obtain ⟨w, hw⟩ := m.exists_le nt
    exact ⟨⟨w, c, t, hw⟩, inf_le_right⟩

end Centering

/-! ### Dense families, and the filters which they generate

An element r of C generates a filter on the quotient C/B: x belongs to it if r is not zero in the
quotient and r ≤ x holds there. The value of the first statement is the projection of r to B, and
the value of the second one is the largest b with K b ⊓ r ≤ x. The value of "x belongs to the
filter" is the meet of the two.

Now let the elements r t of C be dense in the quotient C/B. This means that below every nonzero
element of C there is a nonzero element of the form K b ⊓ r t. Then the filters generated by the
elements r t cover the quotient, and so C is centered over B by these filters. They are complete for
sequences of any length.
-/

namespace Centering
open StageMaps
variable {B C T : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (K : CompleteLatticeHom B C) {r x : C} {b : B}

/-- The value of "x belongs to the filter generated by r": in the quotient r is not zero, and r ≤ x.
-/
def generatedFilter (r x : C) : B := projection K r ⊓ leValue K r x

/-- The condition b forces that x belongs to this filter if and only if b is below the projection of
r and K b ⊓ r ≤ x. -/
theorem le_generatedFilter : b ≤ generatedFilter K r x ↔ b ≤ projection K r ∧ K b ⊓ r ≤ x :=
  le_inf_iff.trans (and_congr_right fun _ ↦ full_iff)

/-- This is a filter on the quotient C/B. -/
theorem generatedFilter_cut (r x : C) (c : B) :
    generatedFilter K r (K c ⊓ x) = c ⊓ generatedFilter K r x := by
  refine eq_of_forall_le_iff fun b ↦ ?_
  rw [le_inf_iff, le_generatedFilter, le_generatedFilter, le_inf_iff, and_left_comm]
  refine and_congr_left fun l ↦ ?_
  rw [← projection_le_iff K _ _, projection_cut, inf_eq_left.mpr l.1]

variable (r : T → C) (dense : StageMaps.IsDenseOver K r)

/-- If the elements r t are dense in the quotient C/B, then C is centered over B by the filters
which they generate. -/
def ofDenseSubset : Centering B C T where
  hom := K
  filterValue t := generatedFilter K (r t)
  zero t := by simpa using generatedFilter_cut K (r t) ⊥ ⊥
  inf t x y := by
    unfold generatedFilter
    rw [(gc_map_inf_leValue K (r t)).u_inf, inf_inf_distrib_left]
  cut t b x := generatedFilter_cut K (r t) x b
  cover x n := by
    obtain ⟨t, b, h, e⟩ := dense x n
    exact ⟨t, ne_bot_of_le_ne_bot ((projection_cut_ne K b (r t)).mp h) ((le_generatedFilter K).mpr
      ⟨inf_le_right, (inf_le_inf_right _ (OrderHomClass.mono K inf_le_left)).trans e⟩)⟩

/-- The filters generated by single elements are κ-complete for every κ. -/
theorem ofDenseSubset_isComplete (κ : Cardinal.{u}) : (ofDenseSubset K r dense).IsComplete κ := by
  intro X _ _ t f
  change projection K (r t) ⊓ leValue K (r t) (⨅ i, f i) = _
  rw [(gc_map_inf_leValue K (r t)).u_iInf, inf_iInf]
  rfl

end Centering

end TreeProperty
