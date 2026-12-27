module

public import Mathlib.Order.Filter.Germ.Basic
public import NoAronszajn.Forcing.FullSupportIterations
public import NoAronszajn.MitchellForcing.LiftingEmbeddings

/-!
# Cohen forcing, and how an embedding lifts to it

The usual forcing for adding Cohen subsets of a regular cardinal β consists of all partial functions
of size less than β from a set I to {0,1}. In a Mitchell-type forcing M(β,τ,ξ) over a partial
ordering P it is not computed in the ground model but in an extension V^L, where P projects to L. So
the values of the conditions are L-names for 0 or 1, and p forces that x extends y if x is defined
wherever y is, and if p forces that the values are equal there. We call this forcing the *Cohen
part*. In this chapter we show how an elementary embedding lifts to the extension by P and the Cohen
part, and we collect the simple facts about closure, chain conditions and initial parts.

**The idea.** Let j be an elementary embedding with critical point d > β, which is given by a
measure on a set Z. For simplicity let the values be elements of a set N with fewer than d elements.
Then j applied to the partial ordering of all partial functions from I to N gives the partial
ordering of all partial functions from j(I) to N. The set j(I) contains the elements j(i) for i ∈ I,
and besides them it contains new elements. So the image is a product, whose first factor is the
partial ordering itself. Therefore j lifts after we have forced with the second factor, that is,
with the partial functions of size less than β which are defined on the new elements of j(I).

We have to say all this in the ground model. An element of j(I) is the germ of a function g from Z
to I, and it is new if g is not constant almost everywhere. Let q be a condition at the new
coordinates. We say that a condition r *answers* q at the point z if r has the value q(g) at the
coordinate g(z), for every g in the domain of q. For almost every z this is possible: the
coordinates g(z) are different from each other, and they do not belong to the domain of a given
condition k. This is where we use that the domains are small. On the other hand, let f(z) be an
extension of k which answers q, for almost every z. For every g in j(I) the value of f(z) at g(z) is
the same for almost every z. This gives us an extension of k and an extension of q, and together
they imply everything which is said by f(z), for almost every z. So the lifting is generic
(`NewCohenConditions.exists_pair_below`).

In the general case the values are compared by a name for a symmetric relation over a partial
ordering P with fewer than d elements, and the argument is the same.

## Main definitions

* `PartialFunctions.Fn`: the partial ordering Fn(I,X,<ρ) of all partial functions from I to X of
  size less than ρ.
* `NewCohenConditions.NewCoordinate`, `NewCohenConditions.NewCondition`: the new elements of j(I),
  and the conditions there.
* `NewCohenConditions.Answers`: a condition has the values which are required at the point z.
* `CohenByNames.BitName`, `CohenByNames.cohenPoset`: names for 0 or 1, and the Cohen part.
* `CohenByNames.Below`: the conditions of P and the Cohen part whose coordinates lie below a.

## Main results

* `NewCohenConditions.joint`, `CohenByNames.joint`: the embedding lifts to the extension by P and
  the Cohen part, after we have forced at the new coordinates.
* `PartialFunctions.fn_knaster`, `CohenByNames.thin`: the partial ordering Fn(I,X,<ρ) is Knaster,
  and so is the iteration of P and the Cohen part.
* `CohenByNames.cohenPoset_directedClosed`, `CohenByNames.hasLowerBounds_cohenPoset`: the Cohen part
  is forced to be <β-directed closed, if L = P, and in general it has lower bounds for requests over
  a factor.
* `CohenByNames.CardinalsFit.part`: the coordinates below a give an initial part.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open TauCeti.Forcing.LtPartialFunction

/-! ### The new coordinates

Let U be a measure on Z for the cardinal d, and let j be the embedding which it gives. The elements
of j(I) are the germs of functions from Z to I. We choose a function for each of them. An element of
j(I) is new if it is not of the form j(i), that is, if it is not the germ of a constant function. We
begin with a simple fact on partial functions: a condition can be extended by prescribed values, if
there are few of them and if there is no conflict.
-/

namespace PartialFunctions

/-- The partial ordering Fn(I,X,<ρ) of all partial functions from I to X of size less than ρ,
ordered by reverse inclusion. -/
abbrev Fn (ρ : Cardinal.{u}) (I X : Type u) := SmallSupport ρ fun _ : I ↦ X

end PartialFunctions

namespace NewCohenConditions
open Iterations Posets PartialFunctions
variable {d κ : Cardinal.{u}} {Z I N P : Type u} {U : Measure d Z}

/-- Let R prescribe values at fewer than κ coordinates, consistent with each other and with the
condition k. Then some extension of k has all prescribed values. -/
theorem assign (inf : ℵ₀ ≤ κ) (k : PartialFunctions.Fn κ I N) (s : Set I) (few : #s < κ)
    (R : I → N → Prop) (small : ∀ x b, R x b → x ∈ s) (one : ∀ x b c, R x b → R x c → b = c)
    (ok : ∀ x b c, k.lookup x = some b → R x c → b = c) :
    ∃ r ≤ k, ∀ x b, R x b → r.lookup x = some b := by
  let Q (x : I) := if h : ∃ b, R x b then some (Classical.choose h) else none
  have yes {x b} (e : Q x = some b) : R x b := by
    unfold Q at e
    split at e
    · rename_i h
      exact Option.some.inj e ▸ Classical.choose_spec h
    contradiction
  have card : #{x | (Q x).isSome} < κ := by
    refine (mk_le_mk_of_subset ?_).trans_lt few
    intro x hx
    obtain ⟨b, h⟩ := Option.isSome_iff_exists.mp hx
    exact small _ _ (yes h)
  -- The prescribed values form a condition p, which is compatible with k.
  let p : PartialFunctions.Fn κ I N := ⟨Q, card⟩
  have hp (i b) (h : R i b) : p.lookup i = some b := by
    change Q i = _
    have e : ∃ z, R i z := ⟨b, h⟩
    unfold Q
    rw [dite_eq_left e, one i _ _ (Classical.choose_spec e) h]
  obtain ⟨r, hr, k'⟩ := (exists_le_le_iff_agree (p := k) (q := p) inf).mpr
    (agree_iff.mpr (fun i b c h g ↦ ok i b c h (yes g)))
  exact ⟨r, hr, fun x b e ↦ LtPartialFunction.le_def.mp k' (hp x b e)⟩

/-- The value at z of an element of j(I), for a fixed choice of representatives. -/
def rep (g : (U : Filter Z).Germ I) : Z → I := Quotient.out g

/-- The chosen function represents the given germ. -/
theorem coe_rep (g : (U : Filter Z).Germ I) : (rep g : (U : Filter Z).Germ I) = g :=
  Quotient.out_eq g

/-- For a given function on Z, the chosen representative agrees with it almost everywhere. -/
theorem rep_coe (f : Z → I) : ∀ᶠ z in U, rep (U := U) (f : (U : Filter Z).Germ I) z = f z :=
  Filter.Germ.coe_eq.mp (coe_rep _)

/-- Different elements of j(I) have different values at almost every z. -/
theorem rep_ne {g g' : (U : Filter Z).Germ I} (ne : g ≠ g') : ∀ᶠ z in U, rep g z ≠ rep g' z :=
  Ultrafilter.eventually_not.mpr fun h ↦
    ne ((coe_rep g).symm.trans ((Filter.Germ.coe_eq.mpr h).trans (coe_rep g')))

/-- The new elements of j(I). -/
abbrev NewCoordinate (U : Measure d Z) (I : Type u) :=
  {g : (U : Filter Z).Germ I // ∀ i : I, g ≠ (i : (U : Filter Z).Germ I)}

/-- The conditions at the new coordinates: partial functions with fewer than κ entries from the new
elements of j(I) to N. -/
abbrev NewCondition (κ : Cardinal.{u}) (U : Measure d Z) (I N : Type u) :=
  Fn κ (NewCoordinate U I) N

/-- For almost every z the coordinates in the domain of q have different values, and these values do
not belong to the domain of x. -/
theorem apart (inf : ℵ₀ ≤ κ) (lt : κ < d) (x : Fn κ I N) (q : NewCondition κ U I N) :
    ∀ᶠ z in U, (∀ g ∈ q.dom, rep g.val z ∉ x.dom) ∧
      ∀ g ∈ q.dom, ∀ g' ∈ q.dom, rep g.val z = rep g'.val z → g = g' := by
  have few {A B : Type u} (a : #A < κ) (b : #B < κ) : #(A × B) < d :=
    (prod_small inf a b).trans lt
  filter_upwards [U.complete (few q.mk_dom_lt x.mk_dom_lt) (A := fun e z ↦
      rep e.1.val.val z ≠ e.2.val) fun e ↦ Ultrafilter.eventually_not.mpr fun h ↦
        e.1.val.property e.2.val ((coe_rep _).symm.trans (Filter.Germ.coe_eq.mpr h)),
    U.complete (few q.mk_dom_lt q.mk_dom_lt) (A := fun e z ↦ rep e.1.val.val z = rep e.2.val.val z →
      e.1.val = e.2.val) fun e ↦ by
        by_cases h : e.1.val = e.2.val
        · exact .of_forall fun _ _ ↦ h
        exact (rep_ne fun k ↦ h (Subtype.ext k)).mono fun _ n k ↦ (n k).elim] with z a b
  exact ⟨fun g hg m ↦ a (⟨g, hg⟩, ⟨_, m⟩) rfl, fun g hg g' hg' h ↦ b (⟨g, hg⟩, ⟨g', hg'⟩) h⟩

/-! ### The measure lifts to Cohen forcing

Let N be a set with fewer than d elements, and let R be a P-name for a symmetric relation on N,
where P has fewer than d elements as well. (In the applications N consists of names for 0 or 1, and
R is the relation of equality.) A condition of the Cohen part is a function with fewer than κ
entries from I to N, and two conditions are compared by R at each coordinate.

When does a condition r lie below the image of the pair of k and q, where q is a condition at the
new coordinates? We say that it does so at the point z if it extends k and if, for each g in the
domain of q, its value at the coordinate g(z) is forced to be equivalent to the value of q at g.
-/

variable [Preorder P] (R : PosetName P N) (I)

/-- The two-step iteration of P with the Cohen part whose values are compared by R. -/
abbrev TwoStepWithCohenPart (κ : Cardinal.{u}) := (PosetName.supportProd κ fun _ : I ↦ R).TwoStep

variable {R I}

/-- The condition r has the values at z which are required by q. -/
def Answers (q : NewCondition κ U I N) (z : Z) (r : TwoStepWithCohenPart I R κ) : Prop :=
  ∀ g n, q.lookup g = some n → ∃ m, r.2.lookup (rep g.val z) = some m ∧ R.le r.1 m n

/-- If r has the required values, then so has every extension of r. -/
theorem Answers.down {q : NewCondition κ U I N} {z : Z} {r s : TwoStepWithCohenPart I R κ}
    (h : Answers q z r) (l : s ≤ r) : Answers q z s := by
  intro g n e
  obtain ⟨m, a, b⟩ := h g n e
  obtain ⟨m', a', b'⟩ := l.2 _ _ a
  exact ⟨m', a', R.trans b' (R.mono l.1 b)⟩

/-- If r has the values which are required by q', and if r forces that q' extends q, then r has the
values which are required by q. -/
theorem Answers.of_forced {q q' : SmallSupport κ fun _ : NewCoordinate U I ↦ N} {z : Z}
    {r : TwoStepWithCohenPart I R κ} (h : Answers q' z r)
    (l : (PosetName.supportProd κ fun _ ↦ R).le r.1 q' q) : Answers q z r := by
  intro g n e
  obtain ⟨n', e', a⟩ := l g n e
  obtain ⟨m, b, c⟩ := h g n' e'
  exact ⟨m, b, R.trans c a⟩

/-- For almost every z some extension of k has the values which are required by q. -/
theorem exists_answers (inf : ℵ₀ ≤ κ) (lt : κ < d) (k : TwoStepWithCohenPart I R κ)
    (q : NewCondition κ U I N) : ∀ᶠ z in U, ∃ r ≤ k, Answers q z r := by
  filter_upwards [apart inf lt k.2 q] with z ⟨a, b⟩
  obtain ⟨r, l, h⟩ := assign inf k.2 ((fun g ↦ rep g.val z) '' q.dom)
    (mk_image_le.trans_lt q.mk_dom_lt) (fun i n ↦ ∃ g, q.lookup g = some n ∧ rep g.val z = i)
    (fun _ n ⟨g, e, h⟩ ↦ ⟨g, mem_dom_iff_exists.mpr ⟨n, e⟩, h⟩)
    (fun i m n ⟨g, e, h⟩ ⟨g', e', h'⟩ ↦ by
      obtain rfl := b g (mem_dom_iff_exists.mpr ⟨m, e⟩) g' (mem_dom_iff_exists.mpr ⟨n, e'⟩)
        (h.trans h'.symm)
      exact Option.some.inj (e.symm.trans e'))
    (fun i m n e ⟨g, e', h⟩ ↦ (a g (mem_dom_iff_exists.mpr ⟨n, e'⟩)
      (mem_dom_iff_exists.mpr ⟨m, h ▸ e⟩)).elim)
  exact ⟨(k.1, r), ⟨le_rfl, fun i n e ↦ ⟨n, LtPartialFunction.le_def.mp l e, R.refl _ _⟩⟩,
    fun g n e ↦ ⟨n, h _ _ ⟨g, e, rfl⟩, R.refl _ _⟩⟩

/-- Genericity. If the function f on Z represents a condition below the image of the pair of k and
q, then this pair has an extension whose image lies below f. -/
theorem exists_pair_below (sym : R.IsSymmetric) (small : #P < d)
    (few : #N < d) (inf : ℵ₀ ≤ κ) (lt : κ < d) (k : TwoStepWithCohenPart I R κ)
    (q : NewCondition κ U I N) (f : Z → TwoStepWithCohenPart I R κ)
    (ok : ∀ᶠ z in U, f z ≤ k ∧ Answers q z (f z)) :
    ∃ k' ≤ k, ∃ q' ≤ q, ∀ᶠ z in U, ∀ r ≤ k', Answers q' z r → r ≤ f z := by
  -- The condition of P is the same for almost every z, and so is the value at the coordinate g(z),
  -- for each g in j(I).
  obtain ⟨p, hp⟩ := U.const small fun z ↦ (f z).1
  choose F hF using fun g : (U : Filter Z).Germ I ↦
    U.const (option_small (inf.trans lt.le) few) fun z ↦ (f z).2.lookup (rep g z)
  -- Claim. There are fewer than κ elements g of j(I) for which a value is defined. Otherwise some
  -- f(z) would have κ many entries.
  have size : #{g | (F g).isSome} < κ := by
    by_contra! no
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp ((mk_ord_toType κ).trans_le no)
    have lk : #(Idx κ) < d := (mk_ord_toType κ).trans_lt lt
    obtain ⟨z, a, b⟩ := ((U.complete lk fun a ↦ hF (e a).val).and
      (U.complete (prod_small (inf.trans lt.le) lk lk) (A := fun (c : Idx κ × Idx κ) z ↦
        rep (e c.1).val z = rep (e c.2).val z → c.1 = c.2) fun c ↦ by
          by_cases h : c.1 = c.2
          · exact .of_forall fun _ _ ↦ h
          have ne := rep_ne fun k ↦ h (e.injective (Subtype.ext k))
          exact ne.mono fun _ n k ↦ (n k).elim)).exists
    have mem (t : Idx κ) : rep (e t).val z ∈ (f z).2.dom :=
      mem_dom.mpr ((congrArg Option.isSome (a t)).trans (e t).property)
    refine (mk_ord_toType κ).not_lt (lt_of_le_of_lt ?_ (f z).2.mk_dom_lt)
    exact mk_le_of_injective (f := fun t ↦ ⟨_, mem t⟩) fun t t' h ↦
      b (t, t') (congrArg Subtype.val h)
  -- The values at the old coordinates give the extension of k, and those at the new ones the
  -- extension of q. At the elements of the domain of q we keep the old values.
  let x : Fn κ I N := ⟨fun i ↦ F (i : (U : Filter Z).Germ I),
    (mk_le_of_injective (f := fun i : {i : I | (F (i : (U : Filter Z).Germ I)).isSome} ↦
      (⟨_, i.property⟩ : {g | (F g).isSome})) fun i i' h ↦
        Subtype.ext (Filter.Germ.const_inj.mp (congrArg Subtype.val h))).trans_lt size⟩
  let q' : NewCondition κ U I N := ⟨fun g ↦ (q.lookup g).or (F g.val), by
    refine (mk_le_mk_of_subset (t := q.dom ∪ Subtype.val ⁻¹' {g | (F g).isSome}) ?_).trans_lt
      ((mk_union_le _ _).trans_lt (add_lt_of_lt inf q.mk_dom_lt
        ((mk_preimage_of_injective _ _ Subtype.val_injective).trans_lt size)))
    intro g h
    cases e : q.lookup g with
    | some n => exact .inl (mem_dom_iff_exists.mpr ⟨n, e⟩)
    | none =>
      have h : ((q.lookup g).or (F g.val)).isSome := h
      rw [e, Option.none_or] at h
      exact .inr h⟩
  refine ⟨(p, x), ⟨?_, fun i n e ↦ ?_⟩, q', LtPartialFunction.le_def.mpr fun g n e ↦ by
    change (q.lookup g).or _ = _; rw [e]; rfl, ?_⟩
  · obtain ⟨z, a, b, _⟩ := (hp.and ok).exists
    exact a ▸ b.1
  · obtain ⟨z, ⟨a, b, _⟩, c, d⟩ := ((hp.and ok).and ((hF _).and (rep_coe fun _ ↦ i))).exists
    obtain ⟨m, hm, l⟩ := b.2 i n e
    exact ⟨m, c.symm.trans ((congrArg (f z).2.lookup d).trans hm), a ▸ l⟩
  -- Claim. For almost every z each entry of f(z) belongs to some g for which a value is defined. To
  -- see this we enumerate the domain of f(z) by a function e(z) on κ, and we consider the germs of
  -- the functions which assign to z the entries of e(z).
  have cover : ∀ᶠ z in U, ∀ i n, (f z).2.lookup i = some n → ∃ g, rep g z = i ∧ F g = some n ∧
      ∀ i' : I, g = (i' : (U : Filter Z).Germ I) → i' = i := by
    rcases isEmpty_or_nonempty I with h | ⟨⟨i₀⟩⟩
    · exact .of_forall fun _ i ↦ isEmptyElim i
    have number (z : Z) : ∃ e : Idx κ → I, (f z).2.dom ⊆ range e := by
      obtain ⟨g⟩ := (Cardinal.le_def _ _).mp ((f z).2.mk_dom_lt.le.trans (mk_ord_toType κ).ge)
      exact ⟨Function.extend g Subtype.val fun _ ↦ i₀, fun i h ↦
        ⟨g ⟨i, h⟩, g.injective.extend_apply _ _ _⟩⟩
    choose e he using number
    have lk : #(Idx κ) < d := (mk_ord_toType κ).trans_lt lt
    filter_upwards [U.complete lk fun t ↦ hF ((fun z ↦ e z t : Z → I) : (U : Filter Z).Germ I),
      U.complete lk fun t ↦ rep_coe (U := U) fun z ↦ e z t, U.complete lk (A := fun t z ↦ ∀ i' : I,
        ((fun z ↦ e z t : Z → I) : (U : Filter Z).Germ I) = i' → i' = e z t) fun t ↦ by
          by_cases h : ∃ i' : I, ((fun z ↦ e z t : Z → I) : (U : Filter Z).Germ I) = i'
          · obtain ⟨i', h⟩ := h
            filter_upwards [Filter.Germ.coe_eq.mp h] with z a j b
            exact (Filter.Germ.const_inj.mp (b.symm.trans h)).trans a.symm
          exact .of_forall fun z j b ↦ (h ⟨j, b⟩).elim] with z a b c i n hi
    obtain ⟨t, rfl⟩ := he z (mem_dom_iff_exists.mpr ⟨n, hi⟩)
    exact ⟨_, b t, (a t).symm.trans ((congrArg _ (b t)).trans hi), c t⟩
  filter_upwards [hp, ok, cover] with z a b c r l h
  refine ⟨l.1.trans_eq a.symm, fun i n e ↦ ?_⟩
  obtain ⟨g, rfl, g₁, g₂⟩ := c i n e
  by_cases new : ∀ i : I, g ≠ (i : (U : Filter Z).Germ I)
  · cases hq : q.lookup ⟨g, new⟩ with
    | none => exact h ⟨g, new⟩ n (show (q.lookup _).or _ = _ by rw [hq]; exact g₁)
    | some n' =>
      -- Here q' has the old value n', which is equivalent to n.
      obtain ⟨m, hm, l'⟩ := h ⟨g, new⟩ n' (show (q.lookup _).or _ = _ by rw [hq]; rfl)
      obtain ⟨m', hm', k'⟩ := b.2 ⟨g, new⟩ n' hq
      obtain rfl := Option.some.inj (e.symm.trans hm')
      exact ⟨m, hm, R.trans l' (sym (R.mono (l.1.trans_eq a.symm) k'))⟩
  push Not at new
  obtain ⟨i, rfl⟩ := new
  rw [← g₂ i rfl]
  exact l.2 i n g₁

/-- The measure lifts to the extension by P and the Cohen part, after forcing with the conditions at
the new coordinates. Here κ < d is infinite, P and N have fewer than d elements, and R is a name for
a symmetric relation. -/
def joint (U : Measure d Z) (sym : R.IsSymmetric) (small : #P < d)
    (few : #N < d) (inf : ℵ₀ ≤ κ) (lt : κ < d) (I : Type u) :
    LiftsWithFactor U (TwoStepWithCohenPart I R κ) (NewCondition κ U I N) where
  mark k z r := r ≤ k.1 ∧ Answers k.2 z r
  old h := h.1
  lower l h := ⟨l.trans h.1, h.2.down l⟩
  possible k := exists_answers inf lt k.1 k.2
  mono l := .of_forall fun z r h ↦
    ⟨h.1.trans l.1, fun g n e ↦ h.2 g n (LtPartialFunction.le_def.mp l.2 e)⟩
  split k f h := by
    obtain ⟨p, hp, q, hq, e⟩ := exists_pair_below sym small few inf lt k.1 k.2 f h
    exact ⟨(p, q), ⟨hp, hq⟩, e.mono fun _ a r m ↦ a r m.1 m.2⟩

/-- The same for the partial ordering Fn(I,N,<κ) of the ground model. -/
def jointFn (U : Measure d Z) (few : #N < d) (inf : ℵ₀ ≤ κ) (lt : κ < d) (I : Type u) :
    LiftsWithFactor U (Fn κ I N) (NewCondition κ U I N) :=
  let e : TwoStepWithCohenPart I (PosetName.equality PUnit.{u+1} N) κ ≃o Fn κ I N := {
    toFun r := r.2
    invFun x := (⟨⟩, x)
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := ⟨fun h ↦ ⟨le_rfl, PosetName.supportProd_ext h _⟩, fun h ↦ le_def.mpr
      fun i n e ↦ let ⟨_, a, b⟩ := h.2 i n e; b ▸ a⟩ }
  (joint U (fun _ _ _ ↦ Eq.symm) (mk_punit.trans_lt (one_lt_aleph0.trans_le (inf.trans lt.le))) few
    inf lt I).congr (e.symm.prodCongr (OrderIso.refl _)) e fun _ ↦ rfl

/-- In this case r lies below the image of x and q at z if r extends x and has the value q(g) at the
coordinate g(z), for every g in the domain of q. -/
theorem jointFn_mark {few : #N < d} {inf : ℵ₀ ≤ κ} {lt : κ < d} {x r : Fn κ I N}
    {q : NewCondition κ U I N} {z : Z} : (jointFn U few inf lt I).mark (x, q) z r ↔
      r ≤ x ∧ ∀ g n, q.lookup g = some n → r.lookup (rep g.val z) = some n :=
  ⟨fun h ↦ ⟨le_def.mpr fun i n e ↦ let ⟨_, a, b⟩ := h.1.2 i n e; b ▸ a,
    fun g n e ↦ let ⟨_, a, b⟩ := h.2 g n e; b ▸ a⟩,
    fun h ↦ ⟨⟨le_rfl, PosetName.supportProd_ext h.1 _⟩, fun g n e ↦ ⟨n, h.2 g n e, rfl⟩⟩⟩

end NewCohenConditions

/-- Let ρ < δ be infinite, and let X have fewer than δ elements. Then Fn(I,X,<ρ) is δ-Knaster. (For
an inaccessible δ it follows that it has the δ-c.c.) -/
theorem PartialFunctions.fn_knaster {ρ δ : Cardinal.{u}} {X : Type u} (inf : ℵ₀ ≤ ρ) (lo : ρ < δ)
    (s : #X < δ) (I : Type u) : Posets.IsKnasterAt δ (Fn ρ I X) := .sparse inf lo fun _ ↦ s

/-! ### Cohen forcing with names as values

From now on the values are names over L for 0 or 1. Conditions of P compare them: two names are
equivalent at p if p forces that they are equal. We define the Cohen part and the two-step
iteration. We prove that the Cohen part is forced to be <β-directed closed if L = P, that in general
it has lower bounds for requests over a factor of L, and that the iteration is a-Knaster if P is
a-Knaster and a is large enough.
-/

namespace CohenByNames
open Posets Iterations Pigeonhole PartialFunctions
variable {β ξ a d : Cardinal.{u}} {P L I Z : Type u} [Preorder P] [Preorder L]

/-- A P-name for 0 or 1. -/
abbrev BitName (P : Type u) [Preorder P] := ElementName P Bit.{u}

/-- The P-name for the relation of equality on these names: c forces m ≤ n if it forces that m and n
have the same value. -/
def bitPoset (P : Type u) [Preorder P] : PosetName P (BitName P) :=
  (PosetName.equality P Bit.{u}).onNames

/-- This relation is symmetric. -/
theorem bitPoset_isSymmetric : (bitPoset P).IsSymmetric := PosetName.equality_isSymmetric P Bit.{u}

/-- The relation of equality on the names over L for 0 or 1, as a P-name, where P projects to L. -/
abbrev bitPosetOn (π : Projection P L) : PosetName P (BitName L) := (bitPoset L).pull π

/-- For every κ, this name for a partial ordering is forced to be <κ-directed closed. -/
theorem bitPoset_directedClosed (κ : Cardinal.{u}) : (bitPoset P).IsDirectedClosed κ :=
  PosetName.equality_directedClosed P Bit.{u} κ

/-- A condition of the Cohen part: a function with fewer than β entries from I to the names over L
for 0 or 1. -/
abbrev CohenCondition (β : Cardinal.{u}) (L I : Type u) [Preorder L] := Fn β I (BitName L)

/-- The Cohen part, that is, Add(β, I) in the sense of V^L, as a P-name for a partial ordering. The
values of its conditions are names over L. -/
def cohenPoset (β : Cardinal.{u}) (π : Projection P L) (I : Type u) :
    PosetName P (CohenCondition β L I) :=
  PosetName.supportProd β fun _ ↦ bitPosetOn π

/-- Let β be regular. If the values are names over P itself, then the Cohen part is forced to be
<β-directed closed. -/
theorem cohenPoset_directedClosed (reg : β.IsRegular) :
    (cohenPoset β (Projection.refl P) I).IsDirectedClosed β :=
  PosetName.supportProd_directedClosed reg fun _ ↦ bitPoset_directedClosed (P := P) β

/-- In general this is not true if the values are names over some L to which P projects. But if β is
regular, then the Cohen part has lower bounds, for fewer than β requests over a factor Q of L. -/
theorem hasLowerBounds_cohenPoset {Q : Type u} [Preorder Q] (reg : β.IsRegular)
    (π : Projection P L) (h : Projection P Q) (g : Projection L Q) (fac : ∀ p, h p = g (π p))
    (I : Type u) : HasLowerBounds β h (cohenPoset β π I) :=
  (hasLowerBoundsInFilter_supportProd reg le_rfl fun _ ↦
    (hasLowerBoundsInFilter_of_all bitPoset_directedClosed β g).pull π fac).weak

/-- The two-step iteration of P with its Cohen part. -/
abbrev CohenTwoStep (β : Cardinal.{u}) (π : Projection P L) (I : Type u) :=
  (cohenPoset β π I).TwoStep

variable {π : Projection P L}

/-- If ξ is a strong limit cardinal and L has fewer than ξ elements, then there are fewer than ξ
names over L for 0 or 1. -/
theorem letters (inf : ξ.IsStrongLimit) (small : #L < ξ) : #(BitName L) < ξ :=
  PosetName.card_elementName_lt inf small ((mk_lt_aleph0 _).trans_le inf.aleph0_le)

/-- The pair (p, x) extends (q, y) if p extends q and x extends y as a function. -/
theorem literal {p q : P} {x y : CohenCondition β L I} (l : p ≤ q) (h : x ≤ y) :
    (show CohenTwoStep β π I from (p, x)) ≤ (q, y) := ⟨l, PosetName.supportProd_ext h _⟩

/-- Let β < a be infinite. If P is a-Knaster and the set of all names over L for 0 or 1 has size
less than a, then the two-step iteration is a-Knaster. -/
theorem thin (inf : ℵ₀ ≤ β) (lt : β < a) (small : IsKnasterAt a P) (few : #(BitName L) < a) :
    IsKnasterAt a (CohenTwoStep β π I) :=
  (small.prod (fn_knaster inf lt few I) (inf.trans lt.le)).pull id
    fun _ _ ⟨r, x, y⟩ ↦ ⟨r, literal x.1 x.2, literal y.1 y.2⟩

/-- A condition at the new coordinates, whose values are names over L for 0 or 1. -/
abbrev Ask (β : Cardinal.{u}) (L : Type u) [Preorder L] (U : Measure d Z) (I : Type u) :=
  NewCohenConditions.NewCondition β U I (BitName L)

variable (I) in
/-- The measure lifts to the extension by P and the Cohen part, after forcing with the conditions at
the new coordinates. Here β < d is infinite, P has fewer than d elements, and there are fewer than d
names over L for 0 or 1. -/
def joint (U : Measure d Z) (small : #P < d) (few : #(BitName L) < d) (inf : ℵ₀ ≤ β) (lt : β < d) :
    LiftsWithFactor U (CohenTwoStep β π I) (Ask β L U I) :=
  NewCohenConditions.joint U (bitPoset_isSymmetric.pull π) small few inf lt I

/-! ### Initial parts

Let ξ be inaccessible, and let I be the set of all ordinals below ξ. For every a < ξ the conditions
whose coordinates lie below a form an initial part of the iteration. If P and L have fewer than ξ
elements, then this initial part has fewer than ξ elements.
-/

/-- The assumptions on the cardinals: β is regular, ξ is inaccessible, β < ξ, and P and L have size
less than ξ. -/
structure CardinalsFit (_π : Projection P L) (β ξ : Cardinal.{u}) : Prop where
  reg : β.IsRegular
  high : ξ.IsInaccessible
  lt : β < ξ
  small : #P < ξ
  base : #L < ξ

/-- The conditions of the iteration whose coordinates lie below a. -/
abbrev Below (β : Cardinal.{u}) (π : Projection P L) (a : Idx ξ) :=
  {r : CohenTwoStep β π (Idx ξ) // r.2.dom ⊆ Iio a}

/-- The projection of such a condition to its coordinate in P. -/
def Below.fst (a : Idx ξ) : Projection (Below β π a) P where
  toFun x := x.val.1
  mono _ _ l := l.1
  lift x p l := ⟨⟨(p, x.val.2), x.property⟩, ⟨l, (cohenPoset β π (Idx ξ)).refl _ _⟩, le_rfl⟩

namespace CardinalsFit
variable (f : CardinalsFit π β ξ)

include f

/-- There are fewer than ξ names over L for 0 or 1. -/
theorem letters : #(BitName L) < ξ := CohenByNames.letters f.high.isStrongLimit f.base

/-- The conditions whose coordinates lie below a form an initial part of the iteration. -/
def part (a : Idx ξ) : InitialPart (Below β π a) (CohenTwoStep β π (Idx ξ)) where
  take := {
    toFun r := ⟨(r.1, restrictSupport (Iio a) r.2), restrictSupport_dom _ _⟩
    mono _ _ l := ⟨l.1, PosetName.restrict_mono _ l.2⟩
    lift := by
      rintro r ⟨q, h⟩ l
      refine ⟨(q.1, combine f.reg.aleph0_le (Iio a) q.2 r.2), ⟨l.1, fun i n e ↦ ?_⟩,
        le_rfl, fun i n e ↦ ?_⟩
      · by_cases m : i ∈ Iio a
        · obtain ⟨n', e', k⟩ := l.2 i n (lookup_restrict.mpr ⟨m, e⟩)
          exact ⟨n', (ite_eq_left m).trans e', k⟩
        exact ⟨n, (ite_eq_right m).trans e, (bitPosetOn π).refl _ _⟩
      have m := h (mem_dom_iff_exists.mpr ⟨n, e⟩)
      exact ⟨n, lookup_restrict.mpr ⟨m, (ite_eq_left m).trans e⟩, (bitPosetOn π).refl _ _⟩ }
  put := Subtype.val
  mono _ _ l := l
  read r := Subtype.ext (Prod.ext rfl (restrictSupport_eq_self r.property))
  above r := ⟨le_rfl, fun i n e ↦ ⟨n, (lookup_restrict.mp e).2, (bitPosetOn π).refl _ _⟩⟩

/-- Every initial part has size less than ξ. -/
theorem card_below_lt (a : Idx ξ) : #(Below β π a) < ξ := by
  let g (r : Below β π a) : P × (Iio a → Option (BitName L)) := (r.val.1, fun i ↦ r.val.2.lookup i)
  have inj : Function.Injective g := by
    rintro ⟨⟨p, x⟩, h⟩ ⟨⟨q, y⟩, k⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    refine Subtype.ext (Prod.ext rfl (LtPartialFunction.ext fun i ↦ ?_))
    by_cases m : i ∈ Iio a
    · exact congrFun e ⟨i, m⟩
    exact (lookup_eq_none_iff.mpr fun d ↦ m (h d)).trans
      (lookup_eq_none_iff.mpr fun d ↦ m (k d)).symm
  refine (mk_le_of_injective inj).trans_lt (prod_small f.high.aleph0_lt.le f.small
    (mk_pi_lt f.high (mk_predecessors_lt ξ a) fun _ ↦ option_small f.high.aleph0_lt.le f.letters))

end CardinalsFit

end CohenByNames

end TreeProperty
