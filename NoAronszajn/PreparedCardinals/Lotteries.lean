module

public import NoAronszajn.Forcing.OperationsOnNames

/-!
# Lotteries

We want to prepare a cardinal ξ for all partial orderings which might come later, as long as they
are sufficiently closed. So at a stage below ξ we have to force with a partial ordering which
anticipates the later forcing. Laver's method is to guess it by a function. Hamkins has observed
that no guess is needed: we may leave the choice to the generic filter. Given a set of partial
orderings we take their disjoint union, so that a condition consists of the choice of one partial
ordering and of a condition of it. This is the *lottery* of these partial orderings, and it is what
we use at every stage of the preparation in PreparedCardinals/PreparationOfACardinal.

Two things are different here from the usual situation. The partial orderings are given by names
over the forcing E which has been performed before, and also the choice may depend on the generic
filter for E. And we want to have the conditions in a fixed set of the ground model, which does not
depend on E.

**The idea.** Let R_y be a name for a partial ordering of a fixed set B, for every y ∈ Y. A
condition is a pair (n,b), where n is an E-name for an element of Y, and where b assigns to every y
∈ Y an element b(y) of B. We think of n as the choice, and only the value b(y) for the y which is
chosen has a meaning. So (n,b) extends (n',b') if it is forced that the choices are the same, and
that b(y) extends b'(y) in the sense of R_y if y is the choice. If all R_y are forced to be
<κ-directed closed, then so is the lottery. For the requested members of a directed set have made
the same choice y, and for every y we find a lower bound for the values b(y) in R_y.

Which partial orderings do we offer? If κ and B are given, then we take all names for partial
orderings of B which are forced to be <κ-directed closed. How many conditions are there? If E has at
most 2^κ elements, then their number is bounded by a cardinal which depends only on κ and on the
size of B, and which is less than every inaccessible cardinal above these two. Hence we may code the
conditions by the ordinals below this cardinal, and one further code is reserved for a largest
condition, at which no choice has been made. We call the result the *full* lottery. Every name R for
a partial ordering with at most |B| conditions which is forced to be <κ-directed closed is an
*option* of this lottery: below suitable conditions the full lottery is the same as R.

## Main definitions

* `Iterations.named`: the conditions of a partial ordering are given other names, for example codes.
* `Iterations.lottery`: the lottery of a family of partial orderings.
* `Iterations.Options`, `Iterations.fullLottery`: all names for <κ-directed closed partial orderings
  of B, and their lottery with conditions which are given by codes.
* `Iterations.IsOption`: a name R for a partial ordering is an option of a lottery.

## Main results

* `Iterations.named_directedClosed`: directed closure does not depend on the names of the
  conditions.
* `Iterations.lottery_directedClosed`, `Iterations.fullLottery_directedClosed`: lotteries are forced
  to be directed closed.
* `Iterations.lotteryCodes_lt`: a bound for the number of conditions.
* `Iterations.exists_isOption`: every sufficiently small and sufficiently closed partial ordering is
  an option of the full lottery.
-/

@[expose] public section

open Cardinal Set Order
open scoped Classical
universe u
noncomputable section

namespace TreeProperty.Iterations
variable {E B Y D Z : Type u} [Preorder E] {κ s : Cardinal.{u}}

/-! ### Other names for the conditions

A name for a partial ordering of Z may be regarded as a name for a partial ordering of another set
D, if a function f from D onto Z is given. Then several elements of D may stand for the same
condition, and they are equivalent. We use this in order to have the same set of conditions over
different partial orderings E. Directed closure is not affected.
-/

/-- The name R for a partial ordering of Z, where the conditions are given other names by a function
f from D to Z. -/
def named (R : PosetName E Z) (f : D → Z) : PosetName E D where
  le e x y := R.le e (f x) (f y)
  refl _ _ := R.refl _ _
  trans := R.trans
  mono := R.mono
  dense := R.dense

/-- If every condition is given at least one name, then directed closure is not affected. -/
theorem named_directedClosed {R : PosetName E Z} (h : R.IsDirectedClosed κ) {f : D → Z}
    (on : Function.Surjective f) : (named R f).IsDirectedClosed κ := by
  intro I small g A per act
  obtain ⟨w, hw⟩ := h I small (fun i ↦ f (g i)) A per act
  obtain ⟨d, rfl⟩ := on w
  exact ⟨d, hw⟩

/-! ### Codes

The conditions will often be given by ordinals. We need a bound for the number of names in order to
see that there are enough of them.
-/

/-- A nonempty set with at most c elements can be coded by the ordinals less than c. -/
theorem exists_code [Nonempty Z] {c : Cardinal.{u}} (h : #Z ≤ c) :
    ∃ f : Idx c → Z, Function.Surjective f := by
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp (h.trans_eq (mk_ord_toType c).symm)
  exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩

/-- Suppose that there is one further code for a largest condition. If c is smaller than the
inaccessible cardinal χ, then there are fewer than χ codes. -/
theorem card_codes_lt {c χ : Cardinal.{u}} (big : χ.IsInaccessible) (h : c < χ) :
    #(Option (Idx c)) < χ := by
  rw [mk_option, mk_ord_toType]
  exact add_lt_of_lt big.aleph0_lt.le h (one_lt_aleph0.trans big.aleph0_lt)

/-- There are at most 2^(|E| · |Y|) many E-names for elements of Y. -/
theorem card_elementName_le : #(ElementName E Y) ≤ 2 ^ (#E * #Y) := by
  have e : #(Set (E × Y)) = 2 ^ (#E * #Y) := by rw [mk_set, mk_prod, lift_id, lift_id]
  rw [← e]
  refine mk_le_of_injective (f := fun n : ElementName E Y ↦ {q : E × Y | n.read q.1 q.2})
    fun m n h ↦ ?_
  obtain ⟨l, _, _, _⟩ := m
  obtain ⟨l', _, _, _⟩ := n
  obtain rfl : l = l' := funext fun e ↦ funext fun x ↦ propext (Set.ext_iff.mp h (e, x))
  rfl

/-- There are at most 2^(|E| · |B| · |B|) many E-names for partial orderings of B. -/
theorem card_posetName_le : #(PosetName E B) ≤ 2 ^ (#E * (#B * #B)) := by
  have e : #(Set (E × B × B)) = 2 ^ (#E * (#B * #B)) := by simp only [mk_set, mk_prod, lift_id]
  rw [← e]
  refine mk_le_of_injective (f := fun S : PosetName E B ↦ {q : E × B × B | S.le q.1 q.2.1 q.2.2})
    fun S S' h ↦ ?_
  obtain ⟨l, _, _, _, _⟩ := S
  obtain ⟨l', _, _, _, _⟩ := S'
  obtain rfl : l = l' := funext fun e ↦ funext fun x ↦ funext fun y ↦
    propext (Set.ext_iff.mp h (e, x, y))
  rfl

/-! ### The lottery of a family of partial orderings

Now let R_y be a name for a partial ordering of B, for every y ∈ Y. We define the lottery of these
partial orderings, and we show that it is as closed as they are.
-/

/-- The lottery of the names R y for partial orderings of B. A condition (n,b) consists of a name n
for an element y of Y, the choice, and of a condition b(y) of R y for every y. It extends (n',b') if
it is forced that the choices are the same, and that b(y) extends b'(y) for the y which has been
chosen. -/
def lottery (R : Y → PosetName E B) : PosetName E (ElementName E Y × (Y → B)) where
  le p u v := (PosetName.equality E Y).onNames.le p u.1 v.1 ∧
    ∀ q ≤ p, ∀ y, v.1.read q y → (R y).le q (u.2 y) (v.2 y)
  refl _ _ := ⟨PosetName.refl _ _ _, fun _ _ _ _ ↦ (R _).refl _ _⟩
  trans {p u v w} h k := ⟨PosetName.trans _ h.1 k.1, fun q l y e ↦ (R y).dense fun r hr ↦ by
    obtain ⟨t, ht, x, c⟩ := v.1.dense r
    have lt := (ht.trans hr).trans l
    obtain rfl : x = y := k.1 t lt x y c (w.1.mono (ht.trans hr) e)
    exact ⟨t, ht, (R x).trans (h.2 t lt x c) (k.2 t lt x (w.1.mono (ht.trans hr) e))⟩⟩
  mono l h := ⟨PosetName.mono _ l h.1, fun q hq ↦ h.2 q (hq.trans l)⟩
  dense {p u v} h := ⟨PosetName.dense _ fun r hr ↦ let ⟨t, ht, k⟩ := h r hr; ⟨t, ht, k.1⟩,
    fun q l y e ↦ (R y).dense fun r hr ↦ by
      obtain ⟨t, ht, k⟩ := h r (hr.trans l)
      exact ⟨t, ht, k.2 t le_rfl y (v.1.mono (ht.trans hr) e)⟩⟩

/-- If all R y are forced to be <κ-directed closed, then so is the lottery. -/
theorem lottery_directedClosed [Nonempty Y] {R : Y → PosetName E B}
    (h : ∀ y, (R y).IsDirectedClosed κ) : (lottery R).IsDirectedClosed κ := by
  intro I small u A per act
  -- The choices which are requested are forced to be the same.
  obtain ⟨m, hm⟩ := PosetName.equality_directedClosed E Y κ I small (fun i ↦ (u i).1) A per
    fun p i j hi hj ↦ let ⟨q, l, k, hk, a, b⟩ := act p i j hi hj; ⟨q, l, k, hk, a.1, b.1⟩
  -- For every y we take a lower bound of the conditions in R y, as far as they are requested and y
  -- is the choice.
  choose w hw using fun y ↦ h y I small (fun i ↦ (u i).2 y) (fun i p ↦ A i p ∧ (u i).1.read p y)
    (fun i _ _ l a ↦ ⟨per i l a.1, (u i).1.mono l a.2⟩) fun p i j ⟨hi, a⟩ ⟨hj, b⟩ ↦ by
      obtain ⟨q, l, k, hk, c, d⟩ := act p i j hi hj
      obtain ⟨r, hr, x, e⟩ := (u k).1.dense q
      have a := (u i).1.mono (hr.trans l) a
      obtain rfl : x = y := c.1 r hr x y e a
      exact ⟨r, hr.trans l, k, ⟨per k hr hk, e⟩, c.2 r hr x a,
        d.2 r hr x ((u j).1.mono (hr.trans l) b)⟩
  exact ⟨(m, w), fun i p a ↦ ⟨hm i p a, fun q l y e ↦ hw y i q ⟨per i l a, e⟩⟩⟩

/-! ### The full lottery

We take the lottery of all names for partial orderings of B which are forced to be <κ-directed
closed. If E has at most 2^κ elements, then there are at most `lotteryCodes κ s` conditions, where s
is the number of elements of B. At the end we show that every sufficiently small partial ordering
which is forced to be <κ-directed closed is an option.
-/

/-- The options of the lottery over E: all names for partial orderings of B which are forced to be
<κ-directed closed. -/
abbrev Options (E B : Type u) [Preorder E] (κ : Cardinal.{u}) :=
  {R : PosetName E B // R.IsDirectedClosed κ}

/-- There is at least one option: the partial ordering of B in which any two elements are
equivalent. -/
instance [Nonempty B] : Nonempty (Options E B κ) :=
  ⟨⟨.allEquivalent E B, PosetName.allEquivalent_directedClosed κ⟩⟩

/-- Every element of Y gives us a name for an element. -/
instance [Nonempty Y] : Nonempty (ElementName E Y) := ⟨.const _ (Classical.arbitrary _)⟩

/-- A bound for the number of options over a partial ordering with at most 2^κ elements, if they are
partial orderings of a set with s elements. -/
def optionCount (κ s : Cardinal.{u}) : Cardinal.{u} := 2 ^ ((2 : Cardinal.{u}) ^ κ * (s * s))

/-- A bound for the number of conditions of the lottery of these options. -/
def lotteryCodes (κ s : Cardinal.{u}) : Cardinal.{u} :=
  2 ^ ((2 : Cardinal.{u}) ^ κ * optionCount κ s) * s ^ optionCount κ s

/-- If c is inaccessible and κ, s < c, then this number is smaller than c as well. -/
theorem lotteryCodes_lt {c : Cardinal.{u}} (big : c.IsInaccessible) (hκ : κ < c) (hs : s < c) :
    lotteryCodes κ s < c := by
  have m {x y : Cardinal.{u}} := mul_lt_of_lt (a := x) (b := y) big.aleph0_lt.le
  have p {x : Cardinal.{u}} (h : x < c) : 2 ^ x < c := big.isStrongLimit.isStrongPrelimit h
  have n : optionCount κ s < c := p (m (p hκ) (m hs hs))
  exact m (p (m (p hκ) n)) ((power_le_power_right (cantor s).le).trans_lt
    (by rw [← power_mul]; exact p (m hs n)))

section
variable [Nonempty B] (few : #E ≤ 2 ^ κ)

include few in
/-- The conditions of the lottery of all options can be coded by ordinals. -/
theorem exists_lotteryCode : ∃ f : Idx (lotteryCodes κ #B) →
    ElementName E (Options E B κ) × (Options E B κ → B), Function.Surjective f := by
  have few' : #(Options E B κ) ≤ 2 ^ (2 ^ κ * (#B * #B)) := ((mk_subtype_le _).trans
    card_posetName_le).trans (power_le_power_left two_ne_zero (mul_le_mul_left few _))
  refine exists_code ?_
  rw [mk_prod, lift_id, lift_id]
  refine mul_le_mul' (card_elementName_le.trans (power_le_power_left two_ne_zero
    (mul_le_mul' few few'))) ?_
  rw [← power_def]
  exact power_le_power_left (mk_ne_zero B) few'

variable (B) in
/-- The lottery of all options, where the conditions are given by codes, with a largest condition.
Here E has at most 2^κ elements. -/
def fullLottery : PosetName E (Option (Idx (lotteryCodes κ #B))) :=
  withGreatest (named (lottery Subtype.val) (exists_lotteryCode (B := B) few).choose)

/-- This lottery is forced to be <κ-directed closed. -/
theorem fullLottery_directedClosed : (fullLottery B few).IsDirectedClosed κ :=
  withGreatest_directedClosed (named_directedClosed (lottery_directedClosed Subtype.property)
    (exists_lotteryCode few).choose_spec)

end

/-- Say that R is an option of the lottery S, by way of a function c which assigns conditions of S
to the conditions of R, if and only if the following holds: the conditions c x are compared as in R,
and everything which extends some c y is forced to be equivalent to some c x. (So a generic filter
for S which contains some c y is given by a generic filter for R.) -/
structure IsOption (S : PosetName E D) (R : PosetName E Y) (c : Y → D) : Prop where
  le_iff : ∀ {p x y}, S.le p (c x) (c y) ↔ R.le p x y
  below : ∀ {p s y}, S.le p s (c y) → ∃ x, S.ForcesEquiv p s (c x)

/-- Every name R for a partial ordering which is forced to be <κ-directed closed is an option, if it
has at most as many conditions as B. -/
theorem exists_isOption [Nonempty B] (few : #E ≤ 2 ^ κ) {R : PosetName E Y}
    (closed : R.IsDirectedClosed κ) (lb : #Y ≤ #B) : ∃ c, IsOption (fullLottery B few) R c := by
  rcases isEmpty_or_nonempty Y with _ | _
  · exact ⟨isEmptyElim, ⟨fun {_ x} ↦ isEmptyElim x, fun {_ _ y} ↦ isEmptyElim y⟩⟩
  -- We code the conditions of R by elements of B. Then we have an option y₀, and x is represented
  -- by the pair of the choice y₀ and a code for x.
  obtain ⟨f, on⟩ : ∃ f : B → Y, Function.Surjective f := by
    obtain ⟨g⟩ := (Cardinal.le_def _ _).mp lb
    exact ⟨Function.invFun g, Function.invFun_surjective g.injective⟩
  choose g hg using on
  let y₀ : Options E B κ := ⟨named R f, named_directedClosed closed fun y ↦ ⟨g y, hg y⟩⟩
  choose code hcode using fun y ↦ (exists_lotteryCode (B := B) few).choose_spec
    (ElementName.const E y₀, fun _ ↦ g y)
  refine ⟨fun y ↦ some (code y), ⟨fun {p x y} ↦ ?_, fun {p s y} h ↦ ?_⟩⟩
  · change (lottery Subtype.val).le p _ _ ↔ _
    rw [hcode, hcode]
    refine ⟨fun h ↦ ?_, fun h ↦ ⟨PosetName.refl _ _ _, fun q l z e ↦ ?_⟩⟩
    · have h : R.le p (f (g x)) (f (g y)) := h.2 p le_rfl y₀ rfl
      rwa [hg, hg] at h
    obtain rfl : z = y₀ := e
    change R.le q (f (g x)) (f (g y))
    rw [hg, hg]
    exact R.mono l h
  rcases s with _ | i
  · exact h.elim
  -- If a condition (n,b) extends (y₀,g(y)), then it is equivalent to the pair which represents the
  -- condition of R with the code b(y₀).
  have h : (lottery Subtype.val).le p _ (ElementName.const E y₀, fun _ ↦ g y) :=
    hcode y ▸ (show (lottery Subtype.val).le p _ _ from h)
  refine ⟨f (((exists_lotteryCode few).choose i).2 y₀), ?_⟩
  change (lottery Subtype.val).le p _ _ ∧ (lottery Subtype.val).le p _ _
  rw [hcode]
  refine ⟨⟨h.1, fun q _ z e ↦ ?_⟩, fun q l a b ha hb ↦ (h.1 q l b a hb ha).symm, fun q l z e ↦ ?_⟩
  · obtain rfl : z = y₀ := e
    change R.le q (f _) (f (g (f _)))
    rw [hg]
    exact R.refl _ _
  obtain rfl : z = y₀ := h.1 q l z y₀ e rfl
  change R.le q (f (g (f _))) (f _)
  rw [hg]
  exact R.refl _ _

end TreeProperty.Iterations
