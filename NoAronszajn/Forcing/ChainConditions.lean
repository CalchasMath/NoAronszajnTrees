module

public import Mathlib.SetTheory.Cardinal.Pigeonhole
public import TauCeti.SetTheory.Forcing.LtPartialFunction

/-!
# Chain conditions, closure, and Easton's lemma

This is the first chapter of a proof that a Vopěnka cardinal gives a model of ZFC in which
every regular cardinal above ω₁ has the tree property, so that there are no Aronszajn trees at these
cardinals. Before we turn to the subject of the chapter we say where the proof is going, and we fix
our conventions.

**The idea.** Let T be the Vopěnka cardinal. We look for a complete Boolean algebra C such that in
V^C the cardinal T is still a regular strong limit cardinal, and every regular cardinal strictly
between ω₁ and T has the tree property. Then the sets of rank less than T, as computed in V^C, give
the model: we take their names and divide by any ultrafilter on C. For a single large cardinal it is
known how to force the tree property. The method goes back to Mitchell, and we use the form which
Cummings and Foreman gave to it. For all cardinals below T one would like to iterate, but an
iteration of length T has every opportunity to collapse T. The last forcing of our proof, the
terminal forcing, is not an iteration. Its conditions are small complete Boolean algebras, each of
which has already done the work up to some cardinal, and an extension of a condition is not allowed
to disturb what has been achieved.

The parts of the proof follow each other in this order. Forcing contains what we need from the
theory of forcing: chain conditions and closure, names, iterations, and criteria for a quotient
forcing to add no new branches. ModelsOfZFC collects elementary facts about models of ZFC, and
BooleanModels leads from a complete Boolean algebra to such a model. There the reader finds a short
list of properties of an algebra which are sufficient. LargeCardinals contains Vopěnka's principle
and what we take from it, namely elementary embeddings and normal fine measures. BooleanExtensions
is about complete Boolean algebras C ⊇ B which are centered over B, and about inverse limits of such
algebras. With these tools TerminalForcing defines the terminal forcing and proves that it preserves
T, and it is here that Vopěnka's principle is used. It remains to see that there are enough
conditions. They come from one iteration of length T. MitchellForcing treats the forcing for a
single cardinal, PreparedCardinals shows what has to be done before it in order that nothing is lost
afterwards, and SingularSuccessors treats the successors of singular cardinals, by an argument which
goes back to Magidor and Shelah. The iteration is constructed in GlobalIteration, and GoodCardinals
verifies that it has the required properties. Conclusion puts everything together.

We fix some conventions. By a partial ordering we mean a preorder. We do not assume antisymmetry,
and we do not assume that a partial ordering is separative or has a largest element. A condition q
extends p if q ≤ p. No generic filter occurs in the Lean text. Nevertheless we speak of V^P, as
everybody does. A statement about V^P is always a statement about dense sets of conditions of P, or
about Boolean values in a complete Boolean algebra B in which P is dense; for the latter the library
Tau Ceti provides the notion of a `CompletionMap P B`. In the same way a statement about the
quotient forcing Q/P is a statement about a projection from Q to P. Partial orderings, index sets
and sets of the ground model are types in one fixed universe u. Cardinals are those of Mathlib, #I
is the size of I, and the set of all ordinals below a cardinal a is the type `Idx a`.

**A warning on terminology.** A partial ordering is <a-closed if descending sequences of length less
than a have lower bounds; this is `IsLtClosed a` in Tau Ceti. If we need lower bounds for directed
sets, we say that it is <a-directed closed. The a-chain condition, or a-c.c., says that every
antichain has fewer than a elements.

We come to the subject of this chapter, the preservation of regular cardinals. Suppose that a
partial ordering is a product Q × P, where Q is <a-closed and P has the a-c.c. for a regular a. Each
factor preserves the regularity of a, but for quite different reasons. Why does the product preserve
it? This is the content of Easton's lemma. Usually one forces with one factor first and then argues
in the extension. We give a direct argument in the ground model. A single condition of Q can reduce
a name to fewer than a possible values (`exists_few_values`), for otherwise we could build an
antichain of size a in P along a descending sequence in Q. It follows that the regularity of a is
preserved. This will be proved in Forcing/NamesAndQuotients, not only for products but for all
projections of products, and most partial orderings of this proof will be shown to be of this kind
at the cardinals which we want to preserve.

We also treat the successor of a singular cardinal, which will be needed in
GoodCardinals/SupremaOfHeights, and at the end we show that small partial functions have the d-c.c.
at an inaccessible d. The cardinal arithmetic in between is routine and may be skipped at a first
reading.

## Main definitions

* `ChainCondition`: the a-chain condition.
* `Idx`: the set of all ordinals below a cardinal.
* `IsSingleValued` and `BoundedName`: a name for a partial function, given by Boolean values, and
  the statement that the function is bounded.
* `CofinalityAtLeast` and `PreservesRegular`: in V^B the cofinality of κ is at least δ; a complete
  Boolean algebra preserves the regularity of d.

## Main results

* `exists_few_values`: at one condition of the closed factor a name has fewer than a possible
  values.
* `easton_lemma`: Easton's lemma.
* `preserves_regular_succ`: the successor of a singular cardinal μ is preserved if all functions
  with fewer than μ arguments into it are bounded.
* `partial_functions_cc`: at an inaccessible d, partial functions of small size with fewer than d
  possible values at each argument have the d-c.c.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
universe u v
noncomputable section

namespace TreeProperty

/-! ### The chain condition, and some tools

We begin with tools which will be used everywhere: the sizes of products and unions, a recursion
along a well-ordering in which every step knows all earlier ones, and the chain condition itself.
The reader may skip the arithmetic and come back to it when it is needed.
-/

section
variable {a : Cardinal.{u}} {P Q I J X : Type u}

/-- The product of two sets of size less than an infinite a has size less than a. -/
theorem prod_small (ha : ℵ₀ ≤ a) (hi : #I < a) (hj : #J < a) : #(I × J) < a := by
  simpa only [mk_prod, lift_id] using mul_lt_of_lt ha hi hj

/-- If I has fewer than a elements, where a is infinite, then so has I with one more element. -/
theorem option_small (ha : ℵ₀ ≤ a) (hi : #I < a) : #(Option I) < a := by
  rw [mk_option]; exact add_lt_of_lt ha hi (one_lt_aleph0.trans_le ha)

/-- The product of two sets of size at most an infinite a has size at most a. -/
theorem prod_bound (ha : ℵ₀ ≤ a) (hi : #I ≤ a) (hj : #J ≤ a) : #(I × J) ≤ a := by
  simpa only [mk_prod, lift_id] using mul_le_of_le ha hi hj

/-- A disjoint union of at most a sets of size at most a has size at most a, for an infinite a. -/
theorem sigma_bound {Y : I → Type u} (ha : ℵ₀ ≤ a) (hi : #I ≤ a) (h : ∀ i, #(Y i) ≤ a) :
    #(Σ i, Y i) ≤ a := by
  rw [mk_sigma]
  exact (sum_le_mk_mul_iSup _).trans (mul_le_of_le ha hi (ciSup_le' h))

/-- A union of at most a sets of size at most a has size at most a, for an infinite a. -/
theorem union_bound (ha : ℵ₀ ≤ a) (hi : #I ≤ a) (f : I → Set X) (hf : ∀ i, #(f i) ≤ a) :
    #(⋃ i, f i) ≤ a :=
  (mk_iUnion_le f).trans (mul_le_of_le ha hi (ciSup_le' hf))

/-- The set of the predecessors of i has the size of the ordinal i. -/
theorem mk_predecessors {a : Cardinal.{u}} (i : a.ord.ToType) :
    #(Iio i) = (i : Ordinal.{u}).card := by
  have lt {j k : a.ord.ToType} : (j : Ordinal.{u}) < k ↔ j < k :=
    Ordinal.ToType.mk.symm.lt_iff_lt
  let g (x : (i : Ordinal.{u}).ToType) : a.ord.ToType :=
    Ordinal.ToType.mk ⟨x, mem_Iio.mpr ((mem_Iio.mp x.toOrd.2).trans i.toOrd.2)⟩
  have hg (x) : (g x : Ordinal.{u}) = x := by simp [g]
  rw [← mk_toType]
  refine (mk_congr (Equiv.ofBijective (fun x ↦ (⟨g x, lt.mp ((hg x).trans_lt x.toOrd.2)⟩ : Iio i))
    ⟨fun x y e ↦ ?_, fun j ↦ ⟨Ordinal.ToType.mk ⟨j.1, lt.mpr j.2⟩, by simp [g]⟩⟩)).symm
  have e : (g x : Ordinal.{u}) = g y :=
    congrArg (fun j : Iio i ↦ ((j.1 : a.ord.ToType) : Ordinal.{u})) e
  rw [hg, hg] at e
  exact Ordinal.ToType.mk.symm.injective (Subtype.ext e)

/-- Every ordinal i < a has fewer than a predecessors. -/
theorem mk_predecessors_lt (a : Cardinal.{u}) (i : a.ord.ToType) : #(Iio i) < a :=
  (mk_predecessors i).trans_lt (lt_ord.mp i.toOrd.2)

/-- Transfinite recursion along the well-ordering I, with a choice at every step. Suppose that every
sequence f of values below i, each of which is right with respect to the earlier ones, can be
continued by a value at i which is right. Then there is such a sequence on all of I. -/
theorem exists_recursion [LinearOrder I] [WellFoundedLT I] {Y : I → Type v} [∀ i, Nonempty (Y i)]
    (P : ∀ i, (∀ j : Iio i, Y j) → Y i → Prop)
    (step : ∀ i (f : ∀ j : Iio i, Y j),
      (∀ j : Iio i, P j (fun k ↦ f ⟨k, k.2.trans j.2⟩) (f j)) → ∃ y, P i f y) :
    ∃ g : ∀ i, Y i, ∀ i, P i (fun j ↦ g j) (g i) := by
  let F (i : I) (f : ∀ j, j < i → Y j) : Y i := Classical.epsilon (P i fun j ↦ f j j.2)
  let g := wellFounded_lt.fix (C := Y) F
  refine ⟨g, fun i ↦ ?_⟩
  induction i using (wellFounded_lt (α := I)).induction with
  | h i ih =>
    have e : g i = Classical.epsilon (P i fun j ↦ g j) := WellFounded.fix_eq _ F i
    rw [e]
    exact Classical.epsilon_spec (step i _ fun j ↦ ih j j.2)

/-- The special case in which the value at i has a property H i of its own, and a relation R j i to
each earlier value at j. -/
theorem exists_recursive_sequence [LinearOrder I] [WellFoundedLT I] {Y : Type v} [Nonempty Y]
    (H : I → Y → Prop) (R : I → I → Y → Y → Prop)
    (step : ∀ (i : I) (f : Iio i → Y), (∀ j, H j.val (f j)) →
      (∀ j k, j < k → R j.val k.val (f j) (f k)) → ∃ y, H i y ∧ ∀ j, R j.val i (f j) y) :
    ∃ g : I → Y, (∀ i, H i (g i)) ∧ ∀ i j, i < j → R i j (g i) (g j) := by
  obtain ⟨g, h⟩ := exists_recursion (Y := fun _ ↦ Y) (fun i f y ↦ H i y ∧ ∀ j, R j.val i (f j) y)
    fun i f ih ↦ step i f (fun j ↦ (ih j).1) fun j k l ↦ (ih k).2 ⟨j, l⟩
  exact ⟨g, fun i ↦ (h i).1, fun i j l ↦ (h j).2 ⟨i, l⟩⟩

/-- In a <a-closed partial ordering a descending sequence of fewer than a conditions below q has a
lower bound below q. The sequence may be empty. -/
theorem exists_lower_bound_below [Preorder Q] (cl : IsLtClosed a Q) (q : Q) [LinearOrder I]
    [WellFoundedLT I] (hI : #I < a) (f : I → Q) (hf : Antitone f) (hq : ∀ i, f i ≤ q) :
    ∃ r ≤ q, ∀ i, r ≤ f i := by
  cases isEmpty_or_nonempty I with
  | inl e => exact ⟨q, le_rfl, isEmptyElim⟩
  | inr n =>
    obtain ⟨r, hr⟩ := isLtClosed_iff.mp cl I hI f hf
    exact ⟨r, (hr n.some).trans (hq _), hr⟩

/-- Say that P has the a-chain condition, or the a-c.c., if and only if every family of pairwise
incompatible conditions has fewer than a members. -/
def ChainCondition (a : Cardinal.{u}) (P : Type u) [Preorder P] : Prop :=
  ∀ (K : Type u) (f : K → P), (∀ i j, i ≠ j → ¬ ∃ p, p ≤ f i ∧ p ≤ f j) → #K < a

/-- A partial ordering with fewer than a elements has the a-c.c. -/
theorem cc_of_size [Preorder P] (h : #P < a) : ChainCondition a P := by
  intro I f sep
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact sep i j ne ⟨f i, le_rfl, eq.le⟩
  exact (mk_le_of_injective inj).trans_lt h

/-- Let P have the a-c.c. for a regular a, and let J have fewer than a elements. A family of
conditions which are labelled by elements of J, such that any two conditions with the same label are
incompatible, has fewer than a members. -/
theorem tagged_CC [Preorder P] (reg : a.IsRegular) (cc : ChainCondition a P) (small : #J < a)
    (f : I → P) (tag : I → J) (inc : ∀ i j, i ≠ j → tag i = tag j → ¬ ∃ p, p ≤ f i ∧ p ≤ f j) :
    #I < a := by
  by_contra! h
  obtain ⟨t, ht⟩ := infinite_pigeonhole_card tag a h reg.aleph0_le (by rwa [reg.cof_ord])
  apply ht.not_gt
  refine cc (tag ⁻¹' {t}) (fun i ↦ f i.val) ?_
  intro i j ne
  exact inc _ _ (fun e ↦ ne (Subtype.ext e))
    (Eq.trans (show tag i.val = t from i.property) (show tag j.val = t from j.property).symm)

/-- Let Q be <a-distributive, and let fewer than a requirements be given which are dense and kept by
extensions. Then every condition q has an extension which meets all of them. -/
theorem exists_meeting_all [Preorder Q] (dist : IsLtDistributive a Q) (size : #I < a)
    (req : I → Q → Prop) (mono : ∀ i {p q}, p ≤ q → req i q → req i p)
    (dense : ∀ i q, ∃ p ≤ q, req i p) (q : Q) : ∃ p ≤ q, ∀ i, req i p := by
  let U (i : I) := {p | req i p}
  have hd : ∀ i, IsCoinitial (U i) := by
    intro i r
    obtain ⟨p, hp, h⟩ := dense i r
    exact ⟨p, h, hp⟩
  obtain ⟨p, h, hp⟩ := isLtDistributive_iff.mp dist I size U hd (fun i _ _ h hi ↦ mono i h hi) q
  exact ⟨p, hp, mem_iInter.mp h⟩

end

/-! ### The ordinals below a cardinal

Most index sets of the proof have the form `Idx e`, the set of all ordinals below the cardinal e. If
e is regular, then fewer than e ordinals below e have an upper bound below e.
-/

section

/-- The ordinals below the cardinal e, as a well-ordered type of size e. -/
abbrev Idx (e : Cardinal.{u}) := e.ord.ToType

variable {e : Cardinal.{u}} {I : Type u}

/-- If e is infinite and i < e, then there are fewer than e ordinals j ≤ i. -/
theorem card_Iic_lt (inf : ℵ₀ ≤ e) (i : Idx e) : #(Iic i) < e := by
  rw [← insert_Iio]
  exact mk_insert_le.trans_lt
    (add_lt_of_lt inf (mk_predecessors_lt e i) (one_lt_aleph0.trans_le inf))

/-- A function from a set of size less than e into a regular cardinal e has a strict upper bound. -/
theorem exists_strict_bound (reg : e.IsRegular) (size : #I < e) (g : I → Idx e) :
    ∃ j, ∀ i, g i < j := by
  have nc : ¬IsCofinal (range g) := by
    intro co
    have lt := (Order.cof_le co).trans_lt (mk_range_le.trans_lt size)
    rw [Ordinal.cof_toType, reg.cof_ord] at lt
    exact lt_irrefl _ lt
  obtain ⟨j, hj⟩ := not_isCofinal_iff.mp nc
  exact ⟨j, fun i ↦ hj _ (mem_range_self i)⟩

/-- A well-ordered set with more than c elements has a proper initial segment with at least c
elements. -/
theorem exists_initial_segment {X : Type u} [LinearOrder X] [WellFoundedLT X] (s : Set X)
    {c : Cardinal.{u}} (lt : c < #s) : ∃ x ∈ s, c ≤ #(s ∩ Iio x : Set X) := by
  let r : s → s → Prop := (· < ·)
  have gt : c.ord < Ordinal.type r :=
    (ord_lt_ord.mpr lt).trans_le ((ord_le.mpr (Ordinal.card_type r).ge))
  obtain ⟨i, h⟩ := Ordinal.typein_surj r gt
  have k := Ordinal.card_typein (r := r) i
  rw [h, card_ord] at k
  refine ⟨i.val, i.property, k.le.trans ?_⟩
  let g (z : {y // r y i}) : (s ∩ Iio i.val : Set X) := ⟨z.val.val, z.val.property, z.property⟩
  exact mk_le_of_injective (f := g)
    (fun _ _ e ↦ Subtype.ext (Subtype.ext (congrArg (fun z : (s ∩ Iio i.val : Set X) ↦ z.val) e)))

end

/-! ### Singular and strong limit cardinals

We need some facts from cardinal arithmetic. A set of size μ is the union of an increasing sequence
of cof μ many smaller sets. If μ is a strong limit cardinal, then a set of size less than μ has
fewer than μ sequences whose length is a given cardinal below μ.
-/

section
variable {μ : Cardinal.{u}} {V : Type u}

/-- An infinite cardinal μ has a cofinal sequence whose length is the cofinality of μ. -/
theorem cofinal_list (inf : ℵ₀ ≤ μ) : ∃ f : Idx μ.ord.cof → Idx μ, ∀ i, ∃ j, i < f j := by
  obtain ⟨S, co, size⟩ := Order.exists_cof_eq (Idx μ)
  rw [Ordinal.cof_toType] at size
  obtain ⟨g⟩ := Cardinal.eq.mp ((mk_ord_toType μ.ord.cof).trans size.symm)
  have _ := Cardinal.noMaxOrder inf
  refine ⟨fun i ↦ (g i).val, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_gt i
  obtain ⟨l, hl, le⟩ := co k
  obtain ⟨j, e⟩ := g.surjective ⟨l, hl⟩
  exact ⟨j, by change i < (g j).val; rw [e]; exact hk.trans_le le⟩

/-- Let cardinals be given which are smaller than their supremum. Then the cofinality of the
supremum is at most the number of these cardinals. -/
theorem cof_iSup_le {I : Type u} {f : I → Cardinal.{u}} (h : ∀ i, f i < ⨆ i, f i) :
    (⨆ i, f i).ord.cof ≤ #I :=
  le_of_not_gt fun l ↦ (Cardinal.iSup_lt_of_lt_cof_ord l h).false

/-- Let μ be infinite. A set V of size at most μ is the union of an increasing sequence of length
cof μ of sets with fewer than μ elements. -/
theorem exists_small_pieces (inf : ℵ₀ ≤ μ) (size : #V ≤ μ) :
    ∃ S : Idx μ.ord.cof → Set V, Monotone S ∧ (∀ i, #(S i) < μ) ∧ ∀ v, ∃ i, v ∈ S i := by
  obtain ⟨g⟩ := (Cardinal.le_def V (Idx μ)).mp (size.trans_eq (mk_ord_toType μ).symm)
  obtain ⟨f, cf⟩ := cofinal_list inf
  -- We number the elements of V by ordinals below μ. Then S i consists of all elements whose number
  -- is less than f j for some j ≤ i. There are fewer than cof μ of these ordinals f j, and so they
  -- are bounded below μ.
  refine ⟨fun i ↦ {v | ∃ j ≤ i, g v < f j}, fun i k l v ⟨j, h, b⟩ ↦ ⟨j, h.trans l, b⟩, fun i ↦ ?_,
    fun v ↦ (cf (g v)).imp fun j h ↦ ⟨j, le_rfl, h⟩⟩
  have nc : ¬IsCofinal (range fun j : Iic i ↦ f j) := fun co ↦ by
    have := (Order.cof_le co).trans_lt (mk_range_le.trans_lt
      (card_Iic_lt (isRegular_cof (isSuccLimit_ord inf)).aleph0_le i))
    rw [Ordinal.cof_toType] at this
    exact this.false
  obtain ⟨b, hb⟩ := not_isCofinal_iff.mp nc
  refine (mk_subtype_le_of_subset (q := fun v ↦ g v < b) ?_).trans_lt
    ((mk_preimage_of_injective g (Iio b) g.injective).trans_lt (mk_predecessors_lt μ b))
  rintro v ⟨j, h, l⟩
  exact l.trans (hb _ ⟨⟨j, h⟩, rfl⟩)

/-- A strong limit cardinal is closed under exponentiation. -/
theorem strong_power_small (inf : ℵ₀ ≤ μ) (sl : μ.IsStrongLimit) {c d : Cardinal.{u}} (hc : c < μ)
    (hd : d < μ) : c ^ d < μ := by
  have h := sl.isStrongPrelimit (mul_lt_of_lt inf hc hd)
  rw [power_mul] at h
  exact (power_le_power_right (cantor c).le).trans_lt h

end

/-! ### Easton's lemma

Let P have the a-c.c. and let Q be <a-closed. We show that one condition of Q can settle a good
deal: at this condition a name for an element of the ground model has fewer than a possible values.
If this were false, we could build a descending sequence of length a in Q, together with pairwise
incompatible conditions in P which decide the name. These would form an antichain of size a.
Easton's lemma in its usual form is a special case.
-/

section
variable {a : Cardinal.{u}} {P Q T D : Type u} [Preorder P] [Preorder Q]

/-- Let P have the a-c.c. for a regular a, let Q be <a-closed, and let a set T of fewer than a names
be given. We read R q p t x as "(q, p) forces that the name t has the value x". Then every q₀ has an
extension q for which there is a family of fewer than a decisions: for each i in a set I, the
condition (q, w_i) forces that the name t_i has the value x_i. Here w_i and w_j are incompatible if
t_i = t_j. This family is maximal: whenever a condition (r, p) with r ≤ q decides the name t, then p
is compatible with some w_i for which t_i = t. -/
theorem exists_maximal_antichain (reg : a.IsRegular) (cc : ChainCondition a P)
    (cl : IsLtClosed a Q) (small : #T < a) (R : Q → P → T → D → Prop)
    (mono : ∀ {q r p t x}, r ≤ q → R q p t x → R r p t x) (q₀ : Q) :
    ∃ q ≤ q₀, ∃ (I : Type u) (w : I → P) (t : I → T) (x : I → D), #I < a ∧
      (∀ i, R q (w i) (t i) (x i)) ∧ (∀ i j, i ≠ j → t i = t j → ¬∃ v, v ≤ w i ∧ v ≤ w j) ∧
      ∀ r ≤ q, ∀ p s y, R r p s y → ∃ i, t i = s ∧ ∃ v, v ≤ w i ∧ v ≤ p := by
  classical
  by_contra! bad
  -- Towards a contradiction, suppose that this is false. We consider decisions (q, p, t, x) with
  -- q ≤ q₀. For a decision b and a later one c, the relation K b c says that the
  -- Q-coordinate of c extends that of b, and that the P-coordinates are incompatible if b
  -- and c are about the same name t.
  let Y := Q × P × T × D
  let H (b : Y) := b.1 ≤ q₀ ∧ R b.1 b.2.1 b.2.2.1 b.2.2.2
  let K (b c : Y) := c.1 ≤ b.1 ∧ (b.2.2.1 = c.2.2.1 → ∀ p ≤ b.2.1, ¬p ≤ c.2.1)
  obtain ⟨r₀, _, p₀, t₀, x₀, _⟩ := bad q₀ le_rfl PEmpty.{u+1} (nomatch ·) (nomatch ·) (nomatch ·)
    (by simpa using reg.pos) (nomatch ·) (nomatch ·)
  let _ : Nonempty Y := ⟨(r₀, p₀, t₀, x₀)⟩
  -- Claim. There is a sequence of a many decisions, any two of which are related by K. We
  -- construct it by recursion. At stage i let b be a lower bound of the earlier conditions in Q. By
  -- assumption the family of all earlier decisions is not maximal at b.
  obtain ⟨g, _, pair⟩ := exists_recursive_sequence (I := Idx a) (fun _ ↦ H) (fun _ _ ↦ K) (by
    intro i f hf hK
    obtain ⟨b, hb, lower⟩ := exists_lower_bound_below cl q₀ (mk_predecessors_lt a i)
      (fun j ↦ (f j).1) (antitone_iff_forall_lt.mpr fun j k l ↦ (hK j k l).1) fun j ↦ (hf j).1
    obtain ⟨r, hr, p, t, x, read, no⟩ := bad b hb (Iio i) (fun j ↦ (f j).2.1)
      (fun j ↦ (f j).2.2.1) (fun j ↦ (f j).2.2.2) (mk_predecessors_lt a i)
      (fun j ↦ mono (lower j) (hf j).2) fun j k n e v h h' ↦ (lt_or_gt_of_ne n).elim
        (fun l ↦ (hK j k l).2 e v h h') fun l ↦ (hK k j l).2 e.symm v h' h
    exact ⟨(r, p, t, x), ⟨hr.trans hb, read⟩, fun j ↦ ⟨hr.trans (lower j), no j⟩⟩)
  -- As there are fewer than a names, the P-coordinates of the sequence contradict the a-c.c.
  have bound := tagged_CC reg cc small (fun i ↦ (g i).2.1) (fun i ↦ (g i).2.2.1)
    fun i j n e ⟨v, h, h'⟩ ↦ (lt_or_gt_of_ne n).elim (fun l ↦ (pair i j l).2 e v h h')
      fun l ↦ (pair j i l).2 e.symm v h' h
  rw [mk_ord_toType] at bound
  exact bound.false

/-- In particular, at a suitable extension q of q₀ each name has fewer than a possible values. More
precisely, there is a set A of fewer than a values such that whenever a condition (r, p) with r ≤ q
decides the name t, then p is compatible with some w for which (q, w) gives t a value in A. -/
theorem exists_few_values (reg : a.IsRegular) (cc : ChainCondition a P) (cl : IsLtClosed a Q)
    (small : #T < a) (R : Q → P → T → D → Prop)
    (mono : ∀ {q r p t x}, r ≤ q → R q p t x → R r p t x) (q₀ : Q) :
    ∃ q ≤ q₀, ∃ A : Set D, #A < a ∧
      ∀ r ≤ q, ∀ p t y, R r p t y →
      ∃ z ∈ A, ∃ w, R q w t z ∧ ∃ v, v ≤ w ∧ v ≤ p := by
  obtain ⟨q, hq, I, w, t, x, few, r, -, h⟩ := exists_maximal_antichain reg cc cl small R mono q₀
  refine ⟨q, hq, range x, mk_range_le.trans_lt few, fun s hs p t y d ↦ ?_⟩
  obtain ⟨i, rfl, v⟩ := h s hs p t y d
  exact ⟨x i, mem_range_self i, w i, r i, v⟩

/-- (Easton) Let P have the a-c.c. for a regular a, let Q be <a-closed, and let fewer than a
requirements on Q × P be given which are kept by extensions and dense below q₀. Then q₀ has an
extension q such that for every requirement t the conditions w ∈ P for which (q, w) meets it are
dense. In other words, in V^P the partial ordering Q adds no new sequences of length less than a. -/
theorem easton_lemma (reg : a.IsRegular) (cc : ChainCondition a P) (cl : IsLtClosed a Q)
    (small : #T < a) (R : Q → P → T → Prop)
    (mono : ∀ {q r p w t}, r ≤ q → w ≤ p → R q p t → R r w t) (q₀ : Q)
    (dense : ∀ q ≤ q₀, ∀ p t, ∃ r ≤ q, ∃ w ≤ p, R r w t) : ∃ q ≤ q₀, ∀ p t, ∃ w ≤ p, R q w t := by
  obtain ⟨q, le, _, _, hit⟩ :=
    exists_few_values reg cc cl small (fun q p t (_ : T) ↦ R q p t) (fun h hR ↦ mono h le_rfl hR) q₀
  refine ⟨q, le, ?_⟩
  intro p t
  obtain ⟨r, hr, w, hw, h⟩ := dense q le p t
  obtain ⟨_, _, v, hv, z, hz, hzw⟩ := hit _ hr _ t t h
  exact ⟨z, hzw.trans hw, mono le_rfl hz hv⟩

/-- A product of <a-closed partial orderings, with full support, is <a-closed. -/
theorem closed_pi {I : Type u} {B : I → Type u} [∀ i, Preorder (B i)]
    (h : ∀ i, IsLtClosed a (B i)) : IsLtClosed a ((i : I) → B i) := by
  apply isLtClosed_iff.mpr
  intro L _ _ _ hl f hf
  choose q hq using fun i ↦ isLtClosed_iff.mp (h i) L hl (fun j ↦ f j i) (fun _ _ le ↦ hf le i)
  exact ⟨q, fun j i ↦ hq i j⟩

/-- The product of two <a-closed partial orderings is <a-closed. -/
theorem closed_prod {S : Type u} [Preorder S] (hq : IsLtClosed a Q) (hs : IsLtClosed a S) :
    IsLtClosed a (Q × S) := by
  apply isLtClosed_iff.mpr
  intro L _ _ _ hl f hf
  obtain ⟨q, hq⟩ := isLtClosed_iff.mp hq L hl (fun i ↦ (f i).1) (fun _ _ h ↦ (hf h).1)
  obtain ⟨s, hs⟩ := isLtClosed_iff.mp hs L hl (fun i ↦ (f i).2) (fun _ _ h ↦ (hf h).2)
  exact ⟨(q, s), fun j ↦ ⟨hq j, hs j⟩⟩

end

/-! ### Names for functions, in terms of Boolean values

A name for a partial function from I to X is given by the Boolean values f i x of the statements
that i is mapped to x. If X is linearly ordered, then we may ask whether the function is bounded.
-/

section
variable {I X : Type u} {B : Type v} [CompleteBooleanAlgebra B]

/-- Say that f is a name for a partial function from I to X if and only if different values at the
same argument exclude each other. Here f i x is the Boolean value of the statement that i is mapped
to x. -/
def IsSingleValued (f : I → X → B) : Prop :=
  ∀ i x y, x ≠ y → f i x ⊓ f i y = ⊥

/-- The Boolean value of the statement that all values of the function are below x. -/
def belowValue [LinearOrder X] (f : I → X → B) (x : X) : B :=
  ⨅ i, ⨅ y, ⨅ _ : x ≤ y, (f i y)ᶜ

/-- Say that the name f is bounded if and only if it is forced that the values of the function have
a strict upper bound in X. -/
def BoundedName [LinearOrder X] (f : I → X → B) : Prop := (⨆ x, belowValue f x) = ⊤

/-- The part of g x which is disjoint from all g y with y < x, that is, the Boolean value of "x is
the least element with the property g". These parts are pairwise disjoint. If X is well-ordered,
they have the same join as g. -/
def firstPart [LinearOrder X] (g : X → B) (x : X) :=
  g x \ (⨆ y : Iio x, g y)

/-- The value of "x is the least element with g" lies below the value of g at x. -/
theorem firstPart_le [LinearOrder X] (g : X → B) (x : X) : firstPart g x ≤ g x :=
  sdiff_le

/-- Two different elements are not both the least one. -/
theorem firstPart_disjoint [LinearOrder X] (g : X → B) {x y : X} (h : x < y) :
    firstPart g x ⊓ firstPart g y = ⊥ := by
  apply disjoint_iff.mp
  apply Disjoint.mono_left (firstPart_le g x)
  have le : g x ≤ ⨆ z : Iio y, g z := le_iSup (fun z : Iio y ↦ g z) ⟨x, h⟩
  exact Disjoint.mono_left le disjoint_sdiff_self_right

/-- "x is the least element with the property g i", as a relation between i and x, is a partial
function. -/
theorem firstPart_single [LinearOrder X] (g : I → X → B) :
    IsSingleValued fun i ↦ firstPart (g i) := fun i x y n ↦ by
  rcases n.lt_or_gt with l | l
  · exact firstPart_disjoint _ l
  · exact inf_comm (firstPart (g i) x) _ ▸ firstPart_disjoint _ l

/-- If y is the first element with the property g, then no x < y has the property g. -/
theorem firstPart_le_compl [LinearOrder X] (g : X → B) {x y : X} (h : x < y) :
    firstPart g y ≤ (g x)ᶜ := by
  rw [firstPart, _root_.sdiff_eq]
  exact inf_le_right.trans (compl_le_compl (le_iSup (fun i : Iio y ↦ g i) ⟨x, h⟩))

/-- Let X be well-ordered. If some element has the property g, then there is a least one. -/
theorem firstPart_sup [LinearOrder X] [WellFoundedLT X] (g : X → B) :
    (⨆ x, firstPart g x) = ⨆ x, g x := by
  refine le_antisymm (iSup_mono (firstPart_le g)) (iSup_le ?_)
  intro x
  refine (wellFounded_lt (α := X)).induction (C := fun x ↦ g x ≤ ⨆ z, firstPart g z) x ?_
  intro y ih
  have cover := sdiff_le_iff.mp (show firstPart g y ≤ ⨆ z, firstPart g z from le_iSup _ y)
  exact cover.trans (sup_le (iSup_le fun z ↦ ih _ z.property) le_rfl)

open scoped Classical in
/-- Every family of elements of a complete Boolean algebra has a refinement with the same join whose
members are pairwise disjoint. (Some of them may be 0.) -/
theorem exists_disjoint_refinement (g : X → B) :
    ∃ w : X → B, (∀ x, w x ≤ g x) ∧ (⨆ x, w x) = ⨆ x, g x ∧ ∀ x y, x ≠ y → w x ⊓ w y = ⊥ := by
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  let _ : WellFoundedLT X := WellOrderingRel.isWellOrder.wf
  exact ⟨firstPart g, firstPart_le g, firstPart_sup g, firstPart_single (fun _ : PUnit ↦ g) ⟨⟩⟩

/-- If all values of the function are below x, then no y ≥ x is a value. -/
theorem bound_at [LinearOrder X] (f : I → X → B) (i : I) {x y : X} (le : x ≤ y) :
    belowValue f x ≤ (f i y)ᶜ :=
  iInf_le_of_le i (iInf_le_of_le y (iInf_le _ le))

end

/-! ### Preserving a regular cardinal

We say in terms of names that a cardinal κ has no cofinal sequence of length less than δ in V^B. For
δ = κ this means that B preserves the regularity of κ, and this is the form in which we use the
statement almost always. For the successor of a singular cardinal μ it suffices to consider
functions with fewer than μ arguments. This is useful for an algebra which factors at cofinally many
cardinals below μ, but perhaps not at μ⁺.
-/

section
variable {μ d : Cardinal.{u}} {B : Type u} [CompleteBooleanAlgebra B]

/-- Say that the cofinality of κ is at least δ in V^B if and only if every name for a partial
function to κ from a set of size less than δ is bounded in κ, with Boolean value 1. -/
def CofinalityAtLeast (B : Type u) [CompleteBooleanAlgebra B] (δ κ : Cardinal.{u}) : Prop :=
  ∀ I : Type u, #I < δ → ∀ f : I → Idx κ → B, IsSingleValued f → BoundedName f

/-- Say that B preserves the regularity of d if and only if the cofinality of d is at least d in
V^B, that is, every partial function from a set of size less than d into d is bounded. -/
abbrev PreservesRegular (B : Type u) [CompleteBooleanAlgebra B] (d : Cardinal.{u}) : Prop :=
  CofinalityAtLeast B d d

/-- Let μ be singular. If in V^B every partial function with fewer than μ arguments into μ⁺ is
bounded, then B preserves the regularity of μ⁺. For a domain of size μ is divided into cof μ smaller
pieces, and the least bounds for the pieces are the values of a function with cof μ arguments, which
is bounded as well. -/
theorem preserves_regular_succ (inf : ℵ₀ ≤ μ) (sing : μ.ord.cof < μ)
    (short : CofinalityAtLeast B μ (succ μ)) : PreservesRegular B (succ μ) := by
  intro I few f one
  rcases (lt_succ_iff.mp few).eq_or_lt with eq | lt
  -- We may assume that the domain has size μ. We divide it into cof μ many pieces W j of size
  -- less than μ. On each piece the function is bounded, and g j x is the Boolean value of the
  -- statement that x is the least bound there.
  · obtain ⟨W, -, hw, all⟩ := exists_small_pieces inf eq.le
    let piece (j : Idx μ.ord.cof) (i : W j) := f i.val
    let g (j : Idx μ.ord.cof) := firstPart (belowValue (piece j))
    have each (j) : (⨆ x, g j x) = ⊤ :=
      (firstPart_sup _).trans (short _ (hw j) (piece j) (fun i ↦ one i.val))
    -- Claim. The function g is bounded. This is an instance of the hypothesis, as g has only
    -- cof μ < μ many arguments.
    have upper := short _ ((mk_ord_toType μ.ord.cof).le.trans_lt sing) g (firstPart_single _)
    unfold BoundedName at upper ⊢
    -- We are left with a calculation: if all the least bounds lie below x, then all values of the
    -- given function lie below x.
    refine top_unique (upper.ge.trans (iSup_mono ?_))
    intro x
    refine le_iInf fun i ↦ le_iInf fun y ↦ le_iInf fun xy ↦ ?_
    obtain ⟨j, hj⟩ := all i
    change belowValue g x ≤ (f i y)ᶜ
    nth_rw 1 [← inf_top_eq (belowValue g x)]
    rw [← each j, inf_iSup_eq]
    apply iSup_le
    intro z
    rcases le_total x z with ge | lt
    · rw [disjoint_iff.mp (le_compl_iff_disjoint_right.mp (bound_at g j ge))]
      exact bot_le
    exact inf_le_right.trans ((firstPart_le _ _).trans (bound_at (piece j) ⟨i, hj⟩ (lt.trans xy)))
  exact short _ lt _ one

end

/-! ### Ordinals as elements of a type

This is a technical point. In Lean the ordinals below ι are the elements of the type `ι.ToType`, and
`stage i hi` is the element which corresponds to the ordinal i < ι.
-/

namespace Posets
variable {ι i : Ordinal.{u}}

/-- The element of `ι.ToType` at the place i < ι. -/
abbrev stage (i : Ordinal.{u}) (hi : i < ι) : ι.ToType := Ordinal.ToType.mk ⟨i, hi⟩

/-- The element `stage i hi` stands at the place i. -/
theorem stage_val (hi : i < ι) : (stage i hi).toOrd.val = i :=
  congrArg Subtype.val (Ordinal.ToType.mk.symm_apply_apply ⟨i, hi⟩)

/-- If x lies before y in `ι.ToType`, then its place is before that of y. -/
theorem val_lt {x y : ι.ToType} (h : x < y) : x.toOrd.val < y.toOrd.val :=
  Ordinal.ToType.mk.symm.strictMono h

end Posets

/-! ### Completions

We note that isomorphic partial orderings have the same completion, and that the completion of a
small partial ordering is small.
-/

section
variable {P Q : Type u} [Preorder P] [Preorder Q] {B : Type v} [CompleteBooleanAlgebra B]

/-- Isomorphic partial orderings have the same completion. -/
def congrCompletion (e : Q ≃o P) (b : CompletionMap P B) : CompletionMap Q B where
  toFun q := b (e q)
  monotone' := b.monotone.comp e.monotone
  ne_bot' _ := b.ne_bot _
  exists_le_le_of_inf_ne_bot' := by
    intro p q h
    obtain ⟨r, hp, hq⟩ := b.inf_ne_bot_iff.mp h
    obtain ⟨w, rfl⟩ := e.surjective r
    exact ⟨w, e.le_iff_le.mp hp, e.le_iff_le.mp hq⟩
  exists_le' := by
    intro v h
    obtain ⟨p, hp⟩ := b.exists_le h
    obtain ⟨q, rfl⟩ := e.surjective p
    exact ⟨q, hp⟩

/-- Two elements of the completion are equal if the same conditions lie below them. -/
theorem completion_ext (m : CompletionMap P B) {x y : B} (h : ∀ p, m p ≤ x ↔ m p ≤ y) :
    x = y :=
  le_antisymm (m.le_of_forall_le_imp_le fun p ↦ (h p).mp)
    (m.le_of_forall_le_imp_le fun p ↦ (h p).mpr)

/-- If κ is inaccessible and P has fewer than κ elements, then so has its completion. -/
theorem completion_small {κ : Cardinal.{u}} {P B : Type u} [Preorder P] [CompleteBooleanAlgebra B]
    (big : κ.IsInaccessible) (m : CompletionMap P B) (small : #P < κ) : #B < κ :=
  (mk_le_of_injective (f := fun b ↦ {p | m p ≤ b}) fun _ _ e ↦
    completion_ext m (Set.ext_iff.mp e)).trans_lt
      (mk_set.trans_lt (big.isStrongLimit.2 small))

end

/-! ### Small partial functions at an inaccessible cardinal

The conditions of collapses and of Cohen forcings are partial functions with fewer than κ entries,
ordered by extension. If d > κ is inaccessible and there are fewer than d possible values at each
argument, then such a partial ordering has the d-c.c., no matter how many arguments there are. The
following is standard. The usual proof uses the Δ-system lemma. We argue instead as one does with
elementary substructures, and close a small set of conditions under representatives.
-/
open TauCeti.Forcing.LtPartialFunction
variable {d κ : Cardinal.{u}} {I K : Type u} {β : I → Type u}

/-- For a regular d, a disjoint union of fewer than d sets of size less than d has size less than d.
-/
theorem mk_sigma_lt (reg : d.IsRegular) (hi : #I < d) (hb : ∀ i, #(β i) < d) : #(Σ i, β i) < d := by
  rw [mk_sigma]
  refine (sum_le_mk_mul_iSup _).trans_lt (mul_lt_of_lt reg.aleph0_le hi ?_)
  exact iSup_lt_of_lt_cof_ord (by rwa [reg.cof_ord]) hb

/-- For an inaccessible d, a product of fewer than d sets of size less than d has size less than d.
-/
theorem mk_pi_lt (inacc : d.IsInaccessible) (hi : #I < d) (hb : ∀ i, #(β i) < d) :
    #((i : I) → β i) < d := by
  let graph (f : (i : I) → β i) := {z : Σ i, β i | f z.1 = z.2}
  have inj : Function.Injective graph := by
    intro f g eq
    funext i
    have h : (⟨i, g i⟩ : Σ i, β i) ∈ graph g := rfl
    rw [← eq] at h
    exact h
  refine (mk_le_of_injective inj).trans_lt ?_
  rw [mk_set]
  exact inacc.isStrongLimit.isStrongPrelimit (mk_sigma_lt inacc.isRegular hi hb)

/-- Let d be inaccessible and κ < d infinite. The partial ordering of all partial functions with
fewer than κ entries, and with fewer than d possible values at each argument, has the d-c.c. The
number of arguments is arbitrary. -/
theorem partial_functions_cc (inacc : d.IsInaccessible) (hκ : κ < d) (inf : ℵ₀ ≤ κ)
    (hb : ∀ i, #(β i) < d) : ChainCondition d (LtPartialFunction κ β) := by
  classical
  have reg := inacc.isRegular
  intro K f inc
  -- Let an antichain f be given, and let A be a set of fewer than d indices. The union U of the
  -- domains of all f z with z ∈ A is small, and there are fewer than d possible restrictions of a
  -- condition to U. So we find a set B of fewer than d indices such that every member of the
  -- family agrees on U with some f y, y ∈ B. We say that B contains *representatives* for A.
  have cover (A : Set K) (hA : #A < d) : ∃ B : Set K, #B < d ∧
      ∀ x, ∃ y ∈ B, ∀ z ∈ A, ∀ i ∈ (f z).dom, (f y).lookup i = (f x).lookup i := by
    let U := ⋃ z : A, (f z.val).dom
    have hu : #U < d := (card_iUnion_lt_iff_forall_of_isRegular reg hA).mpr fun z ↦
      (f z.val).mk_dom_lt.trans hκ
    let part (x : K) (i : U) := (f x).lookup i.val
    have count : #(range part) < d := (mk_set_le _).trans_lt (mk_pi_lt inacc hu fun i ↦
      option_small inacc.aleph0_lt.le (hb i.val))
    choose rep hrep using fun r : range part ↦ r.property
    exact ⟨range rep, mk_range_le.trans_lt count, fun x ↦ ⟨_, mem_range_self ⟨_, x, rfl⟩,
      fun z hz i hi ↦ congrFun (hrep ⟨_, x, rfl⟩) ⟨i, mem_iUnion.mpr ⟨⟨z, hz⟩, hi⟩⟩⟩⟩
  -- By recursion we find κ many pairs (A i, B i) of small sets of indices such that B i contains
  -- representatives for A i, and A i contains all earlier B j.
  let H (_ : Idx κ) (s : Set K × Set K) :=
    #s.2 < d ∧ ∀ x, ∃ y ∈ s.2, ∀ z ∈ s.1, ∀ i ∈ (f z).dom, (f y).lookup i = (f x).lookup i
  obtain ⟨g, hg, hist⟩ := exists_recursive_sequence H (fun _ _ s t ↦ s.2 ⊆ t.1) fun i g hg _ ↦ by
    obtain ⟨B, hB⟩ := cover (⋃ j, (g j).2) ((card_iUnion_lt_iff_forall_of_isRegular reg
      ((mk_predecessors_lt κ i).trans hκ)).mpr fun j ↦ (hg j).1)
    exact ⟨(_, B), hB, fun j ↦ subset_iUnion (fun k ↦ (g k).2) j⟩
  -- The union A of all B i has fewer than d elements. Claim. Every index x belongs to A.
  -- This finishes the proof.
  let A := ⋃ i, (g i).2
  have hA : #A < d := (card_iUnion_lt_iff_forall_of_isRegular reg
    ((mk_ord_toType κ).le.trans_lt hκ)).mpr fun i ↦ (hg i).1
  suffices eq : A = Set.univ by rwa [eq, mk_univ] at hA
  apply eq_univ_of_forall
  intro x
  by_contra outside
  -- Towards a contradiction, suppose that x does not belong to A, and let y i ∈ B i be its
  -- representatives. Since f x and f (y i) are incompatible, they have different values at some
  -- argument c i at which both are defined.
  choose y hy agree using fun i ↦ (hg i).2 x
  have conflict : ∀ i, ∃ c : (f x).dom, c.val ∈ (f (y i)).dom ∧
      (f (y i)).lookup c.val ≠ (f x).lookup c.val := by
    intro i
    have ne : x ≠ y i := fun e ↦ outside (e.symm ▸ (show y i ∈ A from mem_iUnion.mpr ⟨i, hy i⟩))
    by_contra! no
    refine inc _ _ ne ((exists_le_le_iff_agree inf).mpr (agree_iff.mpr fun c b b' h h' ↦ ?_))
    have he := no ⟨c, mem_dom_iff_exists.mpr ⟨b, h⟩⟩ (mem_dom_iff_exists.mpr ⟨b', h'⟩)
    exact Option.some.inj (h.symm.trans (he.symm.trans h'))
  choose c hc diff using conflict
  -- For i < j the functions f (y j) and f x agree on the domain of f (y i). So the arguments c i
  -- are pairwise different, and the domain of f x has size at least κ. This is a contradiction.
  have distinct : ∀ i j, i < j → c i ≠ c j := fun i j lt eq ↦
    diff j (eq ▸ agree j _ (hist i j lt (hy i)) _ (hc i))
  have inj : Function.Injective c := fun i j eq ↦ by_contra fun ne ↦
    (lt_or_gt_of_ne ne).elim (distinct i j · eq) (distinct j i · eq.symm)
  exact (f x).mk_dom_lt.not_ge ((mk_ord_toType κ).ge.trans (mk_le_of_injective inj))

/-- For an inaccessible d, a set of size at most d has at most d subsets of size less than d. -/
theorem small_subsets (inacc : d.IsInaccessible) (hi : #I ≤ d) : #{s : Set I // #s < d} ≤ d := by
  obtain ⟨f⟩ := (le_def I (Idx d)).mp (hi.trans (mk_ord_toType d).ge)
  let h (s : {s : Set I // #s < d}) : {t : Set (Idx d) // #t < d} :=
    ⟨f '' s.val, mk_image_le.trans_lt s.property⟩
  have inj : Function.Injective h := by
    intro s t e
    exact Subtype.ext ((Set.image_injective.mpr f.injective) (congrArg Subtype.val e))
  apply (mk_le_of_injective inj).trans
  have sl : IsStrongPrelimit #(Idx d) := by
    rw [mk_ord_toType]
    exact inacc.isStrongLimit.isStrongPrelimit
  have eq := mk_subset_mk_lt_cof sl
  rw [mk_ord_toType, inacc.isRegular.cof_ord] at eq
  exact eq.le

/-- For an inaccessible d and κ ≤ d there are at most d partial functions with fewer than κ entries,
if there are at most d arguments and at most d values at each of them. -/
theorem mk_partial_functions_le (inacc : d.IsInaccessible) (hκ : κ ≤ d) (hi : #I ≤ d)
    (hb : ∀ i, #(β i) ≤ d) : #(LtPartialFunction κ β) ≤ d := by
  -- A condition is determined by its graph, which is a set of fewer than d pairs of an argument
  -- and a value.
  let graph (p : LtPartialFunction κ β) := {z : Σ i, β i | p.lookup z.1 = some z.2}
  have size (p : LtPartialFunction κ β) : #(graph p) < d := by
    let f (z : graph p) : p.dom := ⟨z.val.1, mem_dom_iff_exists.mpr ⟨z.val.2, z.property⟩⟩
    have inj : Function.Injective f := by
      rintro ⟨⟨i, b⟩, h⟩ ⟨⟨j, c⟩, k⟩ e
      have ij : i = j := congrArg Subtype.val e
      subst j
      have e' : b = c := Option.some.inj ((show p.lookup i = some b from h).symm.trans k)
      subst c
      rfl
    exact (mk_le_of_injective inj).trans_lt (p.mk_dom_lt.trans_le hκ)
  let F (p : LtPartialFunction κ β) : {s : Set (Σ i, β i) // #s < d} := ⟨graph p, size p⟩
  have ext : ∀ p q, F p = F q → p ≤ q := by
    intro p q eq
    apply le_def.mpr
    intro i b h
    have mem : (⟨i, b⟩ : Σ i, β i) ∈ (F q).val := h
    rw [← eq] at mem
    exact mem
  have inj : Function.Injective F := fun p q h ↦ le_antisymm (ext p q h) (ext q p h.symm)
  -- There are at most d such pairs, and so at most d small sets of pairs.
  refine (mk_le_of_injective inj).trans (small_subsets inacc ?_)
  rw [mk_sigma]
  exact (sum_le_mk_mul_iSup _).trans (mul_le_of_le inacc.aleph0_lt.le hi (ciSup_le' hb))

end TreeProperty
