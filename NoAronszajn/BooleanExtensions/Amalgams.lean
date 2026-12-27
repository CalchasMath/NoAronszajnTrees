module

public import NoAronszajn.BooleanExtensions.CenteredExtensions
public import NoAronszajn.BooleanModels.Goodness

/-!
# Amalgams, and absorbing extensions

Let Q be an old condition of the terminal forcing. It is good up to its length a, and it is an
extension of an earlier and small algebra V. We want to extend it to a condition of length ξ > a,
over a new base B which contains V. In this chapter we say how this is done, and what we need of B.

Let C and A be two complete Boolean algebras which contain V, and suppose that we want to force with
both of them over the extension by V. If we were given two partial orderings there, we would take
their product. But we are given two complete homomorphisms, from V to C and from V to A. In this
situation we first force with A, and then with the quotient C/V. So the conditions are pairs (x,e)
of an element x of C and a nonzero element e of A which forces that x is not zero in the quotient.
The completion D of this partial ordering is called the *amalgam* of C and A over V. Both algebras
are mapped to D, the two copies of V are identified, and x and e are compatible in D if and only if
e does not force that x is zero in the quotient. These facts are standard, but we need them in a
form in which the homomorphisms may have a kernel.

Why is it not enough to form the amalgam of Q and B? The old condition is not disturbed: we shall
see that the amalgam adds no new subsets of a to the extension by Q, if B adds no new subsets of a
to the extension by V. But consider a cardinal d with a < d ≤ ξ which is regular in V^B. Even if V^B
has the tree property at d, we know nothing about d in the extension by the amalgam. It may have
lost the tree property, or it may no longer be the successor of the cardinal of which it was the
successor in V^B.

**The idea.** We prepare B for what is to come. Before we form the amalgam we extend B to a larger
algebra A which has the following property: whatever small extension of A we take, if it is good up
to a, then it is good up to ξ. We say that A is *absorbing*. The reader may think of Laver's
theorem, where a preparation makes a property of a cardinal indestructible by all further forcings
of a certain kind. In our case these are the *small* extensions: they are centered over A by fewer
than a filters, and the quotient has a dense subset with at most a elements.

Suppose that we have such an A, and let D be the amalgam of Q and A over V. Two things have to be
shown. First, D adds no new subsets of a to the extension by Q. The reason, roughly speaking, is
this. The quotient Q/V has a dense subset of size at most a, and it is dense in the quotient D/A as
well. So a name for a subset of a, over A, is given by at most a many elements of A, just as a small
forcing has small names for subsets of a. These elements of A can be coded by a subset of a. We
suppose that A adds no new subsets of a to the extension by V, and so we find all of them already in
V. Hence the given subset of a has a Q-name. It follows that D is good up to a, since this depends
on subsets of a only. Secondly, D is a small extension of A, because Q is a small extension of V.
For being centered is preserved if we change the base: each filter for Q/V generates a filter for
D/A, and these filters cover the quotient. As A is absorbing, D is good up to ξ, and this is what we
wanted.

That absorbing extensions exist is another matter. This is the task of the part Conclusion, where A
is obtained from B by one further forcing of Mitchell type, a bridge. We use the theorem of this
chapter in TerminalForcing/Candidates.

## Main definitions

* `Amalgam.Condition`, `Amalgam.AmalgamAlgebra`: the pairs (x,e), and the amalgam.
* `Amalgam.leftHom`, `Amalgam.rightHom`: the homomorphisms from the two algebras to the amalgam.
* `Amalgam.changeBase`: the amalgam is centered over the new base by the same filters.
* `IsSmallExtension`: an extension which is centered by few filters, where the quotient has a small
  dense subset.
* `StageMaps.Represents`: a family of elements which represents all elements of the quotient.
* `IsAdmissible`: what an algebra over a base has to satisfy in order to be used with the length a.
* `Absorbs`: small extensions of A which are good up to a are good up to ξ.
* `AbsorbingExtension`: an absorbing extension of B.
* `GoodAmalgam`: an algebra over B and over Q which is good up to ξ.

## Main results

* `Amalgam.commute`, `Amalgam.inf_ne_bot_iff`: the two copies of the base are identified, and x is
  compatible with e if and only if e meets the value of "x is not zero in the quotient".
* `Amalgam.isSmallExtension`: the amalgam of a small extension with A is a small extension of A.
* `Amalgam.addsNoSubsets`: the amalgam adds no new subsets of a to the extension by Q.
* `AbsorbingExtension.exists_goodAmalgam`: if B has an absorbing extension, then every admissible
  algebra Q over a small part of B has a good amalgam.
-/

@[expose] public section

open Cardinal Order TauCeti.Forcing
universe u
noncomputable section

namespace TreeProperty

/-! ### The conditions of the amalgam

Let K and L be the homomorphisms from B to C and to A. The projection of x to B is the value of the
statement that x is not zero in the quotient C/B. So a condition is a pair (x,e) such that e is not
zero and lies below the image of the projection of x. Then e has a projection to B which lies below
the one of x, and the part of x which matters is what is left of x if we cut it down to the
projection of e.
-/

namespace Amalgam
open Set StageMaps Posets
variable {B C A : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    [CompleteBooleanAlgebra A] (K : CompleteLatticeHom B C) (L : CompleteLatticeHom B A)

/-- The conditions of the amalgam of C and A over B: pairs (x,e) of an element x of C and a nonzero
element e of A which forces that x is not zero in the quotient C/B. -/
abbrev Condition := {q : C × A // q.2 ≠ ⊥ ∧ q.2 ≤ L (projection K q.1)}

/-- The amalgam of C and A over B: the completion of the partial ordering of these pairs. -/
abbrev AmalgamAlgebra := RegularCompletion (Condition K L)

/-- The amalgam is the completion of the partial ordering of pairs. -/
def value : CompletionMap (Condition K L) (AmalgamAlgebra K L) := regularCompletionMap

/-- The first coordinate of a pair, cut down to the projection of the second one. -/
def left (q : Condition K L) := K (projection L q.val.2) ⊓ q.val.1

/-- After the cut the two coordinates have the same projection to B. -/
theorem projection_left (q : Condition K L) :
    projection K (left K L q) = projection L q.val.2 := by
  rw [left, projection_cut, inf_eq_left.mpr ((projection_le_iff L _ _).mpr q.2.2)]

/-! ### The homomorphisms to the amalgam

If we send a pair to its second coordinate, then we have a projection to the nonzero elements of A.
If we send it to its first coordinate, cut down in this way, then we have a projection to the
nonzero elements of C. These projections induce complete homomorphisms from A and from C to the
amalgam. They agree on B, because after the cut the two coordinates have the same projection.
-/

/-- The projection from the pairs to the nonzero elements of A: the second coordinate. -/
def toRight : Projection (Condition K L) (NonzeroElement A) where
  toFun q := ⟨q.val.2, q.2.1⟩
  mono _ _ l := l.2
  lift q e h := ⟨⟨(q.val.1, e.val), e.2, LE.le.trans h q.2.2⟩, ⟨le_rfl, h⟩, le_rfl⟩

/-- The projection from the pairs to the nonzero elements of C: the first coordinate, cut down to
the projection of the second one. -/
def toLeft : Projection (Condition K L) (NonzeroElement C) where
  toFun q := ⟨left K L q, fun z ↦ projection_ne_bot L q.2.1
    ((projection_left K L q).symm.trans ((congrArg _ z).trans (projection_bot K)))⟩
  mono _ _ l := inf_le_inf (OrderHomClass.mono K ((projection_le_iff L).monotone_l l.2)) l.1
  lift q x h := by
    have k : x.val ≤ K (projection L q.val.2) ⊓ q.val.1 := h
    have l := (projection_le_iff K _ _).mpr (k.trans inf_le_left)
    exact ⟨⟨(x.val, L (projection K x.val) ⊓ q.val.2), (projection_cut_ne L _ _).mpr
      ((inf_eq_left.mpr l).trans_ne (projection_ne_bot K x.2)), inf_le_left⟩,
      ⟨k.trans inf_le_right, inf_le_right⟩, inf_le_right⟩

/-- The complete homomorphism from C to the amalgam. -/
def leftHom : CompleteLatticeHom C (AmalgamAlgebra K L) :=
  BV.inducedHom (toLeft K L) (NonzeroElement.inclusionMap C) (value K L)

/-- The complete homomorphism from A to the amalgam. -/
def rightHom : CompleteLatticeHom A (AmalgamAlgebra K L) :=
  BV.inducedHom (toRight K L) (NonzeroElement.inclusionMap A) (value K L)

/-- A pair is below the image of x in C if and only if its first coordinate, after the cut, is below
x. -/
theorem le_leftHom_iff (q : Condition K L) (x : C) :
    value K L q ≤ leftHom K L x ↔ left K L q ≤ x :=
  BV.le_inducedHom_iff _ _ _ _ _

/-- A pair is below the image of e in A if and only if its second coordinate is below e. -/
theorem le_rightHom_iff (q : Condition K L) (e : A) :
    value K L q ≤ rightHom K L e ↔ q.val.2 ≤ e :=
  BV.le_inducedHom_iff _ _ _ _ _

/-- If the homomorphism from B to A is injective, then so is the one from C to the amalgam. -/
theorem leftHom_injective (inj : Function.Injective L) : Function.Injective (leftHom K L) :=
  inducedHom_injective _ _ fun x ↦ ⟨⟨(x.val, L (projection K x.val)),
    fun z ↦ projection_ne_bot K x.2 (inj (z.trans (map_bot L).symm)), le_rfl⟩, inf_le_right⟩

/-- The two copies of B in the amalgam are identified. -/
theorem commute (b : B) : leftHom K L (K b) = rightHom K L (L b) :=
  completion_ext (value K L) fun q ↦ by
    rw [le_leftHom_iff, le_rightHom_iff, ← projection_le_iff K _ _, ← projection_le_iff L _ _,
      projection_left]

/-! ### Rectangles

A pair, considered as an element of the amalgam, is the meet of the images of its two coordinates.
Hence these meets are dense in the amalgam.
-/

/-- A pair, considered as an element of the amalgam, is the meet of the images of its coordinates.
-/
theorem rectangle (q : Condition K L) :
    value K L q = leftHom K L q.val.1 ⊓ rightHom K L q.val.2 := by
  refine le_antisymm (le_inf ((le_leftHom_iff K L q _).mpr inf_le_right)
    ((le_rightHom_iff K L q _).mpr le_rfl)) ((value K L).le_of_forall_le_imp_le fun r h ↦
      (value K L).le_of_forall_le_exists_le fun s l ↦ ?_)
  -- Let r be below both images. For every s below r we cut the first coordinate of s down. The
  -- pair which we obtain extends s and is below q.
  have k := ((value K L).monotone l).trans h
  exact ⟨⟨(left K L s, s.val.2), s.2.1,
    ((projection_le_iff L).le_u_l _).trans_eq (congrArg L (projection_left K L s)).symm⟩,
    ⟨inf_le_right, le_rfl⟩, (value K L).monotone
      ⟨(le_leftHom_iff K L s _).mp (k.trans inf_le_left),
        (le_rightHom_iff K L s _).mp (k.trans inf_le_right)⟩⟩

/-- The meets of an element from C and an element from A are dense in the amalgam. -/
theorem exists_rectangle_le {d : AmalgamAlgebra K L} (n : d ≠ ⊥) :
    ∃ x e, leftHom K L x ⊓ rightHom K L e ≠ ⊥ ∧ leftHom K L x ⊓ rightHom K L e ≤ d := by
  obtain ⟨q, l⟩ := (value K L).exists_le n
  exact ⟨_, _, (rectangle K L q).symm.trans_ne ((value K L).ne_bot _), (rectangle K L q).ge.trans l⟩

/-- The images of x and e in the amalgam are compatible if and only if e is compatible, in A, with
the image of the projection of x. -/
theorem inf_ne_bot_iff (x : C) (e : A) :
    leftHom K L x ⊓ rightHom K L e ≠ ⊥ ↔ L (projection K x) ⊓ e ≠ ⊥ := by
  refine ⟨fun n ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨q, h⟩ := (value K L).exists_le n
    refine ne_bot_of_le_ne_bot q.2.1 (le_inf ((projection_le_iff L _ _).mp ?_)
      ((le_rightHom_iff K L q _).mp (h.trans inf_le_right)))
    exact (projection_left K L q).ge.trans
      ((projection_le_iff K).monotone_l ((le_leftHom_iff K L q _).mp (h.trans inf_le_left)))
  let q : Condition K L := ⟨(x, L (projection K x) ⊓ e), n, inf_le_left⟩
  exact ne_bot_of_le_ne_bot ((value K L).ne_bot q) (le_inf
    ((le_leftHom_iff K L q _).mpr inf_le_right) ((le_rightHom_iff K L q _).mpr inf_le_right))

/-- The projection of a rectangle to A: for the pair (x,e) it is the meet of e with the image of the
projection of x to B. -/
theorem projection_rectangle (x : C) (e : A) :
    projection (rightHom K L) (leftHom K L x ⊓ rightHom K L e) = e ⊓ L (projection K x) := by
  rw [inf_comm, projection_cut]
  congr 1
  refine eq_of_forall_ge_iff fun e ↦ (projection_le_iff (rightHom K L) _ _).trans ?_
  have h := inf_ne_bot_iff K L x eᶜ
  rwa [map_compl, Ne, Ne, not_iff_not, ← disjoint_iff, ← disjoint_iff,
    ← le_compl_iff_disjoint_right, ← le_compl_iff_disjoint_right, compl_compl, compl_compl] at h

end Amalgam

/-! ### The filters after a change of the base

Let C be centered over B, and let D be the amalgam of C with an algebra A over B. Each filter F_t
for C/B generates a filter for D/A: an element d of D belongs to it if there is a rectangle x ⊓ e
below d such that x belongs to F_t and e to the generic filter for A. We write down the Boolean
value of this statement, and we verify that these are filters which cover the quotient.
-/

namespace Amalgam
open StageMaps
variable {B C A T : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    [CompleteBooleanAlgebra A] (F : Centering B C T) (L : CompleteLatticeHom B A)

/-- The value at d of the filter for the amalgam of C and A which is generated by the t-th filter
for C/B: the join of the elements e ⊓ L y over all rectangles of x and e below d, where y is the
value of "x belongs to F_t". -/
def test (t : T) (d : AmalgamAlgebra F.hom L) :=
  ⨆ q : {q : C × A // leftHom F.hom L q.1 ⊓ rightHom F.hom L q.2 ≤ d},
    q.val.2 ⊓ L (F.filterValue t q.val.1)

variable {F L} in
/-- Every rectangle below d gives a lower bound for the value at d. -/
theorem le_test {d : AmalgamAlgebra F.hom L} {x : C} {e : A} (t : T)
    (h : leftHom F.hom L x ⊓ rightHom F.hom L e ≤ d) : e ⊓ L (F.filterValue t x) ≤ test F L t d :=
  le_iSup_of_le (⟨(x, e), h⟩ : {q : C × A // leftHom F.hom L q.1 ⊓ rightHom F.hom L q.2 ≤ d}) le_rfl

/-- The value at a larger element is not smaller. -/
theorem test_mono (t : T) : Monotone (test F L t) :=
  fun _ _ l ↦ iSup_le fun q ↦ le_test t (q.property.trans l)

/-- The value of the filter at d is below the projection of d to A. -/
theorem test_le_projection (t : T) (d : AmalgamAlgebra F.hom L) :
    test F L t d ≤ projection (rightHom F.hom L) d := by
  refine iSup_le fun q ↦ le_trans ?_ ((projection_le_iff _).monotone_l q.property)
  rw [projection_rectangle]
  exact inf_le_inf_left _ (OrderHomClass.mono L (F.filterValue_le_projection t _))

/-- Change of the base: if C is centered over B by filters with indices in T, and A is any algebra
over B, then the amalgam of C and A is centered over A by filters with the same indices. -/
def changeBase : Centering A (AmalgamAlgebra F.hom L) T where
  hom := rightHom F.hom L
  filterValue := test F L
  zero t := le_bot_iff.mp ((test_le_projection F L t ⊥).trans_eq (projection_bot _))
  inf t d w := by
    refine le_antisymm (le_inf (test_mono F L t inf_le_left) (test_mono F L t inf_le_right)) ?_
    -- The meet of two rectangles, one below d and one below w, is a rectangle below d ⊓ w.
    unfold test
    rw [iSup_inf_eq]
    refine iSup_le fun p ↦ ?_
    rw [inf_iSup_eq]
    refine iSup_le fun q ↦ ?_
    rw [inf_inf_inf_comm, ← map_inf, ← F.inf]
    apply le_test
    rw [map_inf, map_inf, inf_inf_inf_comm]
    exact inf_le_inf p.property q.property
  cut t a d := by
    refine le_antisymm (le_inf ((test_le_projection F L t _).trans
      ((projection_le_iff _ _ _).mpr inf_le_left)) (test_mono F L t inf_le_right)) ?_
    unfold test
    rw [inf_iSup_eq]
    refine iSup_le fun q ↦ ?_
    rw [← inf_assoc]
    apply le_test
    rw [map_inf, inf_left_comm]
    exact inf_le_inf_left _ q.property
  cover d n := by
    -- Below d there is a nonzero rectangle of some x and e. Its projection to A is the join of
    -- what it contributes to the values of the filters at d.
    obtain ⟨x, e, z, l⟩ := exists_rectangle_le _ _ n
    have h := (inf_ne_bot_iff F.hom L x e).mp z
    rw [F.projection_eq, map_iSup, iSup_inf_eq] at h
    by_contra! none
    refine h (iSup_eq_bot.mpr fun t ↦ ?_)
    rw [inf_comm]
    exact le_bot_iff.mp ((le_test t l).trans_eq (none t))

end Amalgam

/-! ### Small extensions

We say that Q is a small extension of V, for the length a, if Q is centered over V by fewer than a
filters, and if the quotient Q/V has a dense subset with at most a elements. Now let j : V → Q be
the old condition with its base, let β be the homomorphism from V to the new base B, and let G : B →
A be an extension of B. We consider the amalgam D of Q and A over V. A dense subset of the quotient
Q/V is dense in D/A as well. So if Q is a small extension of V, then D is a small extension of A,
and we derive that D adds no new subsets of a to the extension by Q, as was explained in the
introduction. On the other hand, a dense subset of the quotient A/B gives, together with the
elements of Q, a dense subset of the quotient D/B.
-/

open StageMaps

/-- Say that C is a small extension of B, for the cardinal a and by the homomorphism K from B to C,
if and only if it has the following two properties. Note that K need not be injective. -/
structure IsSmallExtension {B C : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (a : Cardinal.{u}) (K : CompleteLatticeHom B C) : Prop where
  /-- C is centered over B by fewer than a filters. -/
  centered : ∃ (T : Type u) (F : Centering B C T), #T < a ∧ F.hom = K
  /-- The quotient C/B has a dense subset with at most a elements. -/
  dense : HasDenseSubset K a

namespace Amalgam
variable {V Q B A : Type u} [CompleteBooleanAlgebra V] [CompleteBooleanAlgebra Q]
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra A] {j : CompleteLatticeHom V Q}
    {a τ : Cardinal.{u}}

/-- A dense subset of the quotient Q/V is dense in the quotient of the amalgam by A as well. -/
theorem isDenseOver_right (L : CompleteLatticeHom V A) {I : Type u} {f : I → Q}
    (h : IsDenseOver j f) : IsDenseOver (rightHom j L) (leftHom j L ∘ f) := by
  intro z n
  obtain ⟨q, u, l, k⟩ := exists_rectangle_le j L n
  obtain ⟨i, v, e, w⟩ := factor (leftHom j L) h ((inf_comm _ _).trans_ne l)
  refine ⟨i, u ⊓ L v, ?_⟩
  rw [map_inf, ← commute, inf_assoc, Function.comp_apply, ← map_inf]
  exact ⟨e, w.trans ((inf_comm _ _).le.trans k)⟩

/-- If Q is a small extension of V, then the amalgam is a small extension of A. -/
theorem isSmallExtension (h : IsSmallExtension a j) (L : CompleteLatticeHom V A) :
    IsSmallExtension a (rightHom j L) := by
  obtain ⟨⟨T, F, k, rfl⟩, I, f, l, d⟩ := h
  exact ⟨⟨T, changeBase F L, k, rfl⟩, I, _, l, isDenseOver_right L d⟩

/-- Let the quotient A/B have a dense subset with at most τ elements, where τ is infinite, and let Q
have at most τ elements. Then the quotient of the amalgam by B has a dense subset with at most τ
elements. -/
theorem hasDenseSubset_base (inf : ℵ₀ ≤ τ) (size : #Q ≤ τ) (β : CompleteLatticeHom V B)
    {G : CompleteLatticeHom B A} (h : HasDenseSubset G τ) :
    HasDenseSubset ((rightHom j (G.comp β)).comp G) τ := by
  obtain ⟨I, f, k, d⟩ := h
  refine ⟨I × Q, _, prod_bound inf k size, d.comp (isDenseOver_right _ (f := id) fun z n ↦ ?_)⟩
  exact ⟨z, ⊤, by rwa [map_top, top_inf_eq], by rw [map_top, top_inf_eq]; rfl⟩

/-- Let a be infinite, let the quotient Q/V have a dense subset of size at most a, and let A add no
new subsets of a to the extension by V. Then the amalgam adds no new subsets of a to the extension
by Q. -/
theorem addsNoSubsets {L : CompleteLatticeHom V A} (inf : ℵ₀ ≤ a) (h : HasDenseSubset j a)
    (l : AddsNoSubsets L (Idx a)) : AddsNoSubsets (leftHom j L) (Idx a) := by
  obtain ⟨I, f, k, d⟩ := h
  exact addsNoSubsets_square L (rightHom j L) j (leftHom j L) f (fun v ↦ (commute j L v).symm)
    (isDenseOver_right L d) (l.of_card_le (prod_bound inf (mk_ord_toType a).le k))

end Amalgam

/-! ### Few elements represent all others

Let C be centered over B by filters with indices in T. The statement that two elements of C are
equal in the quotient C/B has a Boolean value in B. Suppose that in V^B the set T has at most ξ
subsets. Every element of C is determined by the set of the filters which contain it. So there are ξ
elements of C such that every element of C is equal, in the quotient C/B, to one of them. In
particular the quotient has a dense subset of size at most ξ.
-/

namespace StageMaps
variable {B C I : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    {K : CompleteLatticeHom B C}

/-- The Boolean value of the statement x = y in the quotient C/B. -/
def eqValue (K : CompleteLatticeHom B C) (x y : C) : B :=
  leValue K x y ⊓ leValue K y x

/-- An element b of B is below the value of x = y if and only if x and y agree below K b. -/
theorem le_eqValue_iff {b : B} {x y : C} : b ≤ eqValue K x y ↔ K b ⊓ x = K b ⊓ y := by
  rw [eqValue, le_inf_iff, full_iff, full_iff]
  exact ⟨fun h ↦ le_antisymm (le_inf inf_le_left h.1) (le_inf inf_le_left h.2),
    fun h ↦ ⟨h.le.trans inf_le_right, h.ge.trans inf_le_right⟩⟩

/-- On the value of x = y the elements x and y are equal. -/
theorem eqValue_inf (K : CompleteLatticeHom B C) (x y : C) :
    K (eqValue K x y) ⊓ x = K (eqValue K x y) ⊓ y :=
  le_eqValue_iff.mp le_rfl

/-- Say that the family f represents all elements of C if and only if every z in C is equal to one
of the f i in the quotient C/B, that is, the values of z = f i have join 1. -/
def Represents (K : CompleteLatticeHom B C) (f : I → C) :=
  ∀ z, (⨆ i, eqValue K z (f i)) = ⊤

/-- A family which represents all elements is dense in the quotient. -/
theorem Represents.isDenseOver {f : I → C} (h : Represents K f) : IsDenseOver K f := by
  intro z n
  by_contra! no
  refine n ?_
  rw [← top_inf_eq z, ← map_top K, ← h z, map_iSup, iSup_inf_eq, iSup_eq_bot]
  refine fun i ↦ (eqValue_inf K z (f i)).trans ?_
  by_contra k
  exact no i _ k ((eqValue_inf K z (f i)).ge.trans inf_le_right)

/-- Let C be centered over B by filters with indices in T, and suppose that in V^B the set T has at
most ξ subsets. Then at most ξ elements of C represent all elements of C. -/
theorem _root_.TreeProperty.Centering.exists_represents {T : Type u} (F : Centering B C T)
    {ξ : Cardinal.{u}} (r : FewSubsetNames B T ξ) :
    ∃ (I : Type u) (f : I → C), #I ≤ ξ ∧ Represents F.hom f := by
  obtain ⟨I, k, u, h⟩ := r
  refine ⟨I, fun i ↦ F.ofValues (u i), k, fun z ↦ top_unique ?_⟩
  refine (h fun t ↦ F.filterValue t z).ge.trans (iSup_mono fun i ↦ le_eqValue_iff.mpr ?_)
  -- On the value of "the set of the filters which contain z is the i-th one" the element z is equal
  -- to the element of C which is formed for the i-th subset.
  exact F.ofValues_local fun t ↦ BV.imp_eq.mp (iInf_le _ t)

end StageMaps

/-! ### Admissible algebras

We say which algebras C over a base B may occur in a condition of length a. Of course C has to be
good up to a. In addition we ask that C preserves a, and that C is a small extension of B. This will
be needed when the condition is extended to a longer one: what happens above a is then a matter of
the base. All these requirements are inherited by the quotients of C. Since we want to pass from C
to the algebra of all y ≤ x, for a given x in C, we do not require that the homomorphism from B to C
is injective.
-/

/-- Say that the complete homomorphism K : B → C is admissible for the length a if and only if C is
a small extension of B and has the following properties. -/
structure IsAdmissible {B C : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (a : Cardinal.{u}) (K : CompleteLatticeHom B C) : Prop extends IsSmallExtension a K where
  /-- The length is uncountable. -/
  aleph0_lt : ℵ₀ < a
  /-- C is good up to a. -/
  isGoodUpTo : Goodness.IsGoodUpTo C a
  /-- C preserves the regularity of a. -/
  preserves_length : PreservesRegular C a

section
variable {B C A : Type u} [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    [CompleteBooleanAlgebra A] {a : Cardinal.{u}} {K : CompleteLatticeHom B C}
    {U : CompleteLatticeHom C A}

/-- Every quotient of a small extension is small. -/
theorem IsSmallExtension.quotient (h : IsSmallExtension a K) (s : Function.Surjective U) :
    IsSmallExtension a (U.comp K) := by
  obtain ⟨⟨T, F, k, rfl⟩, I, f, l, d⟩ := h
  -- The projection of x to C is a preimage of x. It follows that the projection respects meets of
  -- two elements.
  have cut (x y : A) : projection U (x ⊓ y) = projection U x ⊓ projection U y :=
    (congrArg (fun a ↦ projection U (a ⊓ y)) (map_projection U s x).symm).trans
      (projection_cut U _ _)
  refine ⟨⟨T, {
      hom := U.comp F.hom
      filterValue := fun t x ↦ F.filterValue t (projection U x)
      zero := fun t ↦ by rw [projection_bot, F.zero]
      inf := fun t x y ↦ by rw [cut, F.inf]
      cut := fun t x y ↦ by rw [CompleteLatticeHom.comp_apply, projection_cut, F.cut]
      cover := fun x n ↦ F.cover _ (projection_ne_bot U n) }, k, rfl⟩, I, U ∘ f, l, fun x n ↦ ?_⟩
  obtain ⟨i, b, t, e⟩ := d (projection U x) (projection_ne_bot U n)
  refine ⟨i, b, ?_⟩
  change U (F.hom b) ⊓ U (f i) ≠ ⊥ ∧ U (F.hom b) ⊓ U (f i) ≤ x
  rw [← map_inf]
  refine ⟨fun z ↦ t ?_, (OrderHomClass.mono U e).trans_eq (map_projection U s _)⟩
  have r := e.trans ((projection_le_iff U).monotone_l le_top)
  have v := projection_cut U (F.hom b ⊓ f i) ⊤
  rw [z, bot_inf_eq, projection_bot, inf_eq_left.mpr r] at v
  exact v.symm

/-- Every quotient of an admissible algebra is admissible. -/
theorem IsAdmissible.quotient (h : IsAdmissible a K) (s : Function.Surjective U) :
    IsAdmissible a (U.comp K) :=
  ⟨h.toIsSmallExtension.quotient s, h.aleph0_lt, h.isGoodUpTo.map (.of_complete U s),
    h.preserves_length.map (.of_complete U s) (h.aleph0_lt.le.trans (le_succ _)) (le_succ _)
      (lt_succ _)⟩

/-- Let C be good up to an uncountable cardinal a, and centered over B by fewer than a filters.
Suppose that B preserves the regularity of a, and that in V^B the set of these filters has at most a
many subsets. Then C is admissible for the length a. -/
theorem IsAdmissible.of_centering {T : Type u} (F : Centering B C T) (inf : ℵ₀ < a)
    (good : Goodness.IsGoodUpTo C a) (few : #T < a)
    (reg : PreservesRegular B a) (sub : FewSubsetNames B T a) :
    IsAdmissible a F.hom :=
  let ⟨I, f, k, d⟩ := F.exists_represents sub
  ⟨⟨⟨T, F, few, rfl⟩, I, f, k, d.isDenseOver⟩, inf, good, F.preservesRegular inf.le few reg⟩

end

/-! ### Absorbing extensions

We come to the main notion of the chapter. Every small extension of A which is good up to a has to
be good up to ξ. Then we form the amalgam of an old condition Q with A, and note that it is a small
extension.
-/

/-- Say that the algebra A is absorbing between a and ξ if and only if every small extension of A,
for the cardinal a, which is good up to a is good up to ξ. -/
def Absorbs (A : Type u) [CompleteBooleanAlgebra A] (a ξ : Cardinal.{u}) :=
  ∀ {D : Type u} [CompleteBooleanAlgebra D] (K : CompleteLatticeHom A D), IsSmallExtension a K →
    Goodness.IsGoodUpTo D a → Goodness.IsGoodUpTo D ξ

/-- An absorbing extension of B, for the cardinals a, τ and ξ: an algebra A over B, by an injective
homomorphism, which adds no new subsets of a, whose quotient has a dense subset of size at most τ,
and which is absorbing between a and ξ. -/
structure AbsorbingExtension (B : Type u) [CompleteBooleanAlgebra B] (a τ ξ : Cardinal.{u}) where
  A : Type u
  [alg : CompleteBooleanAlgebra A]
  K : CompleteLatticeHom B A
  inj : Function.Injective K
  read : AddsNoSubsets K (Idx a)
  dense : HasDenseSubset K τ
  absorbs : Absorbs A a ξ

attribute [instance] AbsorbingExtension.alg

section
variable {V Q B : Type u} [CompleteBooleanAlgebra V] [CompleteBooleanAlgebra Q]
    [CompleteBooleanAlgebra B] {a τ ξ : Cardinal.{u}}

/-- What we need of the amalgam: an algebra D with a homomorphism L from the new base B and a
homomorphism J from the old condition Q, where j : V → Q and β : V → B are the given homomorphisms.
-/
structure GoodAmalgam (j : CompleteLatticeHom V Q) (β : CompleteLatticeHom V B)
    (a τ ξ : Cardinal.{u}) where
  D : Type u
  [alg : CompleteBooleanAlgebra D]
  L : CompleteLatticeHom B D
  J : CompleteLatticeHom Q D
  /-- The two copies of V are identified. -/
  commute : ∀ v, L (β v) = J (j v)
  injective : Function.Injective J
  /-- D adds no new subsets of a to the extension by Q. -/
  reads : AddsNoSubsets J (Idx a)
  isGoodUpTo : Goodness.IsGoodUpTo D ξ
  /-- The quotient D/B has a dense subset of size at most τ. -/
  dense : HasDenseSubset L τ
  /-- Let c be the least element of V which is sent to 1 in Q. No nonzero element of B below the
  image of c is sent to 0. -/
  live : ∀ b ≤ β (projection j ⊤), b ≠ ⊥ → L b ≠ ⊥

attribute [instance] GoodAmalgam.alg

/-- Let Q be an admissible algebra over V for the length a, with at most τ elements, where a ≤ τ.
Let V be a complete subalgebra of B, where B adds no new subsets of a. If B has an absorbing
extension for a, τ and ξ, then there is a good amalgam of Q and B over V. -/
theorem AbsorbingExtension.exists_goodAmalgam (G : AbsorbingExtension B a τ ξ)
    {j : CompleteLatticeHom V Q} (h : IsAdmissible a j) {β : CompleteLatticeHom V B}
    (inj : Function.Injective β) (lists : AddsNoSubsets β (Idx a)) (le : a ≤ τ) (size : #Q ≤ τ) :
    Nonempty (GoodAmalgam j β a τ ξ) := by
  -- We amalgamate Q with the absorbing extension, over V. The amalgam is good up to a, and it is a
  -- small extension of the absorbing algebra.
  let L := G.K.comp β
  have reads := Amalgam.addsNoSubsets h.aleph0_lt.le h.dense (G.read.comp lists)
  refine ⟨⟨Amalgam.AmalgamAlgebra j L, (Amalgam.rightHom j L).comp G.K, Amalgam.leftHom j L,
    fun v ↦ (Amalgam.commute j L v).symm, Amalgam.leftHom_injective j L (G.inj.comp inj), reads,
    G.absorbs _ (Amalgam.isSmallExtension h.toIsSmallExtension L)
      (h.isGoodUpTo.map (.of_addsNoSubsets reads)),
    Amalgam.hasDenseSubset_base (h.aleph0_lt.le.trans le) size β G.dense, fun b l n e ↦ ?_⟩⟩
  have k := (Amalgam.inf_ne_bot_iff j L ⊤ (G.K b)).mpr (by
    change G.K (β (projection j ⊤)) ⊓ G.K b ≠ ⊥
    rw [← map_inf, inf_eq_right.mpr l]
    exact fun z ↦ n (G.inj (z.trans (map_bot G.K).symm)))
  exact k (by rw [show Amalgam.rightHom j L (G.K b) = ⊥ from e, inf_bot_eq])

end

end TreeProperty
