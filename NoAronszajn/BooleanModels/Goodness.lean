module

public import NoAronszajn.BooleanModels.InverseLimits

/-!
# Goodness as a Boolean value

In the model which we want to construct, every regular cardinal above ω₁ should have the tree
property. The forcing is put together from smaller algebras, and for each of them we want to be able
to say at which cardinals d it has settled the matter. In this chapter we write this down as a
Boolean value: `goodVal B d` is the value of a statement about V^B from which the tree property at d
follows, if d is a regular cardinal above ω₁ in V^B. An algebra B is *good at d* if this value is 1.

**The statement.** What should "settled" mean? The statement says that one of the following holds.

1. Every ordinal below d is countable. (Then d is at most ω₁, and we make no claim about such
   cardinals.)
2. For some cardinal a < d of V there is a partial function which maps a cofinally into d. (Then d
   is not regular in V^B.)
3. Some cardinal a < d of V is mapped onto every ordinal below d, and every tree of height d whose
   levels are indexed by a has a cofinal branch.

In the last case the levels of a tree of height d, if they have size less than d, can be indexed by
a. So d has the tree property in V^B, if it is regular there. Note that the reason a need not be the
same everywhere: the value is a join over all a < d, and below different elements of B there may be
different reasons. We remark that ω₁ is always the ω₁ of the extension. The ω₁ of V will be
collapsed at the very beginning.

**The idea.** Why do we want to have a value instead of a property of B? Consider a homomorphism F
from B to C which preserves finite operations and joins of fewer than κ elements, and suppose that F
is surjective. We shall see that F sends `goodVal B d` to `goodVal C d`, for d < κ. So if B is good
at d, then so is C. Conversely, if C is good at d, then the image of `goodVal B d` is 1; and if this
holds for sufficiently many homomorphisms, then `goodVal B d` is 1. In this way goodness passes from
the factors to a product, and from the stages of an inverse system to the inverse limit.

At first sight the claim is surprising, since the value is defined with joins over all partial
functions and over all trees and branches. These are joins of very many elements, and F need not
preserve them. But they have a special form. All these objects are matrices with entries in B, and
the function v, whose join over all matrices y we consider, depends locally on y: if y and z agree
below p, then so do v y and v z. By the maximum principle such a join is attained at some matrix.
From this it follows that F sends the join over all matrices in B to the join over all matrices in
C, provided that F sends v y to the value for the image of y (`IsNatural.map_iSup`). So the claim
can be proved by going through the definition of the value from the inside to the outside.

The same argument works for a complete homomorphism which adds no new subsets of sets of size less
than κ. For the matrices have fewer than κ entries, and so every matrix in C is locally the image of
a matrix in B. This is the reason why goodness survives when the forcing is continued.

There is nothing special about goodness here. The value of "X is mapped cofinally into d" is
preserved for the same reason, if X and d are smaller than κ, and so the regularity of small
cardinals passes along the same homomorphisms.

## Main definitions

* `LiftsMatrices`: a homomorphism from B to C preserves joins of fewer than κ elements, and locally
  every short sequence in C is the image of a sequence in B.
* `IsNatural`: a function on matrices which commutes with such homomorphisms.
* `treesVal`: the Boolean value of "every tree on D × V has a cofinal branch".
* `reasonVal`: the value of "a is a reason", that is, of the second or the third case for this a.
* `goodVal`: the value of the statement above.
* `Goodness.IsGoodUpTo`: the algebra is good at every regular d ≤ a.

## Main results

* `LiftsMatrices.of_surjective`, `LiftsMatrices.of_addsNoSubsets`: homomorphisms which are onto and
  preserve small joins, and complete homomorphisms which add no new subsets, lift matrices.
* `exists_eq_iSup`: the maximum principle, for functions of matrices which depend locally on them.
* `IsNatural.map_iSup`, `IsNatural.map_iInf`: joins and meets over all matrices are preserved.
* `cofinalVal_map`, `goodVal_map`: a homomorphism with the property `LiftsMatrices` preserves the
  value of "X is mapped cofinally into d", and it sends `goodVal B d` to `goodVal C d`.
* `CofinalityAtLeast.map`, `Goodness.IsGoodUpTo.map`: the corresponding properties of B pass to the
  algebra C.
* `CofinalityAtLeast.of_components`, `goodVal_of_components`: conversely B has these properties if
  the targets of sufficiently many such homomorphisms have them.
* `treesVal_eq_top`: if every Boolean valued tree, below any nonzero element, has a cofinal branch,
  then `treesVal` is 1.
* `goodVal_of_countable`, `goodVal_of_cofinal`, `goodVal_of_onto`, `goodVal_of_trees`: the reasons
  for which an algebra is good at d.
-/

@[expose] public section

open Cardinal Set Order TauCeti.Forcing
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open InverseLimits BV Posets
open scoped BV.ConeAlgebra

/-! ### Homomorphisms which lift matrices

We consider homomorphisms F from B to C which preserve finite operations and joins of fewer than κ
elements. We ask in addition that with Boolean value 1 every sequence of fewer than κ elements of C
is the image of a sequence of elements of B. There are three examples: surjective homomorphisms,
restrictions to B↾p, and complete homomorphisms which add no new subsets of small sets.
-/

section
variable {κ : Cardinal.{u}} {B C X Y : Type u} [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C] {F : BoundedLatticeHom B C}

/-- Say that F lifts matrices of size less than κ if and only if F preserves joins of fewer than κ
elements, and every family of fewer than κ elements of C is, with Boolean value 1, the image of a
family of elements of B. -/
structure LiftsMatrices (κ : Cardinal.{u}) (F : BoundedLatticeHom B C) : Prop where
  small : PreservesSmallJoins κ F
  dense : ∀ X : Type u, #X < κ → ∀ f : X → C, (⨆ g : X → B, ⨅ x, bihimp (f x) (F (g x))) = ⊤

/-- A homomorphism onto C which preserves joins of fewer than κ elements lifts matrices: we choose a
preimage of every entry. -/
theorem LiftsMatrices.of_surjective (s : Function.Surjective F) (e : PreservesSmallJoins κ F) :
    LiftsMatrices κ F := by
  refine ⟨e, fun X _ f ↦ ?_⟩
  choose g h using fun x ↦ s (f x)
  exact top_unique (le_iSup_of_le g (le_iInf fun x ↦ by rw [h x, bihimp_self]))

/-- For a surjective complete homomorphism there is no restriction on κ. -/
theorem LiftsMatrices.of_complete (L : CompleteLatticeHom B C) (s : Function.Surjective L) :
    LiftsMatrices κ L.toBoundedLatticeHom := .of_surjective s fun _ _ f ↦ map_iSup L f

/-- Homomorphisms which add no new subsets of a lift all matrices of size at most a. -/
theorem LiftsMatrices.of_addsNoSubsets {L : CompleteLatticeHom B C} {a : Cardinal.{u}}
    (h : StageMaps.AddsNoSubsets L (Idx a)) : LiftsMatrices (succ a) L.toBoundedLatticeHom :=
  ⟨fun _ _ f ↦ map_iSup L f,
    fun _ k ↦ StageMaps.addsNoSubsets_iff.mp (h.of_card_le (lt_succ_iff.mp k))⟩

/-! ### Joins over all matrices

A statement about two matrices g and h has a Boolean value for all entries from B, and this for
every complete Boolean algebra B. We call such a family of functions natural if it commutes with all
homomorphisms which lift matrices. We show that for a natural function the join over all h is again
natural. The first step is a maximum principle: a natural function depends locally on h, and so the
join over all h is attained, because matrices can be mixed along a maximal antichain.
-/

/-- The maximum principle. Let v be a function of matrices with entries in B, and suppose that v g
and v h agree below p whenever g and h agree below p. Then the join of all values of v is attained.
-/
theorem exists_eq_iSup (v : (X → B) → B)
    (h : ∀ {p g h}, (∀ x, p ⊓ g x = p ⊓ h x) → p ⊓ v g = p ⊓ v h) : ∃ u, v u = ⨆ w, v w := by
  -- We refine the values v w to pairwise disjoint elements p w with the same join. Let u be the
  -- matrix which agrees with w below p w.
  obtain ⟨p, le, sup, dis⟩ := exists_disjoint_refinement v
  let u (x : X) := ⨆ w, p w ⊓ w x
  have same (w x) : p w ⊓ w x = p w ⊓ u x := by
    refine le_antisymm (le_inf inf_le_left (le_iSup (fun w ↦ p w ⊓ w x) w)) (le_inf inf_le_left ?_)
    simp only [u, inf_iSup_eq]
    refine iSup_le fun w' ↦ ?_
    by_cases e : w = w'
    · exact e ▸ inf_le_right.trans inf_le_right
    · exact (inf_assoc (p w) _ _).ge.trans ((inf_le_left.trans (dis w w' e).le).trans bot_le)
  refine ⟨u, le_antisymm (le_iSup v u) (sup.ge.trans (iSup_le fun w ↦ ?_))⟩
  exact ((le_inf le_rfl (le w)).trans (h (same w)).le).trans inf_le_right

/-- A function v which assigns to every complete Boolean algebra B and to all matrices g and h with
entries in B an element of B. (The indices of the entries are the elements of X and Y.) -/
abbrev MatrixFunction (X Y : Type u) :=
  ∀ (B : Type u) [CompleteBooleanAlgebra B], (X → B) → (Y → B) → B

/-- Say that v is natural if and only if it commutes with all homomorphisms which lift matrices of
size less than κ. -/
def IsNatural (κ : Cardinal.{u}) (v : MatrixFunction.{u} X Y) : Prop :=
  ∀ ⦃B C : Type u⦄ [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra C]
    (F : BoundedLatticeHom B C), LiftsMatrices κ F → ∀ g h, F (v B g h) = v C (F ∘ g) (F ∘ h)

namespace IsNatural
variable {v : MatrixFunction.{u} X Y}

/-- A natural function depends locally on the matrix h: we compare its values in B↾p. -/
theorem dependsLocally (n : IsNatural κ v) (g : X → B) {p : B} {h k : Y → B}
    (e : ∀ y, p ⊓ h y = p ⊓ k y) : p ⊓ v B g h = p ⊓ v B g k := by
  have b := LiftsMatrices.of_complete (κ := κ) (ConeAlgebra.restrict p) (ConeAlgebra.onto p)
  refine congrArg Subtype.val ((n _ b g h).trans (Eq.trans (congrArg _ ?_) (n _ b g k).symm))
  exact funext fun y ↦ Subtype.ext (e y)

/-- If F lifts matrices of size less than κ, then F preserves the join of a natural function over
all matrices of size less than κ. -/
theorem map_iSup (n : IsNatural κ v) (h : LiftsMatrices κ F) (k : #Y < κ) (g : X → B) :
    F (⨆ y, v B g y) = ⨆ y, v C (F ∘ g) y := by
  apply le_antisymm
  · obtain ⟨y, e⟩ := exists_eq_iSup (v B g) (n.dependsLocally g)
    rw [← e, n F h]
    exact le_iSup (v C (F ∘ g)) _
  -- Let f be a matrix over C. Locally it is the image of a matrix y over B.
  refine iSup_le fun f ↦ ?_
  have a : v C (F ∘ g) f ≤ ⨆ y : Y → B, (⨅ x, bihimp (f x) (F (y x))) ⊓ v C (F ∘ g) f := by
    rw [← iSup_inf_eq, h.dense Y k f, top_inf_eq]
  refine a.trans (iSup_le fun y ↦ ?_)
  have b := n.dependsLocally (F ∘ g) (h := f) (k := F ∘ y) fun x ↦ imp_eq.mp (iInf_le _ x)
  exact (b.le.trans inf_le_right).trans
    ((n F h g y).ge.trans (OrderHomClass.mono F (le_iSup (v B g) y)))

/-- The same for meets. -/
theorem map_iInf (n : IsNatural κ v) (h : LiftsMatrices κ F) (k : #Y < κ) (g : X → B) :
    F (⨅ y, v B g y) = ⨅ y, v C (F ∘ g) y := by
  have m : IsNatural κ (fun B _ g y ↦ (v B g y)ᶜ : MatrixFunction.{u} X Y) :=
    fun _ _ _ _ G a g y ↦ by rw [map_compl', n G a]
  apply compl_injective
  rw [← map_compl', compl_iInf, compl_iInf]
  exact m.map_iSup h k g

end IsNatural

/-- A homomorphism preserves meets over the proofs of a statement p. -/
theorem map_iInf_prop (F : BoundedLatticeHom B C) {p : Prop} (f : p → B) :
    F (⨅ t, f t) = ⨅ t, F (f t) := by
  by_cases l : p
  · have _ : Unique p := ⟨⟨l⟩, fun _ ↦ Subsingleton.elim _ _⟩
    rw [iInf_unique, iInf_unique]
  have _ : IsEmpty p := ⟨l⟩
  rw [iInf_of_empty, iInf_of_empty, map_top]

/-- A homomorphism preserves joins over the proofs of a statement p. -/
theorem map_iSup_prop (F : BoundedLatticeHom B C) {p : Prop} (f : p → B) :
    F (⨆ t, f t) = ⨆ t, F (f t) := by
  apply compl_injective
  rw [← map_compl', compl_iSup, compl_iSup, map_iInf_prop]
  exact iInf_congr fun _ ↦ map_compl' F _

/-- The value of "there is a partial function from X to Y with a given kind of range" is preserved
by homomorphisms which lift matrices, if κ is infinite and X and Y have size less than κ. -/
theorem rangeVal_map (h : LiftsMatrices κ F) (n : ℵ₀ ≤ κ) (i : #X < κ) (j : #Y < κ)
    (R : Y → Y → Prop) : F (rangeVal B X R) = rangeVal C X R := by
  have nat : IsNatural κ (fun B _ _ f ↦ functionVal (fun x y ↦ f (x, y)) ⊓
      ⨅ y, ⨆ x, ⨆ z, ⨆ _ : R y z, f (x, z) : MatrixFunction.{u} PEmpty.{u+1} (X × Y)) := by
    intro B C _ _ F h _ f
    have e := h.small
    simp only [functionVal, map_inf, e.meet i, e.meet j, e _ i, e _ j, map_iInf_prop, map_iSup_prop,
      map_compl', Function.comp_apply]
  exact nat.map_iSup h (prod_small n i j) (fun x ↦ x.elim)

/-- The value of "X is mapped cofinally into d" is preserved by homomorphisms which lift matrices,
if κ is infinite and X and d have size less than κ. -/
theorem cofinalVal_map {d : Cardinal.{u}} (h : LiftsMatrices κ F) (n : ℵ₀ ≤ κ) (i : #X < κ)
    (l : d < κ) : F (cofinalVal B X d) = cofinalVal C X d :=
  rangeVal_map h n i ((mk_ord_toType d).trans_lt l) _

/-- If F lifts matrices of size less than κ, then every lower bound δ ≤ κ for the cofinality of some
d < κ passes from B to C. In particular C preserves the regularity of d if B does. -/
theorem _root_.TreeProperty.CofinalityAtLeast.map {δ d : Cardinal.{u}}
    (b : CofinalityAtLeast B δ d) (h : LiftsMatrices κ F) (n : ℵ₀ ≤ κ) (e : δ ≤ κ) (l : d < κ) :
    CofinalityAtLeast C δ d :=
  cofinalityAtLeast_iff.mpr fun X hX ↦ by
    rw [← cofinalVal_map h n (hX.trans_le e) l, cofinalityAtLeast_iff.mp b X hX, map_bot]

/-- Let homomorphisms F s from B to algebras D s be given which lift matrices, such that every
nonzero element of B has a nonzero image. If the cofinality of d is at least δ in all D s, then this
is true in B. The examples are the projections of a product, and the evaluations of an inverse
limit. -/
theorem _root_.TreeProperty.CofinalityAtLeast.of_components {δ d : Cardinal.{u}}
    {S : Type*} {D : S → Type u} [∀ s, CompleteBooleanAlgebra (D s)]
    {F : ∀ s, BoundedLatticeHom B (D s)} (h : ∀ s, LiftsMatrices κ (F s))
    (detect : ∀ x, (∀ s, F s x = ⊥) → x = ⊥) (n : ℵ₀ ≤ κ) (e : δ ≤ κ) (l : d < κ)
    (c : ∀ s, CofinalityAtLeast (D s) δ d) : CofinalityAtLeast B δ d :=
  cofinalityAtLeast_iff.mpr fun X hX ↦ detect _ fun s ↦
    (cofinalVal_map (h s) n (hX.trans_le e) l).trans (cofinalityAtLeast_iff.mp (c s) X hX)

end

/-! ### Trees as matrices

A tree with nodes in D × V is given by a matrix t with two kinds of entries: the values of "the pair
x is a node" and the values of "the node x lies below the node y". A set of nodes is given by a
matrix f with an entry for every pair. We write down the values of the statements that t is a tree
and that f is a cofinal branch of it.
-/

section
variable {B D V : Type u} [CompleteBooleanAlgebra B] [PartialOrder D]

/-- A matrix which describes a tree: an entry for every pair (i,v) of a level and a label, and an
entry for every two such pairs. -/
abbrev TreeMatrix (B D V : Type u) := (D × V) ⊕ ((D × V) × (D × V)) → B

/-- The Boolean value of "t describes a tree". The conditions are, in this order: every level has a
node; only nodes lie below other nodes; a node has a predecessor on every lower level; the relation
is transitive; two nodes on different levels below a common node are comparable; and two different
nodes of one level are not below a common node. -/
def treeVal (t : TreeMatrix B D V) : B :=
  (⨅ i, ⨆ v, t (.inl (i, v))) ⊓ (⨅ x, ⨅ y, t (.inr (x, y)) ⇨ t (.inl x)) ⊓
    (⨅ i, ⨅ y, ⨅ _ : i < y.1, t (.inl y) ⇨ ⨆ v, t (.inr ((i, v), y))) ⊓
    (⨅ x, ⨅ y, ⨅ z, t (.inr (x, y)) ⊓ t (.inr (y, z)) ⇨ t (.inr (x, z))) ⊓
    (⨅ x, ⨅ y, ⨅ z, ⨅ _ : x.1 < y.1, t (.inr (x, z)) ⊓ t (.inr (y, z)) ⇨ t (.inr (x, y))) ⊓
    ⨅ x, ⨅ y, ⨅ z, ⨅ _ : x.1 = y.1 ∧ x ≠ y, (t (.inr (x, z)) ⊓ t (.inr (y, z)))ᶜ

/-- The Boolean value of "f describes a cofinal branch of the tree t". The conditions are, in this
order: f has nodes above every level; every element of f is a node; f has at most one node on every
level; and of two nodes of f on different levels the lower one lies below the higher one. -/
def branchVal (t : TreeMatrix B D V) (f : D × V → B) : B :=
  (⨅ i, ⨆ x, ⨆ _ : i < x.1, f x) ⊓ (⨅ x, f x ⇨ t (.inl x)) ⊓
    (⨅ x, ⨅ y, ⨅ _ : x.1 = y.1 ∧ x ≠ y, (f x ⊓ f y)ᶜ) ⊓
    ⨅ x, ⨅ y, ⨅ _ : x.1 < y.1, f x ⊓ f y ⇨ t (.inr (x, y))

/-- The Boolean value of "every tree with nodes in D × V has a cofinal branch". -/
def treesVal (B D V : Type u) [CompleteBooleanAlgebra B] [PartialOrder D] : B :=
  ⨅ t : TreeMatrix B D V, treeVal t ⇨ ⨆ f, branchVal t f

end

/-! ### The trees under homomorphisms

The values of "t is a tree" and of "f is a branch of t" are given by finitely many meets and joins
over index sets of size less than κ. So they are natural, and hence the value of "every tree has a
branch" is preserved.
-/

section
variable {κ : Cardinal.{u}} {B C D V : Type u} [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C] {F : BoundedLatticeHom B C} [PartialOrder D]

/-- The value of "f describes a cofinal branch of t" is natural, if D × V has fewer than κ elements.
-/
theorem branchVal_isNatural (i : #(D × V) < κ) (j : #D < κ) :
    IsNatural κ (fun _ _ t f ↦ branchVal t f :
      MatrixFunction.{u} ((D × V) ⊕ ((D × V) × (D × V))) (D × V)) := by
  intro B C _ _ F h t f
  have e := h.small
  simp only [branchVal, map_inf, e.meet i, e.meet j, e _ i, map_himp, map_compl', map_iInf_prop,
    map_iSup_prop, Function.comp_apply]

/-- The value of "every tree with nodes in D × V has a cofinal branch" is preserved by homomorphisms
which lift matrices, if κ is infinite and D and V have fewer than κ elements. -/
theorem treesVal_map (h : LiftsMatrices κ F) (n : ℵ₀ ≤ κ) (i : #D < κ) (j : #V < κ) :
    F (treesVal B D V) = treesVal C D V := by
  have k := prod_small n i j
  have nat : IsNatural κ (fun B _ _ t ↦ treeVal t ⇨ ⨆ f, branchVal t f :
      MatrixFunction.{u} PEmpty.{u+1} ((D × V) ⊕ ((D × V) × (D × V)))) := by
    intro B C _ _ F h _ t
    have e := h.small
    simp only [treeVal, map_inf, e.meet i, e.meet k, e _ j, map_himp, map_compl', map_iInf_prop,
      (branchVal_isNatural k i).map_iSup h k, Function.comp_apply]
  refine nat.map_iInf h ?_ (fun x ↦ x.elim)
  rw [mk_sum, lift_id, lift_id]
  exact add_lt_of_lt n k (prod_small n k k)

end

/-! ### When every tree has a cofinal branch

Let P be dense in B. We show that the value `treesVal` is 1 if every Boolean valued tree, below an
arbitrary nonzero element p of B, has a cofinal branch in the sense of Forcing/SystemsAndTrees,
below some condition of P. For let a matrix t be given, and suppose that the value of "t describes a
tree" is not below the value of "t has a cofinal branch". Let p be their difference. If we cut down
the entries of t to p, then we obtain a Boolean valued tree below p. A branch of it is a branch of
t, as far as p is concerned, and this is a contradiction.
-/

/-- Let P be dense in B, and let d be infinite. Suppose that for every Boolean valued tree below a
nonzero element p of B there is a name for a cofinal branch, below some condition q. Then the value
of "every tree has a cofinal branch" is 1. -/
theorem treesVal_eq_top {B P : Type u} [CompleteBooleanAlgebra B] [Preorder P] {μ d : Cardinal.{u}}
    (b : CompletionMap P B) (inf : ℵ₀ ≤ d) (h : ∀ p : B, p ≠ ⊥ → ∀ S : BooleanTree B μ d p,
      ∃ q, Nonempty (BranchName (S.incompatibleNodes b) q)) :
    treesVal B (Idx d) (Idx μ) = ⊤ := by
  refine top_unique (le_iInf fun t ↦ ?_)
  rw [le_himp_iff, top_inf_eq]
  by_contra n
  let p := treeVal t ⊓ (⨆ f, branchVal t f)ᶜ
  have np : p ≠ ⊥ := fun e ↦ n (disjoint_compl_right_iff.mp (disjoint_iff.mpr e))
  have ax : p ≤ treeVal t := inf_le_left
  simp only [treeVal, le_inf_iff, le_iInf_iff, le_himp_iff] at ax
  obtain ⟨⟨⟨⟨⟨level, source⟩, pred⟩, trans⟩, compare⟩, unique⟩ := ax
  -- The entries of t, cut down to p, form a Boolean valued tree.
  let S : BooleanTree B μ d p := {
    present x := p ⊓ t (.inl x)
    edge x y := p ⊓ t (.inr (x, y))
    level i := (inf_iSup_eq _ _).symm.trans (inf_eq_left.mpr (level i))
    source x y := le_inf inf_le_left (source x y)
    pred i y l := (le_inf inf_le_left (pred i y l)).trans_eq (inf_iSup_eq _ _)
    trans x y z := (inf_inf_distrib_left _ _ _).ge.trans (le_inf inf_le_left (trans x y z))
    compare x y z l := (inf_inf_distrib_left _ _ _).ge.trans (le_inf inf_le_left (compare x y z l))
    unique x y z e m := (inf_inf_distrib_left _ _ _).symm.trans
      (disjoint_iff.mp (le_compl_iff_disjoint_right.mp (unique x y z ⟨e, m⟩))) }
  obtain ⟨q, ⟨W⟩⟩ := h p np S
  -- Let f x be the value of "x belongs to the branch". It is forced that two nodes of the branch
  -- have a common node above them, and by q that the branch has nodes above every level.
  let f x := event b fun r ↦ r ≤ q ∧ W.read r x
  have both (x y) : f x ⊓ f y ≤ ⨆ z, S.edge x z ⊓ S.edge y z :=
    event_pair b (fun l k ↦ ⟨l.trans k.1, W.mono l k.2⟩) (fun l k ↦ ⟨l.trans k.1, W.mono l k.2⟩)
      fun r hx hy ↦ b.exists_le_apply_le_of_inf_ne_bot fun e ↦ W.ok hx.1 hx.2 hy.2
        (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr e))
  have node (x) : f x ≤ p ⊓ t (.inl x) := (inf_idem (f x)).ge.trans ((both x x).trans
    (iSup_le fun z ↦ inf_le_left.trans (S.source x z)))
  have high (i) : b q ≤ ⨆ x, ⨆ _ : i < x.1, f x := by
    have _ := Cardinal.noMaxOrder inf
    obtain ⟨k, ik⟩ := exists_gt i
    refine b.le_of_forall_le_exists_le fun r hr ↦ ?_
    obtain ⟨s, hs, v, m⟩ := W.dense r hr k
    exact ⟨s, hs, le_iSup₂_of_le (k, v) ik
      (event_of b (A := fun r ↦ r ≤ q ∧ W.read r (k, v)) ⟨hs.trans hr, m⟩)⟩
  -- Hence q is below p, and it forces that f describes a cofinal branch of t.
  obtain ⟨i⟩ : Nonempty (Idx d) :=
    mk_ne_zero_iff.mp ((mk_ord_toType d).trans_ne (aleph0_pos.trans_le inf).ne')
  have qp : b q ≤ p := (high i).trans (iSup₂_le fun x _ ↦ (node x).trans inf_le_left)
  have branch : b q ≤ branchVal t f := by
    simp only [branchVal, le_inf_iff, le_iInf_iff, le_himp_iff]
    refine ⟨⟨⟨high, fun x ↦ (inf_le_right.trans (node x)).trans inf_le_right⟩, fun x y e ↦ ?_⟩,
      fun x y l ↦ inf_le_right.trans ((both x y).trans (iSup_le fun z ↦
        (S.compare x y z l).trans inf_le_right))⟩
    rw [le_bot_iff.mp ((both x y).trans (iSup_le fun z ↦ (S.unique x y z e.1 e.2).le)), compl_bot]
    exact le_top
  exact b.ne_bot q (le_bot_iff.mp ((le_inf (branch.trans (le_iSup (branchVal t) f))
    (qp.trans inf_le_right)).trans inf_compl_eq_bot.le))

/-! ### Goodness

Now we can write down the value of the statement in the introduction, and we show that it is
preserved by homomorphisms which lift matrices.
-/

section
variable {κ a d : Cardinal.{u}} {B C : Type u} [CompleteBooleanAlgebra B]
    [CompleteBooleanAlgebra C] {F : BoundedLatticeHom B C}

/-- The Boolean value of "a is mapped onto every ordinal below d". -/
def coversVal (B : Type u) [CompleteBooleanAlgebra B] (a d : Cardinal.{u}) : B :=
  ⨅ j : Idx d, ontoVal B (Idx a) (j : Ordinal.{u}).ToType

/-- The Boolean value of the following statement: either a is mapped cofinally into d, or a is
mapped onto every ordinal below d and every tree of height d with levels indexed by a has a cofinal
branch. -/
def reasonVal (B : Type u) [CompleteBooleanAlgebra B] (a d : Cardinal.{u}) : B :=
  cofinalVal B (Idx a) d ⊔ coversVal B a d ⊓ treesVal B (Idx d) (Idx a)

/-- The Boolean value of "B is good at d": either every ordinal below d is countable, or
`TreeProperty.reasonVal` holds for some cardinal a < d of V. (Every such a is the cardinality of an
ordinal i < d.) -/
def goodVal (B : Type u) [CompleteBooleanAlgebra B] (d : Cardinal.{u}) : B :=
  coversVal B ℵ₀ d ⊔ ⨆ i : Idx d, reasonVal B (i : Ordinal.{u}).card d

/-- For an uncountable κ and d < κ the value of "B is good at d" is preserved by homomorphisms which
lift matrices of size less than κ. -/
theorem goodVal_map (h : LiftsMatrices κ F) (n : ℵ₀ < κ) (l : d < κ) :
    F (goodVal B d) = goodVal C d := by
  have small {a : Cardinal.{u}} (l : a < κ) : #(Idx a) < κ := (mk_ord_toType a).trans_lt l
  have e := small l
  have i (x : Idx d) : #(x : Ordinal.{u}).ToType < κ :=
    (mk_toType _).trans_lt ((lt_ord.mp x.toOrd.2).trans l)
  have c (x : Idx d) : #(Idx (x : Ordinal.{u}).card) < κ := small ((lt_ord.mp x.toOrd.2).trans l)
  simp only [goodVal, reasonVal, coversVal, ontoVal, map_sup, map_inf, h.small _ e, h.small.meet e,
    cofinalVal_map h n.le (c _) l, rangeVal_map h n.le (small n) (i _),
    rangeVal_map h n.le (c _) (i _), treesVal_map h n.le e (c _)]

/-- Let homomorphisms F s from B to algebras D s be given which lift matrices, such that every
nonzero element of B has a nonzero image. If κ is uncountable and all D s are good at d < κ, then so
is B. -/
theorem goodVal_of_components {S : Type*} {D : S → Type u} [∀ s, CompleteBooleanAlgebra (D s)]
    {F : ∀ s, BoundedLatticeHom B (D s)} (h : ∀ s, LiftsMatrices κ (F s))
    (detect : ∀ x, (∀ s, F s x = ⊥) → x = ⊥) (n : ℵ₀ < κ) (l : d < κ)
    (g : ∀ s, goodVal (D s) d = ⊤) : goodVal B d = ⊤ :=
  compl_eq_bot.mp (detect _ fun s ↦ by rw [map_compl', goodVal_map (h s) n l, g s, compl_top])

/-- If B↾q is good at d, then q is at most the value of "B is good at d". For the restriction to B↾q
is a surjective complete homomorphism, and so there is no condition on the size of the matrices. -/
theorem le_goodVal {q : B} (h : goodVal (↥(Iic q)) d = ⊤) : q ≤ goodVal B d := by
  apply ConeAlgebra.full_iff.mp
  have m := LiftsMatrices.of_complete (κ := succ (max ℵ₀ d)) (ConeAlgebra.restrict q)
    (ConeAlgebra.onto q)
  exact (goodVal_map m (lt_succ_of_le (le_max_left _ _)) (lt_succ_of_le (le_max_right _ _))).trans h

/-! ### Reasons for goodness

If all ordinals below d are countable, then nothing remains to be shown. Otherwise it is enough to
find one a < d which is a reason with Boolean value 1.
-/

/-- If every set of size less than d is an image of a, then so is every ordinal below d. -/
theorem coversVal_eq_top (h : ∀ X : Type u, #X < d → ontoVal B (Idx a) X = ⊤) :
    coversVal B a d = ⊤ :=
  iInf_eq_top.mpr fun j ↦ h _ ((mk_toType _).trans_lt (lt_ord.mp j.toOrd.2))

/-- If every set of size less than d is countable in the extension, then B is good at d. -/
theorem goodVal_of_countable (h : ∀ X : Type u, #X < d → ontoVal B (Idx ℵ₀) X = ⊤) :
    goodVal B d = ⊤ := by
  rw [goodVal, coversVal_eq_top h, top_sup_eq]

/-- If a < d is a reason for goodness at d, then B is good at d. -/
theorem goodVal_eq_top (l : a < d) (h : reasonVal B a d = ⊤) : goodVal B d = ⊤ := by
  refine top_unique (h.ge.trans (le_sup_of_le_right
    (le_iSup_of_le (Ordinal.ToType.mk ⟨a.ord, ord_lt_ord.mpr l⟩) ?_)))
  simp

/-- If some a < d is mapped cofinally into d, then B is good at d. -/
theorem goodVal_of_cofinal (l : a < d) (h : cofinalVal B (Idx a) d = ⊤) : goodVal B d = ⊤ :=
  goodVal_eq_top l (by rw [reasonVal, h, top_sup_eq])

/-- If some a < d is mapped onto d, then B is good at d. -/
theorem goodVal_of_onto (l : a < d) (h : ontoVal B (Idx a) (Idx d) = ⊤) : goodVal B d = ⊤ :=
  goodVal_of_cofinal l (top_unique (h.ge.trans ontoVal_le_cofinalVal))

/-- If every set of size less than d is an image of a < d, and all trees of height d with levels
indexed by a have cofinal branches, then B is good at d. -/
theorem goodVal_of_trees (l : a < d) (h : ∀ X : Type u, #X < d → ontoVal B (Idx a) X = ⊤)
    (t : treesVal B (Idx d) (Idx a) = ⊤) : goodVal B d = ⊤ :=
  goodVal_eq_top l (by rw [reasonVal, t, inf_top_eq, coversVal_eq_top h, sup_top_eq])

end

/-! ### Good up to a

We come to the central notion of the terminal forcing. The conditions will be algebras which are
good up to a cardinal, their length.
-/

namespace Goodness
variable {a : Cardinal.{u}} {Q D : Type u} [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra D]
    {F : BoundedLatticeHom Q D}

/-- Say that the algebra Q is good up to a if and only if it is good at all regular cardinals d ≤ a.
Recall what this means. Either all ordinals below d are countable in the extension; or d has a
shorter cofinal sequence there; or some cardinal b < d is mapped onto all ordinals below d, and the
trees of height d with levels indexed by b have cofinal branches. -/
def IsGoodUpTo (Q : Type u) [CompleteBooleanAlgebra Q] (a : Cardinal.{u}) : Prop :=
  ∀ d ≤ a, d.IsRegular → goodVal Q d = ⊤

/-- If F lifts matrices of size at most a, then goodness up to a passes from Q to D. The two
examples are surjective complete homomorphisms, and complete homomorphisms which add no new subsets
of a. -/
theorem IsGoodUpTo.map (g : IsGoodUpTo Q a) (h : LiftsMatrices (succ a) F) : IsGoodUpTo D a := by
  intro d k r
  have k' := lt_succ_iff.mpr k
  rw [← goodVal_map h (r.aleph0_le.trans_lt k') k', g d k r, map_top]

end Goodness

end TreeProperty
