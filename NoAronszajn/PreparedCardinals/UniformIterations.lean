module

public import NoAronszajn.Forcing.FullSupportIterations

/-!
# Iterations of uniform forcings

The proof uses three iterations. The preparation of a cardinal ξ consists of ξ many Cohen subsets
and of the stages of a lottery. The forcing at a single index begins with a line of such
preparations, one for each of the cardinals which are treated there. And the global iteration
consists of the forcings at all indices, one after the other. In all three cases the forcing at a
place i is given by a name over the iteration on the places before i, or on some of them. How can
one write down a list of such names before the iteration has been defined?

**The idea.** All these forcings are uniform in the following sense. The set of conditions is a
fixed set of the ground model, and for every partial ordering D there is a D-name for an ordering of
this set, always by the same definition. This is a `UniformForcing`. Now let I be a set of places,
and let a uniform forcing Q i and a set of places, the memory of i, be given for every i in I. The
forcing at i shall be defined over that part of the iteration which belongs to the memory of i. If I
is well-ordered, then the memory of i will usually consist of all places before i, but we only need
that the relation "j belongs to the memory of i" is well-founded and transitive. In addition we need
an ideal of subsets of I, which are allowed as supports, and a partial ordering P with which the
iteration begins. A condition is a pair (c,x), where c belongs to P, and x is a function such that
x(i) is a condition of Q i for every i, and such that the support of x, the set of all i for which
x(i) is not the largest condition, is allowed. The condition (c,x) extends (d,y) if c extends d, and
if, for every i, the part of (c,x) in the memory of i forces that x(i) extends y(i). Here "forces"
refers to the name for Q i over the conditions with support in the memory of i. So this is a
definition by recursion. It is carried out in the first three sections, and afterwards only its
result will be used (`UniformIteration.le_iff`).

Note that our conditions are total functions, and that all their values belong to the ground model;
only the comparison of the values is given by names. This makes the usual facts on iterations rather
simple. Say that a set A of places is closed if it contains the memory of each of its elements; the
initial segments of a linear iteration are closed, for example. For a set A of places let P_A be the
set of the conditions whose support is contained in A. If A is closed and A ⊆ B, then P_A is an
initial part of P_B by way of the restriction (`UniformIteration.part`), and P_B is isomorphic to a
two-step iteration P_A ∗ Q̇ (`UniformIteration.tailIso`). The conditions of Q̇ are the functions
with support in B \ A, and p forces that x extends y if and only if p, continued by x, extends p,
continued by y. In particular, the iteration on a place i and its memory is the two-step iteration
of the iteration on the memory of i and Q i (`UniformIteration.step`).

When is Q̇ forced to be <κ-directed closed? Suppose that this is true for all Q i with i in B \ A,
and that all these places remember A. Let fewer than κ functions with support in B \ A be given,
together with a P_A-name for a directed set of them. We define a lower bound w by recursion on i.
When we come to i we know already that, in the memory of i, w is forced to extend all members of the
directed set. Hence this part of w forces that their values at i are directed, and we can choose for
w(i) a lower bound of these values. The support of w is contained in the union of the supports of
all given functions. This is a union of fewer than κ sets of the ground model, because only the
directed set is a name, and not the family of functions. So we have to suppose that such unions are
allowed as supports, and this is all that we need (`UniformIteration.tail_directedClosed`).

Which supports do we take? For the preparations and for the global iteration they are chosen as in
Easton's theorem. To every place i a cardinal t(i) is assigned, and a set E of regular cardinals is
given. A support has, for every c in E, fewer than c members i with t(i) < c. At the end we count
conditions, and we show how a condition can be coded by the set of its non-trivial values. The code
does not change if the condition is regarded as a condition of a longer iteration.

## Main definitions

* `UniformForcing`: a forcing which is defined in a uniform way over all partial orderings.
* `UniformIteration`: a list of such forcings with their memories, and an ideal of supports.
* `UniformIteration.On`: the conditions of the iteration, beginning with P, with support in A.
* `UniformIteration.iterand`: the forcing at i as a name over the conditions with support in its
  memory.
* `UniformIteration.IsClosed`: closed sets of places.
* `UniformIteration.part`: the iteration on a closed set is an initial part of the iteration.
* `UniformIteration.tail`: what comes after a closed set A, as a name over the iteration on A.
* `UniformIteration.name`: the iteration as a name over P.
* `IsEastonSupport`, `UniformIteration.easton`: Easton supports, and an iteration with such
  supports.

## Main results

* `UniformIteration.le_iff`: how conditions are compared.
* `UniformIteration.step`: the iteration on a place and its memory is a two-step iteration.
* `UniformIteration.tailIso`: the iteration on B is the two-step iteration of the iteration on A and
  the tail.
* `UniformIteration.tail_directedClosed`: the tail is forced to be <κ-directed closed, if this is
  true for the single forcings.
* `UniformIteration.cover`: the iteration on B is covered by the product of the iteration on A with
  a partial ordering of the ground model.
* `UniformIteration.card_on_lt`, `UniformIteration.card_on_le`: the number of conditions.
* `UniformIteration.code_injective`: different conditions have different codes.
-/

@[expose] public section

open Cardinal Set Order
open scoped Classical
universe u
noncomputable section

namespace TreeProperty
open Posets Iterations

/-! ### Uniform forcings

In the examples a name is often available only if the partial ordering D is sufficiently small. In
the other cases, which will not occur, we take a trivial partial ordering.
-/

/-- A forcing which is defined in a uniform way: a set of conditions, and for every projection from
a partial ordering D to a partial ordering P, both of them with largest elements, a D-name for a
partial ordering of this set. In an iteration D will be the iteration on the memory of a place, and
P is the partial ordering with which the iteration begins. (Most of our forcings depend on D only.)
-/
structure UniformForcing where
  /-- The set of conditions. It belongs to the ground model and does not depend on D and P. -/
  Condition : Type u
  rel : ∀ {D P : Type u} [Preorder D] [OrderTop D] [Preorder P] [OrderTop P], Projection D P →
    PosetName D Condition
  /-- The largest condition. -/
  largest : Condition
  le_largest : ∀ {D P : Type u} [Preorder D] [OrderTop D] [Preorder P] [OrderTop P]
    (π : Projection D P) (d : D) (x : Condition), (rel π).le d x largest

section
variable {D X : Type u} [Preorder D]

/-- The name R h, if h is a proof of C. If C is false, then any two elements are comparable. -/
def Iterations.PosetName.provided (C : Prop) (R : C → PosetName D X) : PosetName D X :=
  if h : C then R h else .allEquivalent D X

/-- If C is true, then this is the name R. -/
theorem Iterations.PosetName.provided_eq {C : Prop} (h : C) (R : C → PosetName D X) :
    provided C R = R h := dite_eq_left h

/-- If the name R forces x ≤ y whenever C is true, then this name does. -/
theorem Iterations.PosetName.provided_le {C : Prop} {R : C → PosetName D X} {d x y}
    (h : ∀ c, (R c).le d x y) : (provided C R).le d x y := by
  by_cases c : C
  · rw [provided_eq c]
    exact h c
  rw [provided, dite_eq_right c]
  trivial

end

/-! ### Conditions

A function on the set I of places has the value `largest` at every place outside its support. For a
set A of places we consider the functions whose support is allowed and is contained in A. Two such
functions are equal if they agree on A. We may restrict a condition to a smaller set of places, and
we may continue a condition with support in A by the values of another function at all places
outside A.
-/

/-- An iteration along a set I of places is given by a uniform forcing Q i and a set of places, the
memory of i, for every i in I, and by an ideal of subsets of I, which are allowed as supports. The
forcing at i will be defined over the conditions with support in the memory of i. -/
structure UniformIteration (I : Type u) where
  Q : I → UniformForcing.{u}
  memory : I → Set I
  wf : WellFounded fun j i ↦ j ∈ memory i
  trans : ∀ {i j}, j ∈ memory i → memory j ⊆ memory i
  /-- The sets which are allowed as supports. -/
  IsSupport : Set I → Prop
  sub : ∀ {s t}, s ⊆ t → IsSupport t → IsSupport s
  union : ∀ {s t}, IsSupport s → IsSupport t → IsSupport (s ∪ t)
  small : ∀ {s : Set I}, s.Subsingleton → IsSupport s

namespace UniformIteration
variable {I : Type u} (T : UniformIteration I)

/-- The functions on I whose support is allowed and is contained in A. The value at i is a condition
of Q i, and i belongs to the support if this is not the largest condition. -/
def Values (A : Set I) : Type u := {x : ∀ i, (T.Q i).Condition //
  T.IsSupport {i | x i ≠ (T.Q i).largest} ∧ ∀ i, x i ≠ (T.Q i).largest → i ∈ A}

/-- The conditions of the iteration which begins with P, with support in A. -/
def On (P : Type u) (A : Set I) : Type u := P × T.Values A

/-- The elements of `Values` are functions. -/
instance {A : Set I} : CoeFun (T.Values A) fun _ ↦ ∀ i, (T.Q i).Condition := ⟨Subtype.val⟩

/-- The function with empty support. -/
def nil (A : Set I) : T.Values A :=
  ⟨fun i ↦ (T.Q i).largest, T.sub (fun _ h ↦ h rfl) (T.small subsingleton_empty),
    fun _ h ↦ (h rfl).elim⟩

variable {T} {P : Type u} {A B C D R : Set I} {i j : I}

/-- Outside A a function with support in A has the value `largest`. -/
theorem Values.out (x : T.Values A) (h : i ∉ A) : x i = (T.Q i).largest :=
  not_ne_iff.mp fun k ↦ h (x.property.2 i k)

/-- Conditions with support in A are equal if they have the same values in A. -/
theorem On.ext {p q : T.On P A} (h : p.1 = q.1) (k : ∀ i ∈ A, p.2 i = q.2 i) : p = q :=
  Prod.ext h (Subtype.ext (funext fun i ↦ by
    by_cases hi : i ∈ A
    · exact k i hi
    exact (p.2.out hi).trans (q.2.out hi).symm))

/-- The restriction of a condition to A. -/
def On.restrict (p : T.On P B) (A : Set I) : T.On P A :=
  (p.1, ⟨fun i ↦ if i ∈ A then p.2 i else (T.Q i).largest,
    T.sub (fun i n ↦ by by_contra k; simp_all) p.2.property.1, fun i n ↦ by by_contra k; simp_all⟩)

/-- At the places in A the values do not change. -/
theorem restrict_at (p : T.On P B) (h : i ∈ A) : (p.restrict A).2 i = p.2 i := ite_eq_left h

/-- If A ⊆ B, then we may first restrict to B and then to A. -/
theorem restrict_restrict (h : A ⊆ B) (p : T.On P C) :
    (p.restrict B).restrict A = p.restrict A :=
  On.ext rfl fun _ hi ↦
    (restrict_at _ hi).trans ((restrict_at _ (h hi)).trans (restrict_at _ hi).symm)

/-- A condition with support in A is its own restriction to A. -/
theorem restrict_self (p : T.On P A) : p.restrict A = p := On.ext rfl fun _ ↦ restrict_at p

/-- If a condition with support in A is regarded as a condition with support in a larger set, then
its values do not change. -/
theorem restrict_values (h : A ⊆ B) (p : T.On P A) : (p.restrict B).2.val = p.2.val :=
  funext fun i ↦ by
    by_cases hi : i ∈ B
    · exact restrict_at p hi
    exact ((p.restrict B).2.out hi).trans (p.2.out fun k ↦ hi (h k)).symm

/-- A condition with support in B is determined by its restriction to A if and only if it is trivial
outside A. -/
theorem restrict_restrict_eq_iff (h : A ⊆ B) {p : T.On P B} :
    (p.restrict A).restrict B = p ↔ ∀ i ∉ A, p.2 i = (T.Q i).largest := by
  have e := restrict_values h (p.restrict A)
  refine ⟨fun k i hi ↦ ?_, fun k ↦ On.ext rfl fun i _ ↦ (congrFun e i).trans ?_⟩
  · rw [← k]
    exact (congrFun e i).trans ((p.restrict A).2.out hi)
  by_cases hi : i ∈ A
  · exact restrict_at p hi
  exact ((p.restrict A).2.out hi).trans (k i hi).symm

/-- The condition which agrees with p on A and with x outside A. -/
def On.join (p : T.On P A) (x : T.Values R) : T.On P univ :=
  (p.1, ⟨fun i ↦ if i ∈ A then p.2 i else x i, T.sub (fun i n ↦ by
    by_cases hi : i ∈ A
    · exact .inl (by simpa [hi] using n)
    exact .inr (by simpa [hi] using n)) (T.union p.2.property.1 x.property.1), fun _ _ ↦ trivial⟩)

variable {p : T.On P A} {x : T.Values R}

/-- In A it has the values of p. -/
theorem join_in (hi : i ∈ A) : (p.join x).2 i = p.2 i := ite_eq_left hi

/-- Outside A it has the values of x. -/
theorem join_out (hi : i ∉ A) : (p.join x).2 i = x i := ite_eq_right hi

/-- Its restriction to A is p. -/
theorem restrict_join : (p.join x).restrict A = p :=
  On.ext rfl fun _ hi ↦ (restrict_at _ hi).trans (join_in hi)

/-- Every condition with support in B is composed of its restrictions to A and to B \ A. -/
theorem join_restrict (p : T.On P B) (D : Set I) :
    ((p.restrict A).join (p.restrict (B \ A)).2).restrict D = p.restrict D := by
  refine On.ext rfl fun i hi ↦ ?_
  rw [restrict_at _ hi, restrict_at _ hi]
  by_cases hA : i ∈ A
  · exact (join_in hA).trans (restrict_at p hA)
  rw [join_out hA]
  by_cases hB : i ∈ B
  · exact restrict_at p (show i ∈ B \ A from ⟨hB, hA⟩)
  exact ((p.restrict (B \ A)).2.out fun k ↦ hB k.1).trans (p.2.out hB).symm

/-! ### The ordering

Whether p forces that x extends y at the place i depends only on the part of p in the memory of i.
This is a condition with support in this set, and the name for Q i has to be formed over the partial
ordering of these conditions. So the comparison at i is defined by recursion. During the recursion
we do not know that the relation which has been defined on the memory of i is a partial ordering,
and therefore we take the trivial relation at i if it is not. Afterwards we show by induction that
this case does not occur.
-/

section
variable [Preorder P] [OrderTop P]

/-- The condition p extends q in the sense of P and at all places in A, if the values at i are
compared by means of R i. -/
def LeBy (R : ∀ i ∈ A, T.On P (T.memory i) → (T.Q i).Condition → (T.Q i).Condition → Prop)
    (p q : T.On P A) : Prop :=
  p.1 ≤ q.1 ∧ ∀ i (h : i ∈ A), R i h (p.restrict (T.memory i)) (p.2 i) (q.2 i)

/-- What we have to know about the relations R i in order to continue the recursion: the conditions
with support in A are partially ordered, and the trivial condition is the largest one. -/
structure IsOrder
    (R : ∀ i ∈ A, T.On P (T.memory i) → (T.Q i).Condition → (T.Q i).Condition → Prop) : Prop where
  refl : ∀ p : T.On P A, LeBy R p p
  trans : ∀ p q s : T.On P A, LeBy R p q → LeBy R q s → LeBy R p s
  top : ∀ p : T.On P A, LeBy R p (⊤, T.nil _)

section
variable {R : ∀ i ∈ A, T.On P (T.memory i) → (T.Q i).Condition → (T.Q i).Condition → Prop}

/-- This partial ordering. -/
abbrev IsOrder.preorder (h : IsOrder R) : Preorder (T.On P A) where
  le := LeBy R
  le_refl := h.refl
  le_trans := h.trans

/-- It has a largest element. -/
abbrev IsOrder.orderTop (h : IsOrder R) : @OrderTop (T.On P A) h.preorder.toLE :=
  letI := h.preorder
  { top := (⊤, T.nil _), le_top := h.top }

/-- The projection of the iteration to P, with which it begins. -/
def IsOrder.root (h : IsOrder R) : @Projection (T.On P A) P h.preorder _ :=
  letI := h.preorder
  { toFun p := p.1
    mono _ _ l := l.1
    lift p c l := ⟨(c, p.2), ⟨l, (h.refl (c, p.2)).2⟩, le_rfl⟩ }

end

/-- The comparison in Q i over the conditions with support in the memory of i. If the relations R j
do not give a partial ordering of these conditions, then we take the relation which is always true.
-/
def Over (i : I)
    (R : ∀ j ∈ T.memory i, T.On P (T.memory j) → (T.Q j).Condition → (T.Q j).Condition → Prop) :
    T.On P (T.memory i) → (T.Q i).Condition → (T.Q i).Condition → Prop :=
  if h : IsOrder R then
    letI := h.preorder
    letI := h.orderTop
    ((T.Q i).rel h.root).le
  else fun _ _ _ ↦ True

/-- We read `Forces i e x y` as "e forces that x extends y at the place i". -/
def Forces : ∀ i, T.On P (T.memory i) → (T.Q i).Condition → (T.Q i).Condition → Prop :=
  T.wf.fix fun i R ↦ Over i R

/-- This is the equation of the recursion. -/
theorem forces_eq (i : I) : Forces (T := T) (P := P) i = Over i fun j _ ↦ Forces j :=
  T.wf.fix_eq _ _

/-- What we show by induction on i: the comparison at i is a name for a partial ordering with a
largest element, over the conditions with support in the memory of i. -/
structure IsFine (T : UniformIteration I) (P : Type u) [Preorder P] [OrderTop P] (i : I) :
    Prop where
  refl : ∀ e x, Forces (T := T) (P := P) i e x x
  trans : ∀ {e x y z}, Forces (T := T) (P := P) i e x y → Forces i e y z → Forces i e x z
  mono : ∀ {e f x y}, LeBy (fun j _ ↦ Forces j) e f → Forces (T := T) (P := P) i f x y →
    Forces i e x y
  top : ∀ e x, Forces (T := T) (P := P) i e x (T.Q i).largest

/-- If this is true at all places in A and in their memories, then the conditions with support in A
are partially ordered, and the trivial condition is the largest one. -/
theorem order_on (h : ∀ i ∈ A, IsFine T P i ∧ ∀ j ∈ T.memory i, IsFine T P j) :
    IsOrder (T := T) (P := P) (A := A) fun j _ ↦ Forces j := by
  refine ⟨fun p ↦ ⟨le_rfl, fun i hi ↦ (h i hi).1.refl _ _⟩,
    fun p q s a b ↦ ⟨a.1.trans b.1, fun i hi ↦ (h i hi).1.trans (a.2 i hi)
      ((h i hi).1.mono (f := q.restrict _) ⟨a.1, fun j hj ↦ ?_⟩ (b.2 i hi))⟩,
    fun p ↦ ⟨le_top, fun i hi ↦ (h i hi).1.top _ _⟩⟩
  rw [restrict_at _ hj, restrict_at _ hj, restrict_restrict (T.trans hj)]
  by_cases k : j ∈ A
  · exact a.2 j k
  rw [q.2.out k]
  exact ((h i hi).2 j hj).top _ _

/-- The statement is true at all places. -/
theorem isFine (i : I) : IsFine T P i := by
  refine T.wf.induction i fun i ih ↦ ?_
  have o := order_on (T := T) (P := P) (A := T.memory i) fun j hj ↦
    ⟨ih j hj, fun k hk ↦ ih k (T.trans hj hk)⟩
  let _ := o.preorder
  let _ := o.orderTop
  have e : Forces i = ((T.Q i).rel o.root).le := (forces_eq i).trans (dite_eq_left o)
  let N := (T.Q i).rel o.root
  exact ⟨e ▸ N.refl, e ▸ N.trans, e ▸ N.mono, e ▸ (T.Q i).le_largest _⟩

/-- The ordering of the conditions with support in A. -/
instance : Preorder (T.On P A) := (order_on fun i _ ↦ ⟨isFine i, fun j _ ↦ isFine j⟩).preorder

/-- The trivial condition is the largest one. -/
instance : OrderTop (T.On P A) := (order_on fun i _ ↦ ⟨isFine i, fun j _ ↦ isFine j⟩).orderTop

/-- The projection of the iteration to P, with which it begins. -/
def root : Projection (T.On P A) P := (order_on fun i _ ↦ ⟨isFine i, fun j _ ↦ isFine j⟩).root

variable (T P) in
/-- The forcing at the place i, as a name over the iteration on the memory of i. -/
abbrev iterand (i : I) : PosetName (T.On P (T.memory i)) (T.Q i).Condition := (T.Q i).rel root

/-- The condition p extends q if and only if this is the case in the sense of P, and if for every
place i in A the part of p in the memory of i forces that the value of p at i extends the value of
q. -/
theorem le_iff {p q : T.On P A} : p ≤ q ↔ p.1 ≤ q.1 ∧
    ∀ i ∈ A, (T.iterand P i).le (p.restrict (T.memory i)) (p.2 i) (q.2 i) := by
  have e (i) : Forces i = (T.iterand P i).le :=
    (forces_eq i).trans (dite_eq_left (order_on fun i _ ↦ ⟨isFine i, fun j _ ↦ isFine j⟩))
  exact and_congr_right' (forall₂_congr fun i _ ↦ iff_of_eq (congrFun₃ (e i) _ _ _))

/-! ### Restrictions

Let A be a set of places. If p extends q, does the restriction of p to A extend the restriction of
q? This is true if A is closed, that is, if A contains the memory of each of its elements. The
converse is true if, in addition, p lies below the values of q at all places outside A. It follows
that the iteration on A is an initial part of the iteration on B, for A ⊆ B: if a condition e on A
extends the restriction of p, then we continue e by the values of p outside A.
-/

variable (T) in
/-- Say that a set A of places is closed if and only if it contains the memory of each of its
elements. -/
def IsClosed (A : Set I) : Prop := ∀ i ∈ A, T.memory i ⊆ A

/-- The empty set is closed. -/
theorem isClosed_empty : T.IsClosed ∅ := fun _ h ↦ h.elim

variable (T) in
/-- The memory of a place is closed. -/
theorem isClosed_memory (i : I) : T.IsClosed (T.memory i) := fun _ ↦ T.trans

/-- No place belongs to its own memory. -/
theorem notMem_memory : i ∉ T.memory i := fun h ↦ (T.wf.asymmetric _ _ h h).elim

/-- For a closed set A the restrictions of p and q to A are compared at the places in A, in the same
way as p and q themselves. -/
theorem restrict_le_restrict (a : T.IsClosed A) {p q : T.On P B} :
    p.restrict A ≤ q.restrict A ↔ p.1 ≤ q.1 ∧
      ∀ i ∈ A, (T.iterand P i).le (p.restrict (T.memory i)) (p.2 i) (q.2 i) :=
  le_iff.trans (and_congr_right' (forall₂_congr fun i hi ↦ by
    rw [restrict_at _ hi, restrict_at _ hi, restrict_restrict (a i hi)]))

/-- The restriction to a closed set respects the ordering. -/
theorem restrict_mono (a : T.IsClosed A) {p q : T.On P B} (l : p ≤ q) :
    p.restrict A ≤ q.restrict A :=
  (restrict_le_restrict a).mpr ⟨(le_iff.mp l).1, fun i _ ↦ by
    by_cases hB : i ∈ B
    · exact (le_iff.mp l).2 i hB
    rw [q.2.out hB]
    exact (T.Q i).le_largest _ _ _⟩

/-- At every place i in D the condition p forces its value at i to extend x i. -/
def On.LiesBelow (D : Set I) (p : T.On P B) (x : ∀ i, (T.Q i).Condition) : Prop :=
  ∀ i ∈ D, (T.iterand P i).le (p.restrict (T.memory i)) (p.2 i) (x i)

/-- Extensions of p have the same property. -/
theorem On.LiesBelow.of_le {p q : T.On P B} {x} (h : q.LiesBelow D x) (l : p ≤ q) (s : D ⊆ B) :
    p.LiesBelow D x := fun j hj ↦ (T.iterand P j).trans ((le_iff.mp l).2 j (s hj))
      ((T.iterand P j).mono (restrict_mono (T.isClosed_memory j) l) (h j hj))

/-- Let A be a closed set. Then p extends q if and only if this is true for the restrictions to A
and p lies below the values of q outside A. -/
theorem le_iff_restrict (a : T.IsClosed A) {p q : T.On P B} :
    p ≤ q ↔ p.restrict A ≤ q.restrict A ∧ p.LiesBelow (B \ A) q.2 := by
  refine ⟨fun l ↦ ⟨restrict_mono a l, fun i hi ↦ (le_iff.mp l).2 i hi.1⟩, fun ⟨l, k⟩ ↦
    le_iff.mpr ⟨(le_iff.mp l).1, fun i hi ↦ ?_⟩⟩
  by_cases hA : i ∈ A
  exacts [((restrict_le_restrict a).mp l).2 i hA, k i ⟨hi, hA⟩]

/-- Suppose that p and q have the same element of P, and the same values wherever both of them are
not trivial. Then they have a common extension, their union. -/
theorem exists_union {p q : T.On P univ} (h : p.1 = q.1) (k : ∀ i, p.2 i = (T.Q i).largest ∨
    q.2 i = (T.Q i).largest ∨ p.2 i = q.2 i) : ∃ r ≤ p, r ≤ q := by
  let s := {i | p.2 i ≠ (T.Q i).largest}
  have on {i} (hi : i ∈ s) : ((p.restrict s).join q.2).2 i = p.2 i :=
    (join_in hi).trans (restrict_at p hi)
  refine ⟨(p.restrict s).join q.2, le_iff.mpr ⟨le_rfl, fun i _ ↦ ?_⟩,
    le_iff.mpr ⟨h.le, fun i _ ↦ ?_⟩⟩
  · by_cases hi : i ∈ s
    · exact (T.iterand P i).le_of_eq (on hi)
    exact (not_not.mp hi).symm ▸ (T.Q i).le_largest _ _ _
  by_cases hi : i ∈ s
  · exact ((k i).resolve_left hi).elim (fun e ↦ e ▸ (T.Q i).le_largest _ _ _)
      fun e ↦ (T.iterand P i).le_of_eq ((on hi).trans e)
  exact (T.iterand P i).le_of_eq (join_out hi)

/-- Let A ⊆ B, where A is closed. Then the iteration on A is an initial part of the iteration on B,
by way of the restriction. -/
def part (a : T.IsClosed A) (h : A ⊆ B) : InitialPart (T.On P A) (T.On P B) where
  take := {
    toFun p := p.restrict A
    mono _ _ := restrict_mono a
    lift p e l := by
      have r : ((e.join p.2).restrict B).restrict A = e :=
        (restrict_restrict h _).trans restrict_join
      refine ⟨(e.join p.2).restrict B, (le_iff_restrict a).mpr ⟨by rwa [r], fun i hi ↦ ?_⟩, r.le⟩
      rw [restrict_at _ hi.1, join_out hi.2]
      exact (T.iterand P i).refl _ _ }
  put p := p.restrict B
  mono p q l := (le_iff_restrict a).mpr ⟨by
    rwa [restrict_restrict h, restrict_restrict h, restrict_self, restrict_self], fun i hi ↦ by
    rw [restrict_at q hi.1, q.2.out hi.2]
    exact (T.Q i).le_largest _ _ _⟩
  read p := (restrict_restrict h p).trans (restrict_self p)
  above p := (le_iff_restrict a).mpr
    ⟨by rw [restrict_restrict h, restrict_restrict le_rfl], fun i hi ↦ by
      rw [restrict_at _ hi.1, (p.restrict A).2.out hi.2]
      exact (T.Q i).le_largest _ _ _⟩

/-- If B consists of the place i and its memory, then the iteration on B is the two-step iteration
of the iteration on the memory of i and the forcing at i. -/
def step (h : ∀ {j}, j ∈ B ↔ j = i ∨ j ∈ T.memory i) : T.On P B ≃o (T.iterand P i).TwoStep where
  toFun p := (p.restrict (T.memory i), p.2 i)
  invFun z := (z.1.1, ⟨Function.update z.1.2 i z.2, T.sub (fun j n ↦ by
      by_cases e : j = i
      · exact .inr e
      exact .inl (by simpa [e] using n)) (T.union z.1.2.property.1
        (T.small (s := {i}) subsingleton_singleton)), fun j n ↦ h.mpr (by
      by_cases e : j = i
      · exact .inl e
      exact .inr (z.1.2.property.2 j (by simpa [e] using n)))⟩)
  left_inv p := On.ext (q := p) rfl fun j hj ↦ by
    rcases h.mp hj with rfl | l
    exacts [Function.update_self _ _ _, (Function.update_of_ne (ne_of_mem_of_not_mem l
      notMem_memory) _ _).trans (restrict_at p l)]
  right_inv z := Prod.ext (On.ext rfl fun j hj ↦ (restrict_at _ hj).trans
    (Function.update_of_ne (ne_of_mem_of_not_mem hj notMem_memory) _ _))
      (Function.update_self _ _ _)
  map_rel_iff' {p q} := ((le_iff_restrict (T.isClosed_memory i)).trans (and_congr_right'
    ⟨fun k ↦ k i ⟨h.mpr (.inl rfl), notMem_memory⟩,
      fun k j hj ↦ ((h.mp hj.1).resolve_right hj.2) ▸ k⟩)).symm

/-! ### The tail of the iteration

Let A be a closed set of places, and let R be any set of places. What comes after A at the places in
R is given by a name over the iteration on A. Its conditions are the functions with support in R,
and p forces that x extends y if and only if p, continued by x, extends p, continued by y. For A ⊆ B
the iteration on B is the two-step iteration of the iteration on A and of this name, for R = B \ A.
-/

/-- The composed conditions are compared as follows: p extends q, and at all places in R outside A
the value of x is forced to extend the value of y. -/
theorem join_le_join (a : T.IsClosed A) {p q : T.On P A} {x y : T.Values R} :
    p.join x ≤ q.join y ↔ p ≤ q ∧
      ∀ i ∈ R \ A, (T.iterand P i).le ((p.join x).restrict (T.memory i)) (x i) (y i) := by
  rw [le_iff_restrict a, restrict_join, restrict_join]
  refine and_congr_right' ⟨fun k i hi ↦ ?_, fun k i hi ↦ ?_⟩
  · have k := k i ⟨trivial, hi.2⟩
    rwa [join_out hi.2, join_out hi.2] at k
  rw [join_out hi.2, join_out hi.2]
  by_cases hR : i ∈ R
  · exact k i ⟨hR, hi.2⟩
  rw [y.out hR]
  exact (T.Q i).le_largest _ _ _

/-- Let D be the set of the places in A which i remembers. A condition f with support in the memory
of i extends the part of p, continued by x, if and only if its restriction to D extends the
restriction of p, and f lies below the values of x at the other places. -/
theorem le_restrict_join (d : T.IsClosed D) (hD : ∀ {j}, j ∈ D ↔ j ∈ A ∧ j ∈ T.memory i)
    {f : T.On P (T.memory i)} {p : T.On P A} {x : T.Values R} :
    f ≤ (p.join x).restrict (T.memory i) ↔
      f.restrict D ≤ p.restrict D ∧ f.LiesBelow (T.memory i \ D) x := by
  rw [le_iff_restrict d, restrict_restrict fun _ hj ↦ (hD.mp hj).2]
  refine and_congr (iff_of_eq (congrArg _ (On.ext rfl fun j hj ↦ ?_)))
    (forall₂_congr fun j hj ↦ by rw [restrict_at _ hj.1, join_out fun k ↦ hj.2 (hD.mpr ⟨k, hj.1⟩)])
  rw [restrict_at _ hj, restrict_at _ hj, join_in (hD.mp hj).1]

variable (R) in
/-- What comes after A at the places in R, as a name over the iteration on A. -/
def tail (a : T.IsClosed A) : PosetName (T.On P A) (T.Values R) where
  le p x y := p.join x ≤ p.join y
  refl _ _ := le_rfl
  trans := le_trans
  mono l k := (join_le_join a).mpr ⟨le_rfl, ((join_le_join a).mp
    (((join_le_join a).mpr ⟨l, fun _ _ ↦ PosetName.refl _ _ _⟩).trans k)).2⟩
  dense {p x y} k := (join_le_join a).mpr ⟨le_rfl, fun i hi ↦ (T.iterand P i).dense fun f l ↦ by
    -- Let f extend the part of p, continued by x, in the memory of i. We extend p such that its
    -- values there extend those of f, and then once more such that the comparison holds. Finally,
    -- we lift the part of this extension in the memory of i to an extension of f.
    have d : T.IsClosed (A ∩ T.memory i) := fun j hj _ hl ↦ ⟨a j hj.1 hl, T.trans hj.2 hl⟩
    obtain ⟨m, n⟩ := (le_restrict_join d Iff.rfl).mp l
    obtain ⟨q, hq, m⟩ := (part d inter_subset_left).take.lift p _ m
    obtain ⟨g, hg, k⟩ := k q hq
    obtain ⟨f', hf, e⟩ := (part d inter_subset_right).take.lift f _ ((restrict_mono d hg).trans m)
    exact ⟨f', hf, (T.iterand P i).mono ((le_restrict_join d Iff.rfl).mpr
      ⟨e, n.of_le hf sdiff_subset⟩) (((join_le_join a).mp k).2 i hi)⟩⟩

/-- The function with empty support is the largest condition of the tail. -/
theorem tail_le_nil (a : T.IsClosed A) (p : T.On P A) (x) : (T.tail R a).le p x (T.nil _) :=
  (join_le_join a).mpr ⟨le_rfl, fun i _ ↦ (T.Q i).le_largest _ _ _⟩

/-- The restriction of p to A forces that the values of p outside A extend those of q if and only if
p lies below the values of q outside A. -/
theorem tail_le_restrict (a : T.IsClosed A) {p q : T.On P B} :
    (T.tail (B \ A) a).le (p.restrict A) (p.restrict (B \ A)).2 (q.restrict (B \ A)).2 ↔
      p.LiesBelow (B \ A) q.2 := by
  refine (join_le_join a).trans ((and_iff_right le_rfl).trans ⟨fun k i hi ↦ ?_, fun k i hi ↦ ?_⟩)
  · have k := k i ⟨hi, hi.2⟩
    rwa [join_restrict, restrict_at _ hi, restrict_at _ hi] at k
  rw [join_restrict, restrict_at _ hi.1, restrict_at _ hi.1]
  exact k i hi.1

/-- For A ⊆ B, the iteration on B is the two-step iteration of the iteration on A and the tail. -/
def tailIso (a : T.IsClosed A) (h : A ⊆ B) : T.On P B ≃o (T.tail (P := P) (B \ A) a).TwoStep where
  toFun p := (p.restrict A, (p.restrict (B \ A)).2)
  invFun z := (z.1.join z.2).restrict B
  left_inv p := (join_restrict p B).trans (restrict_self p)
  right_inv z := by
    have r : ((z.1.join z.2).restrict B).restrict (B \ A) = (z.1.1, z.2) := On.ext rfl fun i hi ↦
      (restrict_at _ hi).trans ((restrict_at _ hi.1).trans (join_out hi.2))
    exact Prod.ext ((restrict_restrict h _).trans restrict_join) (congrArg (fun e ↦ e.2) r)
  map_rel_iff' := ((le_iff_restrict a).trans (and_congr_right' (tail_le_restrict a).symm)).symm

/-- Let A ⊆ B be closed sets, where no place of R belongs to B. If a condition with support in A is
regarded as a condition with support in B, then it forces the same comparisons at the places in R.
-/
theorem tail_restrict_iff (a : T.IsClosed A) (b : T.IsClosed B) (h : A ⊆ B) (d : Disjoint R B)
    {p : T.On P A} {x y : T.Values R} :
    (T.tail R b).le (p.restrict B) x y ↔ (T.tail R a).le p x y := by
  refine (join_le_join b).trans (Iff.trans ?_ (join_le_join a).symm)
  simp only [le_refl, true_and]
  have e (i) : ((p.restrict B).join x).restrict (T.memory i) =
      (p.join x).restrict (T.memory i) := by
    refine On.ext rfl fun j hj ↦ ?_
    rw [restrict_at _ hj, restrict_at _ hj]
    by_cases hB : j ∈ B
    · rw [join_in hB, restrict_at _ hB]
      by_cases hA : j ∈ A
      · exact (join_in hA).symm
      rw [join_out hA, p.2.out hA, x.out fun k ↦ d.le_bot ⟨k, hB⟩]
    rw [join_out hB, join_out fun k ↦ hB (h k)]
  exact forall_congr' fun i ↦ ⟨fun k hi ↦ e i ▸ k ⟨hi.1, fun m ↦ d.le_bot ⟨hi.1, m⟩⟩,
    fun k hi ↦ (e i).symm ▸ k ⟨hi.1, fun m ↦ hi.2 (h m)⟩⟩

/-- Hence what the restriction to A forces is forced by the restriction to B. -/
theorem tail_restrict_mono (a : T.IsClosed A) (b : T.IsClosed B) (h : A ⊆ B) (d : Disjoint R B)
    {p : T.On P C} {x y : T.Values R} (k : (T.tail R a).le (p.restrict A) x y) :
    (T.tail R b).le (p.restrict B) x y := by
  refine (T.tail R b).mono (le_iff.mpr ⟨le_rfl, fun i hi ↦ ?_⟩ :
    p.restrict B ≤ (p.restrict A).restrict B) ((tail_restrict_iff a b h d).mpr k)
  rw [restrict_at p hi, restrict_at (p.restrict A) hi]
  by_cases hA : i ∈ A
  · rw [restrict_at p hA]; exact (T.iterand P i).refl _ _
  rw [(p.restrict A).2.out hA]
  exact (T.Q i).le_largest _ _ _

/-- Let A be closed, and let R be a set of places all of which remember A. Suppose that the forcings
at the places in R are <κ-directed closed, and that unions of fewer than κ supports which are
contained in R are supports. Then the tail is forced to be <κ-directed closed. -/
theorem tail_directedClosed {κ : Cardinal.{u}} (a : T.IsClosed A) (low : ∀ i ∈ R, A ⊆ T.memory i)
    (closed : ∀ i ∈ R, (T.iterand P i).IsDirectedClosed κ)
    (whole : ∀ (J : Type u), #J < κ → ∀ s : J → Set I, (∀ j, T.IsSupport (s j)) → (∀ j, s j ⊆ R) →
      T.IsSupport (⋃ j, s j)) : (T.tail (P := P) R a).IsDirectedClosed κ := by
  intro J few f U m act
  have all {i} (hi : i ∈ R) {j} : j ∈ A ↔ j ∈ A ∧ j ∈ T.memory i :=
    ⟨fun k ↦ ⟨k, low i hi k⟩, And.left⟩
  have hR {i} (hi : i ∈ R) : i ∈ R \ A := ⟨hi, fun k ↦ notMem_memory (low i hi k)⟩
  -- We choose the values q i of the lower bound by recursion. A value u at i is correct if every
  -- condition e with support in the memory of i which requests f j, and which lies below the values
  -- of q outside A, forces that u extends the value of f j. Where all f j are trivial we take the
  -- trivial value.
  let ok (i : I) (q : ∀ i, (T.Q i).Condition) (u : (T.Q i).Condition) : Prop :=
    ((∀ j, f j i = (T.Q i).largest) → u = (T.Q i).largest) ∧
      (i ∈ R → ∀ j, ∀ e : T.On P (T.memory i), U j (e.restrict A) →
        e.LiesBelow (T.memory i \ A) q → (T.iterand P i).le e u (f j i))
  obtain ⟨q, hq⟩ := FullSupportIteration.exists_choice T.wf ok (fun i ↦ (T.Q i).largest)
    (fun i q q' u h k ↦ ⟨k.1, fun o j e x y ↦ k.2 o j e x fun i' hi ↦ h i' hi.1 ▸ y i' hi⟩) (by
    intro i q ih
    by_cases hi : i ∈ R ∧ ∃ j, f j i ≠ (T.Q i).largest
    swap
    · refine ⟨_, fun _ ↦ rfl, fun o j e _ _ ↦ ?_⟩
      rw [show f j i = _ from by_contra fun n ↦ hi ⟨o, j, n⟩]
      exact (T.iterand P i).refl _ _
    obtain ⟨hi, j₀, n₀⟩ := hi
    -- We apply the directed closure at the place i to the values of all f j at i.
    obtain ⟨u, hu⟩ := closed i hi J few (f · i)
      (fun j e ↦ U j (e.restrict A) ∧ e.LiesBelow (T.memory i \ A) q)
      (fun j _ _ l x ↦ ⟨m j (restrict_mono a l) x.1, x.2.of_le l sdiff_subset⟩) (by
        -- These values are directed. For suppose that e requests f j and f j'. Then some extension
        -- of the restriction of e to A requests an f k and forces it to extend both of them. We
        -- lift it to an extension e' of e.
        rintro e j j' ⟨x, y⟩ ⟨x', _⟩
        obtain ⟨g, hg, k, z, l, l'⟩ := act (e.restrict A) j j' x x'
        obtain ⟨e', he, r⟩ := (part a (low i hi)).take.lift e g hg
        have y' := y.of_le he sdiff_subset
        -- In the memory of i the values which have been chosen are correct. So e' extends g,
        -- continued by f k, and it forces what this condition forces.
        have b : e' ≤ (g.join (f k)).restrict (T.memory i) := by
          refine (le_restrict_join a (all hi)).mpr ⟨by rwa [restrict_self], fun i' h' ↦ ?_⟩
          by_cases o : i' ∈ R
          swap
          · rw [(f k).out o]
            exact (T.Q i').le_largest _ _ _
          refine (T.iterand P i').trans (y' i' h') ((ih i' h'.1).2 o k _ (by
            rw [restrict_restrict (low i' o)]
            exact m k r z) fun i'' h'' ↦ ?_)
          rw [restrict_at _ h''.1, restrict_restrict (T.trans h''.1)]
          exact y' i'' ⟨T.trans h'.1 h''.1, h''.2⟩
        exact ⟨e', he, k, ⟨m k r z, y'⟩,
          (T.iterand P i).mono b (((join_le_join a).mp l).2 i (hR hi)),
          (T.iterand P i).mono b (((join_le_join a).mp l').2 i (hR hi))⟩)
    exact ⟨u, fun n ↦ (n₀ (n j₀)).elim, fun _ j e x y ↦ hu j e ⟨x, y⟩⟩)
  -- The support of the lower bound is contained in the union of the supports of all f j.
  have sub : {i | q i ≠ (T.Q i).largest} ⊆ ⋃ j, {i | f j i ≠ (T.Q i).largest} := fun i n ↦ by
    by_contra k
    exact n ((hq i).1 fun j ↦ by_contra fun l ↦ k (mem_iUnion.mpr ⟨j, l⟩))
  let w : T.Values R := ⟨q, T.sub sub (whole J few _ (fun j ↦ (f j).property.1) fun j ↦
    (f j).property.2), fun i n ↦ have ⟨j, k⟩ := mem_iUnion.mp (sub n); (f j).property.2 i k⟩
  refine ⟨w, fun j p x ↦ (join_le_join a).mpr ⟨le_rfl, fun i hi ↦
    (hq i).2 hi.1 j _ ?_ ((le_restrict_join a (all hi.1)).mp le_rfl).2⟩⟩
  rwa [restrict_restrict (low i hi.1), restrict_join]

/-- If names can be corrected at every place in R, then names for elements of the tail can be
corrected. -/
theorem tail_canCorrectNames (a : T.IsClosed A)
    (ref : ∀ i ∈ R \ A, (T.iterand P i).CanCorrectNames) :
    (T.tail (P := P) R a).CanCorrectNames := by
  intro p x z l
  have l := ((join_le_join a).mp l).2
  -- We correct the values one by one. Where both x and z are trivial, the corrected value is
  -- trivial.
  have ex (i) : ∃ w, (x i = (T.Q i).largest → z i = (T.Q i).largest → w = (T.Q i).largest) ∧
      (i ∈ R \ A → (T.iterand P i).le ((p.join x).restrict (T.memory i)) w (x i) ∧
        ∀ e, (T.iterand P i).le e w (z i)) := by
    by_cases hi : i ∈ R \ A
    swap
    · exact ⟨_, fun _ _ ↦ rfl, fun k ↦ (hi k).elim⟩
    by_cases k : x i = (T.Q i).largest ∧ z i = (T.Q i).largest
    · exact ⟨_, fun _ _ ↦ rfl, fun _ ↦ ⟨k.1 ▸ (T.iterand P i).refl _ _, fun _ ↦ k.2 ▸
        (T.iterand P i).refl _ _⟩⟩
    obtain ⟨w, u, v⟩ := ref i hi _ _ _ (l i hi)
    exact ⟨w, fun e e' ↦ (k ⟨e, e'⟩).elim, fun _ ↦ ⟨u, v⟩⟩
  choose q triv hq using ex
  have sub : {i | q i ≠ (T.Q i).largest} ⊆ {i | x i ≠ _} ∪ {i | z i ≠ _} := fun i n ↦
    by_contra fun k ↦ n (triv i (by_contra fun l ↦ k (.inl l)) (by_contra fun l ↦ k (.inr l)))
  let w : T.Values R := ⟨q, T.sub sub (T.union x.property.1 z.property.1),
    fun i n ↦ (sub n).elim (x.property.2 i) (z.property.2 i)⟩
  -- By induction the condition p, continued by the corrected values, extends p, continued by x.
  have key : ∀ i, (p.join w).restrict (T.memory i) ≤ (p.join x).restrict (T.memory i) :=
    T.wf.fix fun i ih ↦ by
    refine le_iff.mpr ⟨le_rfl, fun j hj ↦ ?_⟩
    rw [restrict_at _ hj, restrict_at _ hj, restrict_restrict (T.trans hj)]
    by_cases hA : j ∈ A
    · rw [join_in hA, join_in hA]
      exact (T.iterand P j).refl _ _
    rw [join_out hA, join_out hA]
    by_cases hR : j ∈ R
    · exact (T.iterand P j).mono (ih j hj) (hq j ⟨hR, hA⟩).1
    rw [x.out hR]
    exact (T.Q j).le_largest _ _ _
  exact ⟨w, (join_le_join a).mpr ⟨le_rfl, fun i hi ↦ (T.iterand P i).mono (key i) (hq i hi).1⟩,
    fun _ ↦ (join_le_join a).mpr ⟨le_rfl, fun i hi ↦ (hq i hi).2 _⟩⟩

/-- In this case the iteration on B is covered by the product of the iteration on A with the term
forcing for the tail. -/
def cover (a : T.IsClosed A) (h : A ⊆ B) (rf : (T.tail (P := P) (B \ A) a).CanCorrectNames) :
    CoveredIteration (T.tail (P := P) (B \ A) a).TermForcing (T.On P A) (T.On P B) where
  onto := (coveredByTerms _ rf (Projection.refl _)).onto.comp (projectionOfIso (tailIso a h).symm)
  dense := (coveredByTerms _ rf (Projection.refl _)).dense.comp (iso_onto _)
  restrict := (part a h).take
  exactLow _ c := (restrict_restrict h _).trans (restrict_join (p := c))

/-! ### The iteration as a name over P

The element of P is one coordinate of a condition, and the iteration can also be regarded as a
P-name for a partial ordering of the functions with support in B. This is the tail for the empty set
of places.
-/

variable (A) in
/-- P is an initial part of the iteration on A. -/
def base : InitialPart P (T.On P A) where
  take := root
  put c := (c, T.nil _)
  mono _ _ l := le_iff.mpr ⟨l, fun i _ ↦ (T.iterand P i).refl _ _⟩
  read _ := rfl
  above _ := le_iff.mpr ⟨le_rfl, fun i _ ↦ (T.Q i).le_largest _ _ _⟩

variable (T P B) in
/-- The iteration on B as a P-name. -/
def name : PosetName P (T.Values B) := (T.tail B isClosed_empty).initial (base ∅)

/-- If p and q have the same element of P, then this name compares them as the iteration does. -/
theorem name_le_iff {p q : T.On P B} : (T.name P B).le p.1 p.2 q.2 ↔
    ∀ i ∈ B, (T.iterand P i).le (p.restrict (T.memory i)) (p.2 i) (q.2 i) := by
  refine (join_le_join isClosed_empty).trans ((and_iff_right le_rfl).trans (forall_congr' fun i ↦
    imp_congr (by rw [sdiff_empty]) (iff_of_eq (congrArg ((T.iterand P i).le · _ _) ?_))))
  exact On.ext rfl fun j hj ↦ (restrict_at _ hj).trans
    ((join_out (notMem_empty j)).trans (restrict_at p hj).symm)

/-- This is the same partial ordering. -/
def nameIso : T.On P B ≃o (T.name P B).TwoStep where
  toEquiv := Equiv.refl _
  map_rel_iff' := (and_congr_right' name_le_iff).trans le_iff.symm

end

/-! ### Easton supports

Let t assign a cardinal to every place, and let E be a set of regular cardinals. For an Easton
support we ask, for every c in E, that fewer than c of its members belong to cardinals below c. Such
sets form an ideal. A union of fewer than κ Easton supports is again one if κ ≤ c whenever c in E is
larger than the cardinal of one of the members. For then either κ ≤ c, and we use that c is regular,
or no member belongs to a cardinal below c.
-/

end UniformIteration

section
variable {I : Type u} (t : I → Cardinal.{u}) (E : Set Cardinal.{u})

/-- Say that s is an Easton support if and only if for every c in E there are fewer than c members i
of s with t i < c. -/
def IsEastonSupport (s : Set I) : Prop := ∀ c ∈ E, #{i // i ∈ s ∧ t i < c} < c

variable {t E} (reg : ∀ c ∈ E, c.IsRegular)
include reg

/-- The union of two Easton supports is an Easton support. -/
theorem IsEastonSupport.union {r s : Set I} (h : IsEastonSupport t E r)
    (k : IsEastonSupport t E s) : IsEastonSupport t E (r ∪ s) := fun c hc ↦
  ((mk_subtype_mono (q := (· ∈ {i | i ∈ r ∧ t i < c} ∪ {i | i ∈ s ∧ t i < c}))
    fun _ m ↦ m.1.imp (⟨·, m.2⟩) (⟨·, m.2⟩)).trans (mk_union_le _ _)).trans_lt
      (add_lt_of_lt (reg c hc).aleph0_le (h c hc) (k c hc))

/-- Every set with at most one element is an Easton support. -/
theorem isEastonSupport_of_subsingleton {s : Set I} (h : s.Subsingleton) : IsEastonSupport t E s :=
  fun c hc ↦ ((mk_subtype_mono fun _ k ↦ k.1).trans (mk_le_one_iff_set_subsingleton.mpr h)).trans_lt
    (one_lt_aleph0.trans_le (reg c hc).aleph0_le)

/-- Suppose that κ ≤ c whenever c in E is larger than t i for a member i of one of the sets s j.
Then the union of fewer than κ such Easton supports is an Easton support. -/
theorem IsEastonSupport.iUnion {κ : Cardinal.{u}} {J : Type u} (few : #J < κ) {s : J → Set I}
    (ok : ∀ j, IsEastonSupport t E (s j)) (h : ∀ j, ∀ i ∈ s j, ∀ c ∈ E, t i < c → κ ≤ c) :
    IsEastonSupport t E (⋃ j, s j) := by
  intro c hc
  rcases le_or_gt κ c with l | l
  · refine lt_of_le_of_lt (mk_subtype_mono (q := (· ∈ ⋃ j, {i | i ∈ s j ∧ t i < c})) fun _ m ↦ ?_)
      ((card_iUnion_lt_iff_forall_of_isRegular (reg c hc) (few.trans_le l)).mpr fun j ↦ ok j c hc)
    obtain ⟨j, hj⟩ := mem_iUnion.mp m.1
    exact mem_iUnion.mpr ⟨j, hj, m.2⟩
  have _ : IsEmpty {i // i ∈ ⋃ j, s j ∧ t i < c} := ⟨fun ⟨i, m, lt⟩ ↦
    have ⟨j, hj⟩ := mem_iUnion.mp m
    (h j i hj c hc lt).not_gt l⟩
  exact (mk_eq_zero _).trans_lt (reg c hc).pos

/-- The iteration with Easton supports. -/
def UniformIteration.easton (Q : I → UniformForcing.{u}) (memory : I → Set I)
    (wf : WellFounded fun j i ↦ j ∈ memory i)
    (trans : ∀ {i j}, j ∈ memory i → memory j ⊆ memory i) : UniformIteration I where
  Q := Q
  memory := memory
  wf := wf
  trans := trans
  IsSupport := IsEastonSupport t E
  sub l h c hc := (mk_subtype_mono fun _ k ↦ ⟨l k.1, k.2⟩).trans_lt (h c hc)
  union := IsEastonSupport.union reg
  small := isEastonSupport_of_subsingleton reg

end

namespace UniformIteration
variable {I : Type u} {T : UniformIteration I} {P : Type u} {A : Set I}

/-! ### Counting and coding conditions

A condition is determined by its element of P and by its values on A. So it is easy to count
conditions. If we want to code a condition by a set, then we take the set of the names of its
non-trivial values. This code does not mention A.
-/

/-- A condition is determined by its element of P and its values at the places in A. -/
theorem values_injective : Function.Injective fun p : T.On P A ↦ (p.1, fun i : A ↦ p.2 i) :=
  fun _ _ e ↦ On.ext (Prod.mk.inj e).1 fun i hi ↦ congrFun (Prod.mk.inj e).2 ⟨i, hi⟩

variable (T) in
/-- Let c be an inaccessible cardinal. If P and A have fewer than c elements, and if there are fewer
than c conditions at every place in A, then there are fewer than c conditions with support in A. -/
theorem card_on_lt {c : Cardinal.{u}} (big : c.IsInaccessible) (hP : #P < c) (hA : #A < c)
    (h : ∀ i ∈ A, #(T.Q i).Condition < c) : #(T.On P A) < c :=
  (mk_le_of_injective (values_injective (T := T))).trans_lt
    (prod_small big.aleph0_lt.le hP (mk_pi_lt big hA fun i ↦ h i i.property))

variable (T) in
/-- Let κ be infinite. If P and A have at most κ elements, and if there are at most κ conditions at
every place in A, then there are at most 2^κ conditions with support in A. -/
theorem card_on_le {κ : Cardinal.{u}} (inf : ℵ₀ ≤ κ) (hP : #P ≤ κ) (hA : #A ≤ κ)
    (h : ∀ i ∈ A, #(T.Q i).Condition ≤ κ) : #(T.On P A) ≤ 2 ^ κ := by
  refine (mk_le_of_injective (values_injective (T := T))).trans ?_
  rw [mk_prod, lift_id, lift_id, mk_pi]
  refine mul_le_of_le (inf.trans (cantor κ).le) (hP.trans (cantor κ).le) ?_
  refine (prod_le_prod _ (fun _ ↦ κ) fun i : A ↦ h i i.property).trans ?_
  rw [prod_const, lift_id, lift_id, ← power_self_eq inf]
  exact power_le_power_left (aleph0_pos.trans_le inf).ne' hA

/-- The code of the function x: the set of the names of its non-trivial values. Here every pair of a
place i and a condition at i has been given a name. -/
def code {N : Type*} (name : (Σ i, (T.Q i).Condition) → N) (x : ∀ i, (T.Q i).Condition) : Set N :=
  range fun i : {i // x i ≠ (T.Q i).largest} ↦ name ⟨i, x i⟩

/-- If different pairs have different names, then different functions have different codes. -/
theorem code_injective {N : Type*} {name : (Σ i, (T.Q i).Condition) → N}
    (inj : Function.Injective name) {x y : ∀ i, (T.Q i).Condition} (h : code name x = code name y) :
    x = y := by
  have key {x y : ∀ i, (T.Q i).Condition} (h : code name x = code name y) {i}
      (n : x i ≠ (T.Q i).largest) : x i = y i := by
    obtain ⟨j, e⟩ := h.subset ⟨⟨i, n⟩, rfl⟩
    obtain ⟨rfl, e⟩ := Sigma.mk.inj (inj e)
    exact (eq_of_heq e).symm
  funext i
  by_cases n : x i = (T.Q i).largest
  · by_cases k : y i = (T.Q i).largest
    · exact n.trans k.symm
    exact (key h.symm k).symm
  exact key h n

end UniformIteration

end TreeProperty
